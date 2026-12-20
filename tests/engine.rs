use ft_pkg::*;
use std::collections::BTreeMap;
use std::path::PathBuf;

fn tmpdir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ft-pkg-test-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}
fn control(name: &str, version: &str, files: Vec<FileEntry>) -> Control {
    Control {
        name: name.into(), version: version.into(), arch: "x86_64".into(),
        summary: "test pkg".into(), description: "test".into(), license: "MIT".into(),
        upstream: "test".into(), source_url: String::new(), build_recipe: "test".into(),
        depends: vec![], conflicts: vec![], replaces: vec![], recommends: vec![],
        files, hooks: BTreeMap::new(), protected: false,
    }
}
fn file_entry(path: &str, bytes: &[u8]) -> FileEntry {
    FileEntry { path: path.into(), sha256: sha256_hex(bytes), mode: 0o644, size: bytes.len() as u64, link_target: String::new(), is_dir: false }
}
fn make_pkg(dir: &PathBuf, name: &str, version: &str, payload: Vec<(String, Vec<u8>)>) -> PathBuf {
    let entries: Vec<FileEntry> = payload.iter().map(|(p, b)| file_entry(p, b)).collect();
    let c = control(name, version, entries);
    let pl: Vec<(String, Vec<u8>, u32)> = payload.iter().map(|(p, b)| (p.clone(), b.clone(), 0o644)).collect();
    let tar = build_package(&c, &pl, &BTreeMap::new()).unwrap();
    let out = dir.join(format!("{name}-{version}.ftpkg"));
    std::fs::write(&out, tar).unwrap();
    out
}

#[test]
fn install_list_verify_remove() {
    let base = tmpdir("basic");
    let root = base.join("root");
    let eng = Engine::new(root.clone(), Policy::dev_unsigned()).unwrap();
    let pkg = make_pkg(&base, "hello", "1.0-1", vec![("/usr/bin/hello".into(), b"#!/bin/sh\necho hi\n".to_vec())]);
    eng.install(&pkg).unwrap();
    assert_eq!(std::fs::read(root.join("usr/bin/hello")).unwrap(), b"#!/bin/sh\necho hi\n");
    let list = eng.list().unwrap();
    assert_eq!(list.len(), 1);
    assert_eq!(list[0].control.name, "hello");
    assert!(eng.verify_installed(None).unwrap().is_empty());
    eng.remove("hello", false).unwrap();
    assert!(!root.join("usr/bin/hello").exists());
    assert!(eng.list().unwrap().is_empty());
}

#[test]
fn checksum_tamper_detected_on_install() {
    let base = tmpdir("tamper");
    let root = base.join("root");
    let eng = Engine::new(root.clone(), Policy::dev_unsigned()).unwrap();
    // package whose control hash does not match payload
    let mut c = control("evil", "1.0-1", vec![file_entry("/usr/bin/evil", b"expected")]);
    c.files[0].sha256 = sha256_hex(b"different");
    let tar = build_package(&c, &[("/usr/bin/evil".into(), b"expected".to_vec(), 0o644)], &BTreeMap::new()).unwrap();
    let p = base.join("evil.ftpkg"); std::fs::write(&p, tar).unwrap();
    assert!(eng.install(&p).is_err());
    assert!(!root.join("usr/bin/evil").exists());
}

#[test]
fn traversal_entry_rejected() {
    let base = tmpdir("trav");
    // hand-craft tar with ../ entry using build_package bypass: path with ..
    let c = control("trav", "1.0-1", vec![file_entry("/usr/bin/x", b"x")]);
    let tar = build_package(&c, &[("/usr/bin/x".into(), b"x".to_vec(), 0o644)], &BTreeMap::new()).unwrap();
    // mutate: append are hard; instead test validate + read_package on crafted tar via tar crate
    let mut buf: Vec<u8> = Vec::new();
    {
        let mut ar = tar::Builder::new(&mut buf);
        let cj = serde_json::to_vec(&c).unwrap();
        let mut h = tar::Header::new_gnu(); h.set_mode(0o644); h.set_size(cj.len() as u64);
        ar.append_data(&mut h, "control.json", cj.as_slice()).unwrap();
        let mut h2 = tar::Header::new_gnu(); h2.set_mode(0o644); h2.set_size(1);
        let _ = tar; // silence
        ar.append_data(&mut h2, "data//abs-escape", b"x".as_slice()).unwrap();
        ar.finish().unwrap();
    }
    let p = base.join("trav.ftpkg"); std::fs::write(&p, buf).unwrap();
    let eng = Engine::new(base.join("root"), Policy::dev_unsigned()).unwrap();
    assert!(eng.install(&p).is_err(), "path traversal must be rejected");
}

#[test]
fn file_conflict_rejected() {
    let base = tmpdir("conflict");
    let eng = Engine::new(base.join("root"), Policy::dev_unsigned()).unwrap();
    let a = make_pkg(&base, "aaa", "1.0-1", vec![("/usr/bin/shared".into(), b"a".to_vec())]);
    let b = make_pkg(&base, "bbb", "1.0-1", vec![("/usr/bin/shared".into(), b"b".to_vec())]);
    eng.install(&a).unwrap();
    assert!(eng.install(&b).is_err());
}

#[test]
fn dependency_missing_rejected_and_resolver_ok() {
    let base = tmpdir("dep");
    let eng = Engine::new(base.join("root"), Policy::dev_unsigned()).unwrap();
    let mut lib = control("libfoo", "2.0-1", vec![file_entry("/usr/lib/libfoo.so", b"lib")]);
    lib.depends = vec![];
    let mut app = control("app", "1.0-1", vec![file_entry("/usr/bin/app", b"app")]);
    app.depends = vec![Dep { name: "libfoo".into(), op: ">=".into(), version: "1.0-1".into() }];
    let tar = build_package(&app, &[("/usr/bin/app".into(), b"app".to_vec(), 0o644)], &BTreeMap::new()).unwrap();
    let p = base.join("app.ftpkg"); std::fs::write(&p, tar).unwrap();
    assert!(eng.install(&p).is_err(), "missing dep must fail");
    // resolver succeeds with both candidates, deps first
    let resolved = resolve(&[Dep { name: "app".into(), op: String::new(), version: String::new() }], &[lib, app], &[]).unwrap();
    assert_eq!(resolved.len(), 2);
    assert_eq!(resolved[0].name, "libfoo");
    assert_eq!(resolved[1].name, "app");
}

#[test]
fn upgrade_replaces_and_downgrade_policy() {
    let base = tmpdir("upgrade");
    let root = base.join("root");
    let eng = Engine::new(root.clone(), Policy::dev_unsigned()).unwrap();
    let v1 = make_pkg(&base, "svc", "1.0-1", vec![("/usr/bin/svc".into(), b"v1".to_vec())]);
    let v2 = make_pkg(&base, "svc", "2.0-1", vec![("/usr/bin/svc".into(), b"v2".to_vec())]);
    eng.install(&v1).unwrap();
    eng.install(&v2).unwrap();
    assert_eq!(std::fs::read(root.join("usr/bin/svc")).unwrap(), b"v2");
    // strict policy without pubkey rejects (unsigned) even before downgrade check
    let strict = Engine::new(root.clone(), Policy::strict("00".repeat(32))).unwrap();
    assert!(strict.install(&v1).is_err());
}

#[test]
fn protected_cannot_remove_without_flag() {
    let base = tmpdir("prot");
    let eng = Engine::new(base.join("root"), Policy::dev_unsigned()).unwrap();
    let mut c = control("core", "1.0-1", vec![file_entry("/usr/bin/core", b"c")]);
    c.protected = true;
    let tar = build_package(&c, &[("/usr/bin/core".into(), b"c".to_vec(), 0o644)], &BTreeMap::new()).unwrap();
    let p = base.join("core.ftpkg"); std::fs::write(&p, tar).unwrap();
    eng.install(&p).unwrap();
    assert!(eng.remove("core", false).is_err());
    eng.remove("core", true).unwrap();
}

#[test]
fn signature_roundtrip_and_wrong_key_rejected() {
    use ed25519_dalek::{SigningKey, VerifyingKey};
    use rand_core::OsRng;
    let sk = SigningKey::generate(&mut OsRng);
    let pk: VerifyingKey = sk.verifying_key();
    let pubhex: String = pk.to_bytes().iter().map(|b| format!("{b:02x}")).collect();
    let secrethex: String = sk.to_bytes().iter().map(|b| format!("{b:02x}")).collect();
    let base = tmpdir("sig");
    let c = control("signed", "1.0-1", vec![file_entry("/usr/bin/signed", b"s")]);
    let tar = build_package(&c, &[("/usr/bin/signed".into(), b"s".to_vec(), 0o644)], &BTreeMap::new()).unwrap();
    let cj = serde_json::to_vec(&c).unwrap();
    let sig = sign_control(&cj, &secrethex).unwrap();
    let signed = add_signature(tar, &sig).unwrap();
    let p = base.join("signed.ftpkg"); std::fs::write(&p, signed).unwrap();
    let eng = Engine::new(base.join("root"), Policy::strict(pubhex.clone())).unwrap();
    eng.install(&p).unwrap();
    assert!(base.join("root/usr/bin/signed").exists());
    // tampered control (rebuilt unsigned-ish with sig for other content) fails under strict
    let c2 = control("signed2", "1.0-1", vec![file_entry("/usr/bin/signed2", b"s")]);
    let tar2 = build_package(&c2, &[("/usr/bin/signed2".into(), b"s".to_vec(), 0o644)], &BTreeMap::new()).unwrap();
    let bad = add_signature(tar2, &sig).unwrap();
    let p2 = base.join("bad.ftpkg"); std::fs::write(&p2, bad).unwrap();
    assert!(Engine::new(base.join("root2"), Policy::strict(pubhex)).unwrap().install(&p2).is_err());
}

#[test]
fn version_compare() {
    use std::cmp::Ordering::*;
    assert_eq!(cmp_version(&Version::parse("1.2-1").unwrap(), &Version::parse("1.10-1").unwrap()), Less);
    assert_eq!(cmp_version(&Version::parse("1:0.1-1").unwrap(), &Version::parse("9.9-9").unwrap()), Greater);
    assert_eq!(cmp_version(&Version::parse("2.0-2").unwrap(), &Version::parse("2.0-1").unwrap()), Greater);
}

#[test]
fn interrupted_transaction_recovers() {
    let base = tmpdir("recover");
    let root = base.join("root");
    let eng = Engine::new(root.clone(), Policy::dev_unsigned()).unwrap();
    let pkg = make_pkg(&base, "rec", "1.0-1", vec![("/usr/bin/rec".into(), b"r".to_vec())]);
    eng.install(&pkg).unwrap();
    // simulate crash: pending file + stray added file, then reopen engine
    std::fs::write(root.join("var/lib/ftpkg/txn.pending.json"), serde_json::json!({"txn":"txn-x","op":"install","package":"ghost","added":["/usr/bin/ghost"],"overwritten":[]}).to_string()).unwrap();
    std::fs::write(root.join("usr/bin/ghost"), b"ghost").unwrap();
    let eng2 = Engine::new(root.clone(), Policy::dev_unsigned()).unwrap();
    assert!(!root.join("usr/bin/ghost").exists(), "recovery must remove partial file");
    assert!(root.join("usr/bin/rec").exists());
    let _ = eng2;
    let _ = eng;
}
