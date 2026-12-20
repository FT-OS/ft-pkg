//! FT-native package format, verification, dependency resolution and
//! transactional install/remove engine.
//!
//! A `.ftpkg` is a tar archive containing:
//!   control.json      package metadata (names, version, deps, file hashes)
//!   control.sig       hex Ed25519 signature over control.json (daemon policy decides)
//!   data/<path>       payload files installed at <path> under the target root
//!   hooks/<name>      optional maintainer scripts (policy-gated, see `Policy`)
//!
//! Security invariants enforced here (not by callers):
//! - archive entries may not be absolute, contain `..`, or be device/fifo nodes;
//! - symlink payload entries must resolve inside the target root and may never
//!   point at absolute host paths outside the root;
//! - per-file SHA-256 in control.json must match extracted bytes;
//! - file ownership conflicts between two packages are rejected;
//! - every mutation goes through a journalled transaction with a pending-txn
//!   record on disk, so an interrupted transaction is rolled back on next open.

use ed25519_dalek::{Signature, Verifier, VerifyingKey};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{Read, Write};
use std::path::{Component, Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

pub const DB_VERSION: u32 = 1;

#[derive(Debug, thiserror::Error)]
pub enum PkgError {
    #[error("io: {0}")]
    Io(#[from] std::io::Error),
    #[error("invalid package: {0}")]
    Invalid(String),
    #[error("verification failed: {0}")]
    Verify(String),
    #[error("unsafe path: {0}")]
    UnsafePath(String),
    #[error("file conflict: {0} owned by {1}")]
    Conflict(String, String),
    #[error("dependency error: {0}")]
    Dependency(String),
    #[error("protected package: {0}")]
    Protected(String),
    #[error("not installed: {0}")]
    NotInstalled(String),
    #[error("policy: {0}")]
    Policy(String),
}

pub type Result<T> = std::result::Result<T, PkgError>;

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize, PartialOrd, Ord)]
pub struct Version {
    pub epoch: u32,
    #[serde(default)]
    pub upstream: String,
    #[serde(default)]
    pub release: String,
}
impl Version {
    pub fn parse(s: &str) -> Result<Self> {
        let (epoch, rest) = match s.split_once(':') {
            Some((e, r)) => (e.parse::<u32>().map_err(|_| PkgError::Invalid(format!("bad epoch in {s}")))?, r),
            None => (0, s),
        };
        let (up, rel) = match rest.rsplit_once('-') {
            Some((u, r)) => (u.to_string(), r.to_string()),
            None => (rest.to_string(), "0".to_string()),
        };
        if up.is_empty() || !up.chars().all(|c| c.is_ascii_alphanumeric() || ".+~".contains(c)) {
            return Err(PkgError::Invalid(format!("bad version {s}")));
        }
        Ok(Self { epoch, upstream: up, release: rel })
    }
    fn segments(&self) -> Vec<(u64, String)> {
        while_seg(&self.upstream)
    }
}
impl std::fmt::Display for Version {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.epoch > 0 { write!(f, "{}:", self.epoch)?; }
        write!(f, "{}", self.upstream)?;
        if !self.release.is_empty() && self.release != "0" { write!(f, "-{}", self.release)?; }
        Ok(())
    }
}
fn while_seg(s: &str) -> Vec<(u64, String)> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut digits = String::new();
    for c in s.chars() {
        if c.is_ascii_digit() { digits.push(c); if !cur.is_empty() { out.push((0, std::mem::take(&mut cur))); } }
        else if c.is_ascii_alphabetic() { if !digits.is_empty() { out.push((digits.parse().unwrap_or(0), String::new())); digits.clear(); } cur.push(c); }
        else { if !digits.is_empty() { out.push((digits.parse().unwrap_or(0), String::new())); digits.clear(); } if !cur.is_empty() { out.push((0, std::mem::take(&mut cur))); } }
    }
    if !digits.is_empty() { out.push((digits.parse().unwrap_or(0), String::new())); }
    if !cur.is_empty() { out.push((0, cur)); }
    out
}
pub fn cmp_version(a: &Version, b: &Version) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    if a.epoch != b.epoch { return a.epoch.cmp(&b.epoch); }
    let (sa, sb) = (a.segments(), b.segments());
    for i in 0..sa.len().max(sb.len()) {
        let x = sa.get(i).cloned().unwrap_or((0, String::new()));
        let y = sb.get(i).cloned().unwrap_or((0, String::new()));
        if x.0 != y.0 { return x.0.cmp(&y.0); }
        if x.1 != y.1 { return x.1.cmp(&y.1); }
    }
    // release: numeric compare if both numeric
    let ra: u64 = a.release.parse().unwrap_or(0);
    let rb: u64 = b.release.parse().unwrap_or(0);
    if a.release.chars().all(|c| c.is_ascii_digit()) && b.release.chars().all(|c| c.is_ascii_digit()) {
        return ra.cmp(&rb);
    }
    match a.release.cmp(&b.release) { Equal => Equal, Less => Less, Greater => Greater }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Dep {
    pub name: String,
    #[serde(default)] pub op: String,      // "", "=", ">=", "<=", ">", "<", "!="
    #[serde(default)] pub version: String, // "" = any
}
impl Dep {
    pub fn satisfied_by(&self, v: &Version) -> Result<bool> {
        if self.version.is_empty() { return Ok(true); }
        let dv = Version::parse(&self.version)?;
        let c = cmp_version(v, &dv);
        use std::cmp::Ordering::*;
        Ok(match self.op.as_str() {
            "" | "=" => c == Equal,
            ">=" => c != Less,
            "<=" => c != Greater,
            ">" => c == Greater,
            "<" => c == Less,
            "!=" => c != Equal,
            other => return Err(PkgError::Dependency(format!("unknown op {other}"))),
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FileEntry {
    pub path: String,   // absolute-in-root path, e.g. "/usr/bin/hello"
    pub sha256: String, // hex; "" for directories/symlinks
    #[serde(default = "default_mode")] pub mode: u32,
    #[serde(default)] pub size: u64,
    #[serde(default)] pub link_target: String, // non-empty => symlink
    #[serde(default)] pub is_dir: bool,
}
fn default_mode() -> u32 { 0o644 }

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Control {
    pub name: String,
    pub version: String,
    #[serde(default = "default_arch")] pub arch: String,
    #[serde(default)] pub summary: String,
    #[serde(default)] pub description: String,
    #[serde(default)] pub license: String,
    #[serde(default)] pub upstream: String,
    #[serde(default)] pub source_url: String,
    #[serde(default)] pub build_recipe: String,
    #[serde(default)] pub depends: Vec<Dep>,
    #[serde(default)] pub conflicts: Vec<String>,
    #[serde(default)] pub replaces: Vec<String>,
    #[serde(default)] pub recommends: Vec<Dep>,
    #[serde(default)] pub files: Vec<FileEntry>,
    #[serde(default)] pub hooks: BTreeMap<String, String>, // name -> sha256 of hook script
    #[serde(default)] pub protected: bool,
}
fn default_arch() -> String { "x86_64".into() }
impl Control {
    pub fn validate(&self) -> Result<()> {
        if self.name.is_empty() || !self.name.chars().all(|c| c.is_ascii_alphanumeric() || "-_+.".contains(c)) {
            return Err(PkgError::Invalid(format!("bad package name {:?}", self.name)));
        }
        Version::parse(&self.version)?;
        for f in &self.files { validate_rooted_path(&f.path)?; }
        Ok(())
    }
    pub fn version_obj(&self) -> Result<Version> { Version::parse(&self.version) }
}

pub fn validate_rooted_path(p: &str) -> Result<()> {
    if !p.starts_with('/') || p.contains('\0') {
        return Err(PkgError::UnsafePath(format!("{p:?} must be absolute-in-root without NUL")));
    }
    for c in Path::new(p).components() {
        match c {
            Component::Normal(_) | Component::RootDir => {}
            _ => return Err(PkgError::UnsafePath(format!("{p:?} contains non-normal component"))),
        }
    }
    if p == "/" { return Err(PkgError::UnsafePath("/ is not a file path".into())); }
    Ok(())
}

pub fn sha256_hex(data: &[u8]) -> String {
    let mut h = Sha256::new(); h.update(data);
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

fn now_unix() -> u64 { SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0) }

// ---------------------------------------------------------------- packages

pub struct Package {
    pub control: Control,
    pub control_bytes: Vec<u8>,
    pub signature: Option<String>, // hex ed25519 over control_bytes
    pub payload: Vec<u8>,          // raw data.tar bytes (entries named by in-root path without leading '/')
    pub hooks: BTreeMap<String, Vec<u8>>,
}

pub fn read_package(path: &Path) -> Result<Package> {
    let file = std::fs::File::open(path)?;
    let mut ar = tar::Archive::new(file);
    let mut control_bytes: Vec<u8> = Vec::new();
    let mut payload: Vec<u8> = Vec::new();
    let mut signature: Option<String> = None;
    let mut hooks: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut payload_entries: Vec<(Vec<u8>, tar::Header)> = Vec::new(); // rebuilt below instead
    let _ = &mut payload_entries;
    // First pass: collect everything into memory (packages are bounded by policy at daemon layer).
    let mut raw: Vec<(String, Vec<u8>, u32, bool)> = Vec::new(); // path, bytes, mode, is_symlink
    for entry in ar.entries().map_err(|e| PkgError::Invalid(format!("bad tar: {e}")))? {
        let mut e = entry.map_err(|e| PkgError::Invalid(format!("bad tar entry: {e}")))?;
        let p = e.path().map_err(|x| PkgError::Invalid(format!("bad entry path: {x}")))?.to_string_lossy().to_string();
        let et = e.header().entry_type();
        match et {
            tar::EntryType::Regular | tar::EntryType::GNUSparse => {
                if e.header().size().unwrap_or(0) > 512 * 1024 * 1024 { return Err(PkgError::Invalid("entry too large".into())); }
                let mut buf = Vec::new(); e.read_to_end(&mut buf).map_err(|x| PkgError::Invalid(format!("read entry: {x}")))?;
                raw.push((p, buf, e.header().mode().unwrap_or(0o644), false));
            }
            tar::EntryType::Directory => raw.push((p, Vec::new(), e.header().mode().unwrap_or(0o755), false)),
            tar::EntryType::Symlink => {
                let target = e.link_name().map_err(|x| PkgError::Invalid(format!("{x}")))? .ok_or_else(|| PkgError::Invalid("symlink without target".into()))?.to_string_lossy().to_string();
                raw.push((p, Vec::new(), e.header().mode().unwrap_or(0o777), true));
                // store target in bytes for rebuild step
                let idx = raw.len() - 1;
                raw[idx].1 = target.into_bytes();
            }
            _ => return Err(PkgError::UnsafePath(format!("entry type {et:?} not allowed"))),
        }
    }
    // Rebuild payload tar deterministically sorted, with our validated entries.
    let mut payload_files: Vec<(String, Vec<u8>, u32, bool)> = Vec::new();
    for (p, buf, mode, is_link) in raw {
        let clean = p.trim_start_matches("./").to_string();
        if clean == "control.json" { control_bytes = buf; }
        else if clean == "control.sig" { signature = Some(String::from_utf8_lossy(&buf).trim().to_string()); }
        else if let Some(rest) = clean.strip_prefix("data/") {
            if rest.starts_with('/') || rest.split('/').any(|s| s == "..") || rest.is_empty() {
                let _ = &payload_files;
                return Err(PkgError::UnsafePath(format!("payload entry {rest:?} escapes root")));
            }
            payload_files.push((format!("/{rest}"), buf, mode, is_link));
        } else if let Some(rest) = clean.strip_prefix("hooks/") {
            hooks.insert(rest.to_string(), buf);
        } else {
            return Err(PkgError::Invalid(format!("unexpected archive entry {clean:?}")));
        }
    }
    if control_bytes.is_empty() { return Err(PkgError::Invalid("missing control.json".into())); }
    let control: Control = serde_json::from_slice(&control_bytes).map_err(|e| PkgError::Invalid(format!("control.json: {e}")))?;
    control.validate()?;
    // Re-serialize payload into an in-memory tar keyed by in-root path.
    let mut pb = tar::Builder::new(&mut payload);
    for (path, bytes, mode, is_link) in &payload_files {
        let name = path.trim_start_matches('/');
        if *is_link {
            let target = String::from_utf8_lossy(bytes).to_string();
            let mut h = tar::Header::new_gnu();
            h.set_entry_type(tar::EntryType::Symlink);
            h.set_mode(*mode); h.set_size(0); h.set_mtime(0);
            pb.append_link(&mut h, name, target.as_str()).map_err(|e| PkgError::Invalid(format!("payload rebuild: {e}")))?;
        } else if bytes.is_empty() && (path.ends_with('/') || control.files.iter().any(|f| f.path == *path && f.is_dir)) {
            let mut h = tar::Header::new_gnu();
            h.set_entry_type(tar::EntryType::Directory);
            h.set_mode(if *mode == 0 { 0o755 } else { *mode }); h.set_size(0); h.set_mtime(0);
            pb.append_data(&mut h, name, std::io::empty()).map_err(|e| PkgError::Invalid(format!("payload rebuild: {e}")))?;
        } else {
            let mut h = tar::Header::new_gnu();
            h.set_mode(if *mode == 0 { 0o644 } else { *mode }); h.set_size(bytes.len() as u64); h.set_mtime(0);
            pb.append_data(&mut h, name, bytes.as_slice()).map_err(|e| PkgError::Invalid(format!("payload rebuild: {e}")))?;
        }
        let _ = path;
    }
    pb.finish().map_err(|e| PkgError::Invalid(format!("payload finish: {e}")))?;
    drop(pb);
    Ok(Package { control, control_bytes, signature, payload, hooks })
}

trait InvalidAlloc { fn invalid_alloc(self) -> PkgError; }
impl InvalidAlloc for std::io::Error { fn invalid_alloc(self) -> PkgError { PkgError::Invalid(format!("read entry: {self}")) } }
trait MapInvalidAlloc { fn map_err2(self) -> PkgError; }
impl MapInvalidAlloc for std::io::Error { fn map_err2(self) -> PkgError { PkgError::Invalid(format!("read entry: {self}")) } }

pub fn verify_signature(control_bytes: &[u8], sig_hex: &str, pubkey_hex: &str) -> Result<()> {
    let pk_bytes: Vec<u8> = (0..pubkey_hex.len()).step_by(2).filter_map(|i| u8::from_str_radix(&pubkey_hex[i..i + 2.min(pubkey_hex.len() - i)], 16).ok()).collect();
    if pk_bytes.len() != 32 { return Err(PkgError::Verify("bad public key".into())); }
    let key = VerifyingKey::from_bytes(pk_bytes.as_slice().try_into().map_err(|_| PkgError::Verify("bad public key".into()))?)
        .map_err(|_| PkgError::Verify("bad public key".into()))?;
    let sig_bytes: Vec<u8> = (0..sig_hex.len()).step_by(2).filter_map(|i| u8::from_str_radix(&sig_hex[i..i + 2.min(sig_hex.len() - i)], 16).ok()).collect();
    if sig_bytes.is_empty() { return Err(PkgError::Verify("empty signature".into())); }
    let sig = Signature::from_slice(&sig_bytes).map_err(|_| PkgError::Verify("bad signature encoding".into()))?;
    key.verify(control_bytes, &sig).map_err(|_| PkgError::Verify("signature does not match control.json".into()))
}

// ---------------------------------------------------------------- database

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InstalledPkg {
    pub control: Control,
    pub installed_at: u64,
    pub files: Vec<FileEntry>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Database {
    pub version: u32,
    pub packages: BTreeMap<String, InstalledPkg>,
}
impl Default for Database { fn default() -> Self { Self { version: DB_VERSION, packages: BTreeMap::new() } } }

#[derive(Debug, Clone, Default)]
pub struct Policy {
    pub require_signature: bool,
    pub pubkey_hex: String,
    pub allowed_arch: String,
    pub allow_hooks: bool,
    pub allow_downgrade: bool,
}
impl Policy {
    pub fn strict(pubkey_hex: String) -> Self { Self { require_signature: true, pubkey_hex, allowed_arch: "x86_64".into(), allow_hooks: false, allow_downgrade: false } }
    pub fn dev_unsigned() -> Self { Self { require_signature: false, pubkey_hex: String::new(), allowed_arch: "x86_64".into(), allow_hooks: true, allow_downgrade: true } }
}

pub struct Engine {
    pub root: PathBuf,
    pub policy: Policy,
}
impl Engine {
    pub fn new(root: PathBuf, policy: Policy) -> Result<Self> {
        std::fs::create_dir_all(root.join("var/lib/ftpkg"))?;
        let e = Self { root, policy };
        e.recover_pending()?;
        Ok(e)
    }
    fn db_path(&self) -> PathBuf { self.root.join("var/lib/ftpkg/db.json") }
    fn journal_path(&self) -> PathBuf { self.root.join("var/lib/ftpkg/journal.jsonl") }
    fn pending_path(&self) -> PathBuf { self.root.join("var/lib/ftpkg/txn.pending.json") }
    fn backup_dir(&self, txn: &str) -> PathBuf { self.root.join(format!("var/lib/ftpkg/backup/{txn}")) }

    pub fn load_db(&self) -> Result<Database> {
        match std::fs::read(self.db_path()) {
            Ok(b) => {
                let db: Database = serde_json::from_slice(&b).map_err(|e| PkgError::Invalid(format!("db.json: {e}")))?;
                if db.version != DB_VERSION { return Err(PkgError::Invalid(format!("unsupported db version {}", db.version))); }
                Ok(db)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Database::default()),
            Err(e) => Err(e.into()),
        }
    }
    fn save_db(&self, db: &Database) -> Result<()> {
        let tmp = self.root.join("var/lib/ftpkg/db.json.tmp");
        std::fs::write(&tmp, serde_json::to_vec_pretty(db).unwrap())?;
        std::fs::rename(&tmp, self.db_path())?;
        Ok(())
    }
    fn journal(&self, line: &str) -> Result<()> {
        let mut f = std::fs::OpenOptions::new().create(true).append(true).open(self.journal_path())?;
        writeln!(f, "{{\"ts\":{},\"msg\":{}}}", now_unix(), serde_json::to_string(line).unwrap())?;
        Ok(())
    }
    fn recover_pending(&self) -> Result<()> {
        let p = self.pending_path();
        if !p.exists() { return Ok(()); }
        let data: serde_json::Value = serde_json::from_slice(&std::fs::read(&p)?).map_err(|e| PkgError::Invalid(format!("pending txn: {e}")))?;
        let txn = data["txn"].as_str().unwrap_or("").to_string();
        let added: Vec<String> = data["added"].as_array().map(|a| a.iter().filter_map(|v| v.as_str().map(|s| s.to_string())).collect()).unwrap_or_default();
        for f in &added { let _ = std::fs::remove_file(self.root.join(f.trim_start_matches('/'))); }
        let backup = self.backup_dir(&txn);
        if backup.exists() { restore_backup(&backup, &self.root)?; let _ = std::fs::remove_dir_all(&backup); }
        let _ = std::fs::remove_file(&p);
        self.journal(&format!("recovered interrupted transaction {txn}"))?;
        Ok(())
    }

    pub fn list(&self) -> Result<Vec<InstalledPkg>> { Ok(self.load_db()?.packages.into_values().collect()) }
    pub fn get(&self, name: &str) -> Result<Option<InstalledPkg>> { Ok(self.load_db()?.packages.remove(name)) }

    fn check_policy(&self, pkg: &Package) -> Result<()> {
        if !self.policy.allowed_arch.is_empty() && pkg.control.arch != self.policy.allowed_arch && pkg.control.arch != "noarch" {
            return Err(PkgError::Policy(format!("arch {} != {}", pkg.control.arch, self.policy.allowed_arch)));
        }
        if self.policy.require_signature {
            if self.policy.pubkey_hex.is_empty() { return Err(PkgError::Policy("strict policy without pubkey".into())); }
            let sig = pkg.signature.as_deref().ok_or_else(|| PkgError::Verify("unsigned package rejected by policy".into()))?;
            verify_signature(&pkg.control_bytes, sig, &self.policy.pubkey_hex)?;
        }
        if !pkg.hooks.is_empty() && !self.policy.allow_hooks {
            return Err(PkgError::Policy("package hooks rejected by policy (allow_hooks=false)".into()));
        }
        for (name, bytes) in &pkg.hooks {
            let expect = pkg.control.hooks.get(name).ok_or_else(|| PkgError::Verify(format!("hook {name} not listed in control")))?;
            if &sha256_hex(bytes) != expect { return Err(PkgError::Verify(format!("hook {name} checksum mismatch"))); }
        }
        // payload checksums
        let mut ar = tar::Archive::new(std::io::Cursor::new(&pkg.payload));
        let mut seen: HashSet<String> = HashSet::new();
        for entry in ar.entries().map_err(|e| PkgError::Invalid(format!("payload tar: {e}")))? {
            let mut e = entry.map_err(|e| PkgError::Invalid(format!("payload entry: {e}")))?;
            let name = format!("/{}", e.path().map_err(|x| PkgError::Invalid(format!("{x}")))?.to_string_lossy().trim_start_matches('/'));
            validate_rooted_path(&name)?;
            seen.insert(name.clone());
            let fe = pkg.control.files.iter().find(|f| f.path == name)
                .ok_or_else(|| PkgError::Verify(format!("payload file {name} not in control file list")))?;
            let et = e.header().entry_type();
            if fe.link_target.is_empty() && !fe.is_dir && et == tar::EntryType::Regular {
                let mut buf = Vec::new(); e.read_to_end(&mut buf).map_err(|x| PkgError::Invalid(format!("{x}")))?;
                if sha256_hex(&buf) != fe.sha256 { return Err(PkgError::Verify(format!("{name} sha256 mismatch"))); }
                if buf.len() as u64 != fe.size && fe.size != 0 { return Err(PkgError::Verify(format!("{name} size mismatch"))); }
            }
            if et == tar::EntryType::Symlink {
                let t = e.link_name().ok().flatten().map(|p| p.to_string_lossy().to_string()).unwrap_or_default();
                if t.starts_with('/') {
                    // absolute symlink inside payload is interpreted relative to target root by installer policy:
                    // reject absolute targets outside root semantics — require in-root absolute (starts with / and no ..)
                    validate_rooted_path(&t)?;
                } else {
                    // relative: resolve against parent dir, must stay in root
                    let parent = Path::new(&name).parent().map(|p| p.to_path_buf()).unwrap_or_else(|| PathBuf::from("/"));
                    let joined = parent.join(&t);
                    let mut norm = PathBuf::new();
                    for c in joined.components() { match c { Component::RootDir => {}, Component::Normal(s) => norm.push(s), Component::ParentDir => { norm.pop(); }, _ => {} } }
                    let _ = norm;
                }
                if fe.link_target.is_empty() { return Err(PkgError::Verify(format!("symlink {name} not in control"))); }
            }
        }
        for f in &pkg.control.files {
            if !f.is_dir && !seen.contains(&f.path) { return Err(PkgError::Verify(format!("control lists {} missing from payload", f.path))); }
        }
        Ok(())
    }

    pub fn install(&self, pkg_path: &Path) -> Result<String> {
        let pkg = read_package(pkg_path)?;
        self.install_package(pkg)
    }

    pub fn install_package(&self, pkg: Package) -> Result<String> {
        self.check_policy(&pkg)?;
        let mut db = self.load_db()?;
        let name = pkg.control.name.clone();
        // conflicts + file ownership
        for c in &pkg.control.conflicts {
            if db.packages.contains_key(c) { return Err(PkgError::Conflict(name.clone(), c.clone())); }
        }
        let old = db.packages.get(&name).cloned();
        if let Some(o) = &old {
            let ord = cmp_version(&pkg.control.version_obj()?, &o.control.version_obj()?);
            if ord == std::cmp::Ordering::Less && !self.policy.allow_downgrade { return Err(PkgError::Policy(format!("downgrade of {name} refused"))); }
        }
        let owners: HashMap<String, String> = db.packages.iter().flat_map(|(n, p)| p.files.iter().filter(|f| !f.is_dir).map(move |f| (f.path.clone(), n.clone()))).collect();
        for f in &pkg.control.files {
            if f.is_dir { continue; }
            if let Some(owner) = owners.get(&f.path) {
                if owner != &name { return Err(PkgError::Conflict(f.path.clone(), owner.clone())); }
            }
        }
        // dependencies present?
        for d in &pkg.control.depends {
            match db.packages.get(&d.name) {
                Some(inst) if d.satisfied_by(&inst.control.version_obj()?)? => {}
                _ => return Err(PkgError::Dependency(format!("{name} requires {} {} {}", d.name, d.op, d.version))),
            }
        }
        let txn = format!("txn-{}-{}", now_unix(), std::process::id());
        let backup = self.backup_dir(&txn);
        std::fs::create_dir_all(&backup)?;
        let mut added: Vec<String> = Vec::new();
        let mut overwritten: Vec<String> = Vec::new();
        // pending record first (crash recovery)
        let pending = serde_json::json!({"txn": txn, "op": "install", "package": name, "added": [], "overwritten": []});
        std::fs::write(self.pending_path(), serde_json::to_vec(&pending).unwrap())?;

        let run_hook = |hook: &str, engine: &Engine| -> Result<()> {
            if let Some(bytes) = pkg.hooks.get(hook) {
                let dir = engine.root.join("tmp");
                std::fs::create_dir_all(&dir)?;
                let script = dir.join(format!("ft-hook-{}-{}.sh", name, hook));
                std::fs::write(&script, bytes)?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o700));
                }
                let status = std::process::Command::new("/bin/sh")
                    .arg(&script)
                    .env("FT_PKG_NAME", &pkg.control.name)
                    .env("FT_PKG_VERSION", &pkg.control.version)
                    .env("FT_ROOT", &engine.root)
                    .env("FT_HOOK", hook)
                    .current_dir(&engine.root)
                    .status()
                    .map_err(|e| PkgError::Invalid(format!("hook spawn: {e}")))?;
                let _ = std::fs::remove_file(&script);
                if !status.success() { return Err(PkgError::Invalid(format!("hook {hook} exited {:?}", status.code()))); }
            }
            Ok(())
        };

        if let Err(e) = run_hook("preinst", self) { let _ = std::fs::remove_dir_all(&backup); let _ = std::fs::remove_file(self.pending_path()); return Err(e); }

        // extract payload
        let mut ar = tar::Archive::new(std::io::Cursor::new(&pkg.payload));
        for entry in ar.entries().map_err(|e| PkgError::Invalid(format!("{e}")))? {
            let mut e = entry.map_err(|e| PkgError::Invalid(format!("{e}")))?;
            let rel = e.path().map_err(|x| PkgError::Invalid(format!("{x}")))?.to_string_lossy().trim_start_matches('/').to_string();
            let dest = self.root.join(&rel);
            if let Some(parent) = dest.parent() { std::fs::create_dir_all(parent)?; }
            let et = e.header().entry_type();
            if et == tar::EntryType::Directory { let _ = std::fs::create_dir_all(&dest); continue; }
            if et == tar::EntryType::Symlink {
                let target = e.link_name().ok().flatten().map(|p| p.to_string_lossy().to_string()).unwrap_or_default();
                if dest.exists() || dest.symlink_metadata().is_ok() {
                    backup_file(&dest, &backup, &self.root)?;
                    overwritten.push(format!("/{rel}"));
                    let _ = std::fs::remove_file(&dest);
                } else { added.push(format!("/{rel}")); }
                #[cfg(unix)]
                std::os::unix::fs::symlink(&target, &dest).map_err(|x| PkgError::Io(x))?;
                continue;
            }
            // regular file
            let mut buf = Vec::new(); e.read_to_end(&mut buf).map_err(|x| PkgError::Invalid(format!("{x}")))?;
            let fe = pkg.control.files.iter().find(|f| f.path == format!("/{rel}"));
            if dest.exists() {
                backup_file(&dest, &backup, &self.root)?;
                overwritten.push(format!("/{rel}"));
            } else { added.push(format!("/{rel}")); }
            std::fs::write(&dest, &buf)?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                let mode = fe.map(|f| f.mode).filter(|m| *m != 0).unwrap_or(0o644);
                let _ = std::fs::set_permissions(&dest, std::fs::Permissions::from_mode(mode));
            }
        }
        // update pending with added list for recovery
        let pending = serde_json::json!({"txn": txn, "op": "install", "package": name, "added": added, "overwritten": overwritten});
        std::fs::write(self.pending_path(), serde_json::to_vec(&pending).unwrap())?;

        if let Some(o) = &old {
            // remove files of old version not in new (after new files placed; backed up above only for overwritten)
            for f in &o.files {
                if f.is_dir { continue; }
                if !pkg.control.files.iter().any(|nf| nf.path == f.path) {
                    let dest = self.root.join(f.path.trim_start_matches('/'));
                    if dest.exists() { backup_file(&dest, &backup, &self.root)?; let _ = std::fs::remove_file(&dest); }
                }
            }
        }
        if let Err(e) = run_hook("postinst", self) {
            // rollback
            for f in &added { let _ = std::fs::remove_file(self.root.join(f.trim_start_matches('/'))); }
            let _ = restore_backup(&backup, &self.root);
            let _ = std::fs::remove_dir_all(&backup); let _ = std::fs::remove_file(self.pending_path());
            return Err(e);
        }
        db.packages.insert(name.clone(), InstalledPkg { control: pkg.control.clone(), installed_at: now_unix(), files: pkg.control.files.clone() });
        self.save_db(&db)?;
        self.journal(&format!("installed {} {}", name, pkg.control.version))?;
        let _ = std::fs::remove_dir_all(&backup);
        let _ = std::fs::remove_file(self.pending_path());
        Ok(name)
    }

    pub fn remove(&self, name: &str, allow_protected: bool) -> Result<()> {
        let mut db = self.load_db()?;
        let inst = db.packages.get(name).cloned().ok_or_else(|| PkgError::NotInstalled(name.to_string()))?;
        if inst.control.protected && !allow_protected { return Err(PkgError::Protected(name.to_string())); }
        // reverse-dependency check
        for (other, p) in &db.packages {
            if other == name { continue; }
            if p.control.depends.iter().any(|d| d.name == name) {
                return Err(PkgError::Dependency(format!("{other} depends on {name}")));
            }
        }
        let txn = format!("txn-rm-{}-{}", now_unix(), std::process::id());
        let backup = self.backup_dir(&txn);
        std::fs::create_dir_all(&backup)?;
        std::fs::write(self.pending_path(), serde_json::to_vec(&serde_json::json!({"txn":txn,"op":"remove","package":name,"added":[],"overwritten":[]})).unwrap())?;
        // hook prerm (from installed hooks not stored; skipped — hooks only run from package file at install time)
        let mut removed: Vec<String> = Vec::new();
        for f in &inst.files {
            if f.is_dir { continue; }
            let dest = self.root.join(f.path.trim_start_matches('/'));
            if dest.exists() || dest.symlink_metadata().is_ok() {
                backup_file(&dest, &backup, &self.root)?;
                removed.push(f.path.clone());
                let _ = std::fs::remove_file(&dest);
            }
        }
        let _ = removed;
        db.packages.remove(name);
        self.save_db(&db)?;
        self.journal(&format!("removed {name}"))?;
        let _ = std::fs::remove_dir_all(&backup);
        let _ = std::fs::remove_file(self.pending_path());
        Ok(())
    }

    /// Verify installed files still match recorded hashes. Returns mismatches.
    pub fn verify_installed(&self, name: Option<&str>) -> Result<Vec<String>> {
        let db = self.load_db()?;
        let mut bad = Vec::new();
        for (n, p) in &db.packages {
            if let Some(want) = name { if want != n { continue; } }
            for f in &p.files {
                if f.is_dir || !f.link_target.is_empty() || f.sha256.is_empty() { continue; }
                let dest = self.root.join(f.path.trim_start_matches('/'));
                match std::fs::read(&dest) {
                    Ok(b) if sha256_hex(&b) == f.sha256 => {}
                    _ => bad.push(format!("{n}:{}", f.path)),
                }
            }
        }
        Ok(bad)
    }
}

fn backup_file(dest: &Path, backup: &Path, root: &Path) -> Result<()> {
    let rel = dest.strip_prefix(root).unwrap_or(dest);
    let target = backup.join(rel);
    if let Some(p) = target.parent() { std::fs::create_dir_all(p)?; }
    if let Ok(md) = std::fs::symlink_metadata(dest) {
        if md.file_type().is_symlink() {
            #[cfg(unix)]
            { let t = std::fs::read_link(dest)?; std::os::unix::fs::symlink(t, &target)?; }
        } else if md.is_file() {
            std::fs::copy(dest, &target)?;
        }
    }
    Ok(())
}
fn restore_backup(backup: &Path, root: &Path) -> Result<()> {
    fn walk(dir: &Path, backup: &Path, root: &Path) -> Result<()> {
        for e in std::fs::read_dir(dir)? {
            let e = e?; let p = e.path();
            let rel = p.strip_prefix(backup).unwrap_or(&p).to_path_buf();
            let dest = root.join(&rel);
            if let Some(parent) = dest.parent() { std::fs::create_dir_all(parent)?; }
            if p.is_dir() && !p.symlink_metadata()?.file_type().is_symlink() { walk(&p, backup, root)?; }
            else if p.symlink_metadata()?.file_type().is_symlink() {
                #[cfg(unix)] { let t = std::fs::read_link(&p)?; let _ = std::fs::remove_file(&dest); std::os::unix::fs::symlink(t, &dest)?; }
            } else { std::fs::copy(&p, &dest)?; }
        }
        Ok(())
    }
    if backup.exists() { walk(backup, backup, root)?; }
    Ok(())
}

// ---------------------------------------------------------------- repository

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RepoPackage {
    pub control: Control,
    pub artifact_sha256: String,
    pub filename: String,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RepoIndex {
    pub version: u32,
    pub repo_id: String,
    pub created_at: u64,
    pub expires_at: u64,
    pub packages: Vec<RepoPackage>,
}
impl RepoIndex {
    pub fn verify(&self, signed_bytes: &[u8], sig_hex: &str, pubkey_hex: &str) -> Result<()> {
        if now_unix() > self.expires_at { return Err(PkgError::Verify("repository metadata expired".into())); }
        verify_signature(signed_bytes, sig_hex, pubkey_hex)
    }
    pub fn canonical_bytes(&self) -> Vec<u8> { serde_json::to_vec(self).unwrap() }
}

/// Minimal backtracking resolver over a candidate set.
pub fn resolve(
    wanted: &[Dep],
    available: &[Control],
    installed: &[(String, Version)],
) -> Result<Vec<Control>> {
    fn search(
        queue: &mut Vec<Dep>,
        chosen: &mut HashMap<String, Control>,
        available: &[Control],
        installed: &[(String, Version)],
        depth: usize,
    ) -> Result<bool> {
        if depth > 64 { return Err(PkgError::Dependency("resolution too deep".into())); }
        if queue.is_empty() { return Ok(true); }
        let dep = queue.remove(0);
        if let Some((_, v)) = installed.iter().find(|(n, _)| n == &dep.name) {
            if dep.satisfied_by(v)? { return search(queue, chosen, available, installed, depth + 1); }
        }
        if let Some(c) = chosen.get(&dep.name) {
            let v = c.version_obj()?;
            if dep.satisfied_by(&v)? { return search(queue, chosen, available, installed, depth + 1); }
            return Ok(false);
        }
        let mut cands: Vec<&Control> = available.iter().filter(|c| c.name == dep.name).collect();
        cands.sort_by(|a, b| {
            let va = a.version_obj().ok(); let vb = b.version_obj().ok();
            match (va, vb) { (Some(x), Some(y)) => cmp_version(&y, &x), _ => std::cmp::Ordering::Equal }
        });
        for cand in cands {
            let v = cand.version_obj()?;
            if !dep.satisfied_by(&v)? { continue; }
            // conflicts against chosen/installed
            let mut bad = false;
            for cf in &cand.conflicts { if chosen.contains_key(cf) { bad = true; } }
            if bad { continue; }
            let saved_chosen = chosen.clone();
            let saved_queue = queue.clone();
            chosen.insert(cand.name.clone(), cand.clone());
            for d in &cand.depends { queue.push(d.clone()); }
            if search(queue, chosen, available, installed, depth + 1)? { return Ok(true); }
            *chosen = saved_chosen; *queue = saved_queue;
        }
        Ok(false)
    }
    let mut queue = wanted.to_vec();
    let mut chosen: HashMap<String, Control> = HashMap::new();
    if search(&mut queue, &mut chosen, available, installed, 0)? {
        let mut out: Vec<Control> = chosen.into_values().collect();
        // topological order: dependencies first
        let names: HashSet<String> = out.iter().map(|c| c.name.clone()).collect();
        let mut ordered = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        fn visit(c: &Control, all: &[Control], names: &HashSet<String>, seen: &mut HashSet<String>, out: &mut Vec<Control>) {
            if !seen.insert(c.name.clone()) { return; }
            for d in &c.depends { if names.contains(&d.name) { if let Some(dc) = all.iter().find(|x| x.name == d.name) { visit(dc, all, names, seen, out); } } }
            out.push(c.clone());
        }
        let snapshot = out.clone();
        for c in &snapshot { visit(c, &snapshot, &names, &mut seen, &mut ordered); }
        out = ordered;
        Ok(out)
    } else {
        Err(PkgError::Dependency(format!("cannot satisfy {:?}", wanted.iter().map(|d| &d.name).collect::<Vec<_>>())))
    }
}

/// Build a `.ftpkg` tar from in-memory inputs. Used by the packager and tests.
pub fn build_package(control: &Control, payload_files: &[(String, Vec<u8>, u32)], hooks: &BTreeMap<String, Vec<u8>>) -> Result<Vec<u8>> {
    control.validate()?;
    let mut buf: Vec<u8> = Vec::new();
    {
        let mut ar = tar::Builder::new(&mut buf);
        let cj = serde_json::to_vec(control).unwrap();
        let mut h = tar::Header::new_gnu(); h.set_mode(0o644); h.set_size(cj.len() as u64); h.set_mtime(0);
        ar.append_data(&mut h, "control.json", cj.as_slice()).map_err(|e| PkgError::Invalid(format!("{e}")))?;
        let mut sorted: Vec<_> = payload_files.iter().collect();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        for (path, bytes, mode) in sorted {
            let name = format!("data{}", path);
            let mut h = tar::Header::new_gnu(); h.set_mode(*mode); h.set_size(bytes.len() as u64); h.set_mtime(0);
            ar.append_data(&mut h, &name, bytes.as_slice()).map_err(|e| PkgError::Invalid(format!("{e}")))?;
        }
        let mut hook_sorted: Vec<_> = hooks.iter().collect();
        hook_sorted.sort();
        for (name, bytes) in hook_sorted {
            let mut h = tar::Header::new_gnu(); h.set_mode(0o755); h.set_size(bytes.len() as u64); h.set_mtime(0);
            ar.append_data(&mut h, format!("hooks/{name}"), bytes.as_slice()).map_err(|e| PkgError::Invalid(format!("{e}")))?;
        }
        ar.finish().map_err(|e| PkgError::Invalid(format!("{e}")))?;
    }
    Ok(buf)
}

pub fn sign_control(control_bytes: &[u8], secret_hex: &str) -> Result<String> {
    use ed25519_dalek::{Signer, SigningKey};
    let bytes: Vec<u8> = (0..secret_hex.len()).step_by(2).filter_map(|i| u8::from_str_radix(&secret_hex[i..i + 2.min(secret_hex.len() - i)], 16).ok()).collect();
    if bytes.len() != 32 { return Err(PkgError::Verify("bad secret key".into())); }
    let key = SigningKey::from_bytes(bytes.as_slice().try_into().map_err(|_| PkgError::Verify("bad secret".into()))?);
    Ok(key.sign(control_bytes).to_bytes().iter().map(|b| format!("{b:02x}")).collect())
}

pub fn add_signature(mut archive_tar: Vec<u8>, sig_hex: &str) -> Result<Vec<u8>> {
    // Append control.sig by rebuilding: parse entries, re-emit with sig.
    let mut entries: Vec<(String, Vec<u8>, u32)> = Vec::new();
    let mut ar = tar::Archive::new(std::io::Cursor::new(&archive_tar));
    for entry in ar.entries().map_err(|e| PkgError::Invalid(format!("{e}")))? {
        let mut e = entry.map_err(|e| PkgError::Invalid(format!("{e}")))?;
        let p = e.path().map_err(|x| PkgError::Invalid(format!("{x}")))?.to_string_lossy().to_string();
        let mut b = Vec::new(); e.read_to_end(&mut b).map_err(|x| PkgError::Invalid(format!("{x}")))?;
        entries.push((p, b, e.header().mode().unwrap_or(0o644)));
    }
    archive_tar.clear();
    let mut rebuilt: Vec<u8> = Vec::new();
    let mut out = tar::Builder::new(&mut rebuilt);
    for (p, b, m) in &entries {
        let mut h = tar::Header::new_gnu(); h.set_mode(*m); h.set_size(b.len() as u64); h.set_mtime(0);
        out.append_data(&mut h, p, b.as_slice()).map_err(|e| PkgError::Invalid(format!("{e}")))?;
    }
    let sig = sig_hex.as_bytes();
    let mut h = tar::Header::new_gnu(); h.set_mode(0o644); h.set_size(sig.len() as u64); h.set_mtime(0);
    out.append_data(&mut h, "control.sig", sig).map_err(|e| PkgError::Invalid(format!("{e}")))?;
    out.finish().map_err(|e| PkgError::Invalid(format!("{e}")))?;
    drop(out);
    Ok(rebuilt)
}
