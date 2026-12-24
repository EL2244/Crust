//! Computes `SOURCE_CHECKSUM`. It guards against accidents, so it need not be cryptographic.

use std::path::{Path, PathBuf};

/// The entries of a directory in order, without hidden ones.
fn entries(directory: &Path) -> Vec<PathBuf> {
    let entries = directory.read_dir().expect("a source directory").map(|entry| entry.expect("an entry"));
    let visible = entries.filter(|entry| !entry.file_name().as_encoded_bytes().starts_with(b"."));
    let mut paths: Vec<_> = visible.map(|entry| entry.path()).collect();
    paths.sort();
    paths
}

/// Continues an FNV-1a checksum with every file under `path`.
fn checksum(sum: u64, path: PathBuf) -> u64 {
    if path.is_dir() {
        return entries(&path).into_iter().fold(sum, checksum);
    }
    let bytes = std::fs::read(path).expect("a source file");
    bytes.into_iter().fold(sum, |sum, byte| (sum ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3))
}

/// The workspace's manifest, and everything in every crate but its `tests` and `examples` directories.
/// Data files count too: the tables in `faest` are linear maps of the circuit.
pub(crate) fn sources() -> impl Iterator<Item = PathBuf> {
    let packages = entries(Path::new("..")).into_iter().filter(|path| path.is_dir());
    let parts = packages.flat_map(|package| entries(&package)).chain(["../../Cargo.toml".into()]);
    parts.filter(|path| !["tests", "examples"].iter().any(|name| path.ends_with(name)))
}

fn main() {
    let watched = sources().inspect(|path| println!("cargo::rerun-if-changed={}", path.display()));
    println!("cargo::rustc-env=SOURCE_CHECKSUM={:016x}", watched.fold(0xcbf2_9ce4_8422_2325, checksum));
}
