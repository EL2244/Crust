//! Computes a checksum of the sources. It guards against accidents, so it need not be cryptographic.

use std::path::{Path, PathBuf};

fn entries(directory: &Path) -> Vec<PathBuf> {
    let entries = directory.read_dir().expect("a source directory");
    let mut paths: Vec<_> = entries.map(|entry| entry.expect("an entry").path()).collect();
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

/// The workspace's manifest, and everything in every crate but its tests and examples.
pub(crate) fn sources() -> impl Iterator<Item = PathBuf> {
    let parts = entries(Path::new("..")).into_iter().flat_map(|package| entries(&package));
    let parts = parts.filter(|path| !path.ends_with("tests") && !path.ends_with("examples"));
    parts.chain(["../../Cargo.toml".into()])
}

fn main() {
    let watched = sources().inspect(|path| println!("cargo::rerun-if-changed={}", path.display()));
    println!("cargo::rustc-env=SOURCE_CHECKSUM={:016x}", watched.fold(0xcbf2_9ce4_8422_2325, checksum));
}
