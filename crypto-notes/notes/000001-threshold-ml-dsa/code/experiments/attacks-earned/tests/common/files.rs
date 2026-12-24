//! The files of the drivers, with the stored one at its place from this crate.
#[path = "../../../../rime-earned/tests/common/files.rs"]
mod theirs;
#[allow(unused_imports)]
pub use theirs::{make, unit};

/// Glaze's file for the seed of 32 bytes of value 1.
pub fn stored() -> Vec<u8> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../specs/reference/glaze-centred-reduced.bin");
    std::fs::read(path).expect("the stored file")
}
