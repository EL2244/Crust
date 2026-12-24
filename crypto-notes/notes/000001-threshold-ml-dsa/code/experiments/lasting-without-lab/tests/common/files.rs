//! The files of vectors, and the test on the build.
use harness::vectors::{Vectors, read};

/// Whether the features for tests are on.
pub const LAB: bool = cfg!(feature = "lab");

/// The file of this crate on one run. It stops unless the build is the one that the features of this crate name.
pub fn open(name: &str, head: &str, small: bool) -> Vectors {
    assert_eq!(small, LAB, "a small form is read under lab alone, so run this crate alone");
    assert!(LAB || std::env::var_os("WRITE_VECTORS").is_none(), "the build with lab writes the files");
    Vectors::open(format!("{}/vectors/{name}.txt", env!("CARGO_MANIFEST_DIR")), head)
}

/// These bytes stand under this name in a file of a crate in the folder glaze.
pub fn stands(file: &str, name: &str, bytes: &[u8]) {
    let lines = read(format!("{}/../../glaze/{file}.txt", env!("CARGO_MANIFEST_DIR")));
    assert!(lines.contains(&(name.into(), harness::hex(bytes))), "{name}");
}
