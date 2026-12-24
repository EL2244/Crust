//! The checksum that `build.rs` computes.

#[expect(dead_code)]
#[path = "../build.rs"]
mod build;

#[test]
fn the_checksum_covers_code_and_tables() {
    for needed in ["tf-rep3/src", "tf-circuit/src", "faest/src", "faest/tables"] {
        assert!(build::sources().any(|path| path.ends_with(needed)), "{needed}");
    }
}
