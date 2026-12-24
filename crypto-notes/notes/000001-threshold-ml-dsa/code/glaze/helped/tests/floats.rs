//! The library names no floating point.
#[path = "../../shared/tests/floats_support/mod.rs"]
mod floats_support;

#[test]
fn no_float_stands_in_the_library() {
    assert_eq!(floats_support::floats(concat!(env!("CARGO_MANIFEST_DIR"), "/src").as_ref()), [""; 0]);
}
