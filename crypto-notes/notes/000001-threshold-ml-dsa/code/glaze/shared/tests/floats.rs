//! The library names floating point in the proposals for the public rotation and its matrix alone.
mod floats_support;
use floats_support::{floats, names};

#[test]
fn floats_stand_in_the_proposals_alone() {
    let found = floats(concat!(env!("CARGO_MANIFEST_DIR"), "/src").as_ref());
    let allowed =
        ["", " computed", " estimate", " float", " matrix", " propose", " refill", " rounded", " sweep"];
    assert_eq!(found, allowed.map(|x| format!("rotation.rs{x}")));
    assert!(
        ["x as f64", "1f32", "c_double", "y * 0.5", "2. * y", "1e-5", "1_0e3", "1E0"].into_iter().all(names)
    );
    assert!(!names("x.0[0..2].len() + 0x1e3 + 1.max(e)"));
}
