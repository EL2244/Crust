//! What the coordinator makes of unlocked points.
#![cfg(feature = "lab")]
use frazil_large::coordinator::response;
use frazil_large::profile::{PLACES, Profile};

#[test]
fn a_point_that_is_no_residue_gives_no_response() {
    let (p, signers, e) = (Profile::row(5, 7, 2).unwrap(), [0, 1, 2, 3, 4], [7; PLACES[0]]);
    let mut points = vec![vec![0; seed_engine::wire::bytes(p.bundles(), 23)]; 5];
    assert_eq!(response(&p, &signers, &points, &e), Some(e.to_vec()));
    points[1][..3].copy_from_slice(&mldsa::Q.to_le_bytes()[..3]);
    assert_eq!(response(&p, &signers, &points, &e), None);
}
