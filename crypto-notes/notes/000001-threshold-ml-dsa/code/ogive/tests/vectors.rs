//! The crate meets its vectors.
#[path = "common/claims.rs"]
mod claims;
#[allow(dead_code)]
mod common;
#[path = "common/vectors_keys.rs"]
mod vectors_keys;

use common::keys;
use harness::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use ogive::Form::{Pairs, Slots, Three};

#[test]
fn key_generation_meets_its_vectors() {
    vectors_keys::check();
}

#[test]
fn whole_runs_meet_their_vectors() {
    let head =
        "Whole runs: a key generation, a pool, a block and a signature. The transcript digests all messages.";
    let mut v = Vectors::open(format!("{}/vectors/runs.txt", env!("CARGO_MANIFEST_DIR")), head);
    let rows = [(Three, 1), (Three, 4), (Three, 7), (Three, 10)].into_iter();
    for (form, row) in rows.chain((13..17).flat_map(|row| [(Pairs, row), (Slots, row)])) {
        let mut meter = Meter::new(if form == Three { 3 } else { 4 }).with_transcript();
        let sig = common::once(&mut meter, form, row, Seeds::Fixed("vectors 1"), true).unwrap();
        v.bytes(&format!("transcript {form:?} {row}"), &meter.transcript());
        v.digest(&format!("signature {form:?} {row}"), &sig.unwrap());
    }
    v.finish();
}

#[test]
fn a_claim_at_the_last_of_64_places_meets_its_vector() {
    let head = "The replies of three signers to a false claim at place 64 of a stage.";
    let mut v = Vectors::open(format!("{}/vectors/late.txt", env!("CARGO_MANIFEST_DIR")), head);
    let (_, replies, opens) = claims::claim(Seeds::Fixed("vectors late"), 64, |_| 64);
    assert_eq!(opens, [false; 3]);
    v.digest("replies", &replies.concat());
    v.finish();
}
