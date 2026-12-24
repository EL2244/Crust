//! With no feature, keys among 25 sign on dealt masks, with the bytes of the vectors.
#[allow(dead_code)]
mod common;
use common::{generated, meets};
use glaze_helped::Layout;
use glaze_helped::rows::{self, Plan};
use harness::Meter;
use harness::seed::Seeds;

/// The small rows on dealt masks do not exist in this build.
#[test]
fn small_rows_on_dealt_masks_are_absent() {
    assert!(rows::find_dealt(5, 11).is_none() && rows::find_dealt(7, 10).is_none());
    assert!(rows::find_dealt(25, 10).is_some() && rows::find_dealt(25, 11).is_some());
}

#[test]
fn dealt_masks_among_25_meet_the_vectors() {
    for (cell, receivers) in [(11, 4), (10, 6)] {
        let plan = Plan::dealt(&rows::find_dealt(25, cell).expect("a row"), 13, receivers).expect("a plan");
        let (mut meter, seeds) = (Meter::new(25).with_transcript(), Seeds::Fixed("vectors"));
        let (made, name) =
            (generated(&mut meter, &plan, seeds), format!("25 holders, {cell} bits, {receivers} on a key"));
        let key = vec![
            ("transcript of key generation", meter.transcript().to_vec()),
            ("kid", made.filed[0].to_vec()),
        ];
        meets("dealt-generated", &name, key, 2);
        let lines = common::dealt(&mut meter, &made, Layout { blocks: 6, attempts: 16 }, (seeds, cell == 10));
        meets("dealt-generated", &name, lines.expect("a signature"), 8);
    }
}
