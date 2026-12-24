//! Picks leave no unset byte on the heap, which could hold kappa c.
#[allow(dead_code)]
mod common;
mod picks_support;

use glaze::fips::Public;
use glaze::params::Format;
use glaze::session::Signer;
use glaze::steer::Table;
use glaze::{dealer, params};
use harness::Meter;
use harness::seed::Seeds;
use std::sync::Arc;

/// Runs two blocks of three attempts, and gives what the search finds. A table for another format voids each attempt.
fn run(void: bool) -> (usize, usize) {
    let (row, seeds) = (params::Row { per_block: 3, ..params::row(8, 8).unwrap() }, Seeds::Fixed("picks"));
    let deal = |s| dealer::any::deal_for(row, glaze_proof::Params::level192(), &seeds.get("deal", 0, s)).ok();
    let (mut group, keys) = (0..8).find_map(deal).unwrap();
    if void {
        let other = Public::from_parts(Format::MlDsa87, [1; 32], &[[0; 256]; 8], &[[0; 256]; 8]);
        let g = Arc::get_mut(&mut group).unwrap().parts();
        *g.steering = Table::new(&other, row.dev2, g.derived.cell);
    }
    let mut signers: Vec<_> = keys.into_iter().map(|k| Signer::new(Arc::clone(&group), k)).collect();
    let (mut meter, set) = (Meter::new(8), (0..8).collect::<Vec<_>>());
    let pass = common::into_window;
    let pre = common::prepare_changed(&mut meter, &group, &mut signers, &set, 2, seeds, 0, &pass).unwrap();
    let mut next = 0;
    let signed = common::sign(&mut meter, &group, &mut signers, &set, &pre, &mut next, b"m", seeds, 0);
    assert!(!void || (matches!(signed, Err(common::Fail::Exhausted)) && next == 2));
    drop(signers);
    picks_support::found()
}

#[test]
fn a_block_keeps_its_picks_in_boxes() {
    let (boxes, lists) = run(false);
    assert!(boxes >= 3 && lists == 0, "{boxes} {lists}");
    assert_eq!(run(true), (0, 0), "void attempts");
    picks_support::control();
}
