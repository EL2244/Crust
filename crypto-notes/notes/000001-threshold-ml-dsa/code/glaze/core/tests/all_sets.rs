//! The rests in all signer sets, by sums over subsets, are those of the big deal.
#[allow(dead_code)]
mod common;
#[path = "common/sets.rs"]
mod sets;

use glaze::params::{self, Row};
use rime_wider::big;
use std::sync::Mutex;

/// Compares each step-th set of a party, and gives the count of all its sets.
fn compare(row: Row, party: usize, step: usize) -> usize {
    let (spec, seed) = (common::spec(&row).unwrap(), [3; 64]);
    let all = (0u64..1 << row.n).filter(|s| s.count_ones() as usize == row.signers && s >> party & 1 == 1);
    let asked: Vec<_> = all.step_by(step).map(|s| (party as u16 + 1, s)).collect();
    let dealt = big::deal(&spec, &seed, &asked).unwrap();
    let (seen, u0) = (Mutex::new((0, 0)), row.recentred().then_some(&dealt.u0[..]));
    assert!(sets::rests(&row, &seed, u0, party, 8, &|set, rest| {
        let due = dealt.rests.iter().find(|r| r.1 == set);
        let mut seen = seen.lock().unwrap();
        *seen = (seen.0 + 1, seen.1 + due.is_some() as usize);
        due.is_none_or(|r| r.3 == rest.x && r.4 == rest.scale)
    }));
    let (sets, compared) = seen.into_inner().unwrap();
    assert_eq!(compared, asked.len());
    sets
}

#[test]
fn the_sums_give_the_rests_of_the_deal() {
    for (row, sets) in [(3, 15), (4, 6), (5, 1)] {
        assert_eq!(compare(params::ROWS_87[row], row, 1), sets);
    }
    assert_eq!(compare(params::row(7, 10).unwrap(), 9, 1), 84);
    assert_eq!(compare(params::ROWS_65_GROUPS[3], 7, 6000), 18_564);
}

#[test]
#[ignore = "14 GB and over 20 minutes"]
fn the_same_at_17_of_25() {
    assert_eq!(compare(params::ROWS_65_GROUPS[5], 11, 200_000), 346_104);
}

#[test]
fn a_failed_rest_ends_the_check() {
    let row = params::row(5, 7).unwrap();
    let seed = (0..8).find(|&s| common::check_every_set(&[row], s, 2).is_ok()).unwrap();
    assert_eq!(sets::all_pass(&row, seed, None, 2), Some(7 * 15));
    assert_eq!(sets::all_pass(&Row { b: row.b / 2, ..row }, seed, None, 2), None);
}

#[test]
fn a_seed_counts_only_where_it_was_checked() {
    let mut counts = [[0; 2]; 2];
    let seeds = [[false, true], [true, false], [false; 2], [true; 2]];
    assert_eq!(seeds.map(|s| sets::tally(&mut counts, |x| s[x])), [false, false, false, true]);
    assert_eq!(counts, [[2, 1], [4, 2]]);
}
