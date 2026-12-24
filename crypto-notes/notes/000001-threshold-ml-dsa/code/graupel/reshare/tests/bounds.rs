//! The sizes of a committee and the value of the lists at 0, each at its bound.
#[path = "../../core/tests/common/mod.rs"]
mod common;
#[path = "common/mod.rs"]
mod resharing;

use common::clear::{self, Clear};
use graupel::Abort;
use graupel::dealer::{Dealt, deal_with};
use graupel::sharing;
use graupel::table::Table;
use graupel_fhe::opening::PRIMES;
use graupel_reshare::{Committee, Coordinator, kem_public_key};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use std::sync::mpsc::channel;
use std::time::Duration;

fn host(k: usize) -> [u8; 64] {
    fixed("graupel/bounds host", k as u64)
}

fn committee(threshold: u8, order: u64, hosts: std::ops::Range<usize>) -> Committee {
    Committee { threshold, order, keys: hosts.map(|k| kem_public_key(&host(k))).collect() }
}

/// A key of 2 of 3 on the engine in the clear.
fn key() -> (Dealt, Table<Clear>) {
    let mut dealt = deal_with(2, 3, &fixed("graupel/bounds key", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    committee(2, 0, 0..3).register(&mut dealt).unwrap();
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    (dealt, table)
}

#[test]
fn a_new_committee_has_a_threshold_from_2_to_its_size_and_at_most_128_parties() {
    let (dealt, old) = (key().0, committee(2, 0, 0..3));
    for (t, n, due) in
        [(0, 3, false), (1, 3, false), (2, 2, true), (4, 3, false), (128, 128, true), (2, 129, false)]
    {
        let started = Coordinator::start(&dealt.group, &old, &committee(t, 1, 3..3 + n), &[1, 2]);
        assert_eq!(started.err(), (!due).then_some(Abort::BadTask), "{t} of {n}");
    }
}

/// New party 1 gets lists on the line through its own list and a chosen first value at 0. If the value passes, the tags
/// on the handle stop the run one step later.
fn values_at_zero() {
    let ((dealt, table), hosts) = (key(), Vec::from_iter((0..6).map(host)));
    let (new, size, cap) = (committee(2, 1, 3..6), sharing::length(40), 1i128 << 85);
    for (value, due) in [(cap - 1, true), (cap, false), (1 - cap, true), (-cap, false)] {
        let mut meter = Meter::new(6);
        meter.tamper(move |hop, mut lists| {
            if hop.party == 3 && !hop.from_party && lists.len() == 3 * size {
                let own = sharing::read(&lists[..size], 40).unwrap();
                for x in [2, 3] {
                    let list = &mut lists[(x - 1) * size..x * size];
                    let mut values = sharing::read(list, 40).unwrap();
                    for (limb, &p) in PRIMES.iter().enumerate() {
                        let on_line = value + x as i128 * (own[40 * limb] as i128 - value);
                        values[40 * limb] = on_line.rem_euclid(p as i128) as u32;
                    }
                    list.copy_from_slice(&sharing::write(&values));
                }
            }
            Some(lists)
        });
        let run =
            resharing::run(&mut meter, &dealt, &table, &hosts, &[1, 3], &new, Seeds::Fixed("bounds"), 0);
        let why = run.err().unwrap();
        assert!(why.contains(if due { "BadTag" } else { "SharesFalse" }), "{value}: {why}");
    }
}

/// The test of the value also ends.
#[test]
fn the_value_at_zero_has_size_below_2_to_the_85() {
    let (done, wait) = channel();
    std::thread::spawn(move || {
        values_at_zero();
        done.send(())
    });
    assert_eq!(wait.recv_timeout(Duration::from_secs(45)), Ok(()));
}
