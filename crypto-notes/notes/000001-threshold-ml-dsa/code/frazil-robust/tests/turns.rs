//! Calls out of turn and parts of no kind change nothing, and a timer ends its lists.
#![cfg(feature = "lab")]
mod common;

use common::World;
use common::play::{Play, stock};
use frazil_robust::Abort::{Malformed, Order};
use frazil_robust::letter::SEAL;
use harness::{Meter, seed::Seeds};
use std::sync::mpsc;
use std::time::Duration;

#[test]
fn a_message_that_meets_open_work_is_not_kept() {
    let (mut w, mut m) = (World::dealt(1, Seeds::Run(5), false), Meter::new(4));
    let turn = w.coordinator.prepare(3, true).unwrap();
    assert!(w.coordinator.begin(b"", b"m").is_err_and(|why| why == Order));
    w.drive(&mut m, turn, (b"", b""));
    assert!(w.coordinator.resume().is_err_and(|why| why == Order));
    assert!(w.coordinator.begin(b"", b"m").is_ok());
}

/// One list, which holder 1 has taken.
fn listed() -> (World, Play) {
    let mut w = World::dealt(1, Seeds::Run(2), true).small(4);
    let items = stock(&mut w);
    let mut x = Play::new(&w, 0b111, b"m", items[2][0], &[(items[0][0], items[1][0])]);
    x.hand(&mut w, 1).unwrap();
    (w, x)
}

#[test]
fn a_part_of_no_kind_is_malformed_with_or_without_a_list() {
    let (mut w, x) = listed();
    for (j, kind) in [0, 1].into_iter().flat_map(|j| (SEAL + 1..128).map(move |kind| (j, kind))) {
        let before = w.parties[j].held();
        assert_eq!(
            (w.parties[j].take(None, &x.part(kind, &[])), w.parties[j].held()),
            (Err(Malformed), before)
        );
    }
}

/// The call runs on a thread of its own, so that a loop with no end fails the test.
#[test]
fn forget_returns_and_leaves_no_list() {
    let (mut party, (to, from)) = (listed().0.parties.remove(1), mpsc::channel());
    assert_eq!(party.held()[3..], [1, 0]);
    std::thread::spawn(move || {
        party.forget(u64::MAX);
        to.send(party.held())
    });
    assert_eq!(from.recv_timeout(Duration::from_secs(20)).unwrap()[3..], [0, 0]);
}
