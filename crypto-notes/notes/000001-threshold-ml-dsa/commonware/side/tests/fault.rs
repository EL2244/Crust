//! The mark of a fault in signing holds for the whole process, so this test has a process of its own.

mod common;

use chain_scheme::{Backend, Plain};
use chain_side::mocks::IdealRoot;
use chain_side::range::kind::{DEAL, HELLO, JOIN, REPLY};
use chain_side::range::{ENTRY, Range, SPOILS};
use chain_side::wire::Message;
use chain_side::{Config, Ranges};
use common::World;
use std::sync::atomic::Ordering::SeqCst;

#[test]
fn nothing_leaves_after_a_fault_in_signing() {
    let mut world = <World>::rooted(4, Config::default(), 1);
    world.run(40);
    let before = world.sent.clone();
    world.run(8);
    assert!(world.sent.iter().zip(&before).all(|(now, then)| now > then));
    Plain::faulted().store(true, SeqCst);
    let before = world.sent.clone();
    world.run(40);
    assert_eq!(world.sent, before);
    // The mark comes while an attempt is under way.
    for wait in (0..130).step_by(10) {
        Plain::faulted().store(false, SeqCst);
        let mut world = <World>::rooted(4, Config::default(), 1);
        world.run(20);
        world.wait(wait);
        Plain::faulted().store(true, SeqCst);
        let before = (world.signed.len(), world.cards.len());
        world.run(5);
        assert_eq!((world.signed.len(), world.cards.len()), before);
    }
    // The mark comes while keys are vouched and the root signs.
    for wait in (0..3000).step_by(100) {
        Plain::faulted().store(false, SeqCst);
        let mut world = <World>::rooted(4, Config::default(), 1);
        world.wait(wait);
        Plain::faulted().store(true, SeqCst);
        let before = world.cards.len();
        world.run(5);
        assert_eq!(world.cards.len(), before);
    }
    // A signature or a seal that fails its own test sets the mark, and so does a missing one.
    for spoils in [0, 3, 4, 1, 5, 6, 2] {
        Plain::faulted().store(false, SeqCst);
        SPOILS.store(spoils, SeqCst);
        let ranges = Ranges { shift: 12, keys: 3, spares: (6, 3), pace: 100_000 };
        let config = Config { slots: 32, window: 10, ranges, ..Config::default() };
        let mut world = World::<IdealRoot, Range>::plain(4, config, 1);
        world.run(24);
        assert_eq!(Plain::faulted().load(SeqCst), spoils > 0);
        assert_eq!(world.seen.iter().any(|seen| seen.2 == REPLY + DEAL), [0, 4].contains(&spoils));
    }
    // The term turns while the result of the join is on its way.
    Plain::faulted().store(false, SeqCst);
    let ranges = Ranges { shift: 12, keys: 3, spares: (6, 3), pace: 100_000 };
    let config = Config { slots: 32, window: 10, ranges, ..Config::default() };
    let mut world = World::<IdealRoot, Range>::plain(4, config, 1);
    world.slow = vec![100; 4];
    while !world.seen.iter().any(|(_, from, kind)| *from == 0 && *kind == JOIN) {
        world.wait(5);
    }
    world.wait(55);
    SPOILS.store(0, SeqCst);
    world.turn(&[0, 1, 2, 3]);
    world.run(10);
    assert!(Plain::faulted().load(SeqCst));
    // A coordinator that shows member 1 a list with no entry of its own makes it refuse the join, and no more.
    Plain::faulted().store(false, SeqCst);
    let ranges = Ranges { shift: 12, keys: 3, spares: (6, 3), pace: 100_000 };
    let config = Config { slots: 32, window: 10, ranges, ..Config::default() };
    let mut world = World::<IdealRoot, Range>::plain(4, config, 1);
    let hide = |_, to, mut message| {
        if let (1, Message::Piece { kind: HELLO, body, .. }) = (to, &mut message) {
            body[8 + ENTRY..8 + 2 * ENTRY].fill(0);
        }
        Some(message)
    };
    world.faults.insert(0, Box::new(hide));
    world.run(12);
    let sent = |kind| world.seen.iter().any(|seen| (seen.1, seen.2) == (1, kind));
    assert!(sent(REPLY + HELLO) && !sent(REPLY + JOIN));
    assert!(world.seen.iter().any(|seen| (seen.1, seen.2) == (2, REPLY + JOIN)));
    assert!(!Plain::faulted().load(SeqCst));
}
