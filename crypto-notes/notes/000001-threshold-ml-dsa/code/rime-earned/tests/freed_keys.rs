//! A public key that a call forms again from a seed to find its place is in no freed block in its packed bytes.
#[path = "support/formed.rs"]
mod formed;

use formed::left;
use rime_earned::groups::{self, Deal, Receiver, Use, run};
use rime_earned::{Abort, Row, fixed_set, pieces};

const STRANGER: [u8; 64] = [99; 64];
const FAULT: (Option<Abort>, [usize; 2]) = (Some(Abort::Fault), [0; 2]);

#[test]
fn on_a_fixed_set() {
    let row = Row::find(201).unwrap();
    let keys: Vec<_> = (1..=3).map(|i| fixed_set::identity_key(&[i; 32]).unwrap()).collect();
    let (d, own) = (fixed_set::describe(&row, b"", &keys), fixed_set::identity_key(&[99; 32]).unwrap());
    let start = |seed| fixed_set::KeyGen::start(&[seed; 32], &d, &[7; 32]).err();
    assert_eq!(left(&own, || start(99)), FAULT);
    assert_eq!(left(&own, || start(2)), (None, [0; 2]));
    // The control: a copy that nothing wipes is found.
    assert_eq!(left(&own, || drop(fixed_set::identity_key(&[99; 32]))).1, [1; 2]);
}

#[test]
fn on_pieces() {
    let row = Row::find(203).unwrap();
    let keys: Vec<_> = (1..=5).map(|i| pieces::enrol(&[i; 64]).unwrap()).collect();
    let (d, own) = (pieces::describe(&row, &keys), pieces::enrol(&STRANGER).unwrap());
    assert_eq!(left(&own, || pieces::enrol(&STRANGER)).1, [0; 2]);
    let start = |seed| pieces::KeyGen::start(&[seed; 64], &d, &[7; 32]).err();
    assert_eq!(left(&own, || start(99)), FAULT);
    assert_eq!(left(&own, || start(2)), (None, [0; 2]));
    assert_eq!(left(&own, || drop(pieces::enrol(&STRANGER))).1, [1; 2]);
}

#[test]
fn on_small_groups() {
    let row = Row::find(205).unwrap();
    let keys: Vec<_> = (1..=row.parties() as u8).map(|i| groups::enrol(&[i; 64]).unwrap()).collect();
    let dealer = Use::Deal(groups::dealer_key(&[98; 64]).unwrap());
    let (dealt, runs) =
        (groups::describe(&row, &dealer, 0, &keys), groups::describe(&row, &Use::Runs, 0, &keys));
    let own = groups::enrol(&STRANGER).unwrap();
    assert_eq!(left(&own, || groups::enrol(&STRANGER)).1, [0; 2]);
    let start = |seed| run::KeyGen::start(&[seed; 64], &runs, 1, &[7; 64]).err();
    let ask = |seed| Receiver::start(&[seed; 64], &dealt, &[7; 64]).err();
    let deal = |seed| Deal::new(&[seed; 64], &dealt, &[], &[7; 64]).err();
    assert_eq!([left(&own, || start(99)), left(&own, || ask(99)), left(&own, || deal(99))], [FAULT; 3]);
    // The twins find their places. The dealer then stops, since it has no asks.
    assert_eq!([start(2), ask(2), deal(98)], [None, None, Some(Abort::Refused)]);
    assert_eq!(left(&own, || drop(groups::enrol(&STRANGER))).1, [1; 2]);
}
