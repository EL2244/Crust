//! A run of key generation starts only at a place of the description.
use rime_wider::{Abort, KeyGen, Row, describe, enrol};

#[test]
fn a_number_outside_the_list_starts_no_run() {
    let row = Row::find(7, 10, 0).unwrap();
    let description = describe(&row, &Vec::from_iter((1..=10).map(|i| enrol(&[i; 64])))).unwrap();
    let start = |seed: u8, i| KeyGen::start(&[seed; 64], i, &description, &[1; 32]).err();
    assert_eq!([start(1, 1), start(10, 10)], [None; 2]);
    assert_eq!([start(1, 0), start(10, 11), start(10, u16::MAX)], [Some(Abort::Refused); 3]);
}
