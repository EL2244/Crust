//! The Keccak units of the slot circuit, on words that are known before they run.
mod common;
use aggregate_reference::circuit::{Circuit, slot_of};
use aggregate_reference::tables::parse;

#[test]
fn a_unit_is_held_against_known_words() {
    let c = Circuit::decode(&parse(&common::term_list(16)).unwrap()).unwrap();
    let mut s = slot_of(&[9; 64], &[[5; 256]; 6], &[[false; 256]; 6]);
    assert!(c.run(&mut s, &[0, 0], &[]).unwrap().holds());
    assert!(c.run(&mut s, &[0, 0], &[]).unwrap().holds());
    // Lane 7 after round 5 of unit 3.
    s.value[256 * 7 + 24 * 3 + 5] ^= 1 << 40;
    assert_eq!(c.run(&mut s, &[0, 0], &[]).unwrap().broken, [(519 + 3, 0, 0)]);
}
