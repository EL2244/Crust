//! Each rule has a bit of its own, so that a test that leaves one out keeps all others.
#![cfg(feature = "lab")]
use frazil_robust::rule::*;

#[test]
fn each_rule_has_a_bit_of_its_own() {
    let all = [
        AUDITED,
        AUDIT_VIEW,
        ROOT,
        TERM_KEYS,
        MASK_OF_U,
        NEW_BATCH,
        HEIGHT,
        ONE_ANSWER,
        SHOWING,
        SENT,
        HELD,
        SKETCH_VIEW,
        FREE,
        KIT_MARK,
        AMONG,
        DISTINCT,
        COIN_KEY,
        KEEPER_KEY,
        FROM_SEEDS,
        OWN_SKETCH,
        CONSTANT,
    ];
    let union = all.iter().fold(0, |sum, x| sum | x);
    assert!(all.iter().all(|x| x.is_power_of_two()) && union.count_ones() as usize == all.len());
}
