//! Each rule has a bit of its own, so that a test that leaves one out keeps all others.
#![cfg(feature = "lab")]
use outside_tables::rule::*;

#[test]
fn each_rule_has_a_bit_of_its_own() {
    let all = [
        COIN_TEST,
        VERDICT,
        CLOSING,
        RESPOND_AFTER,
        LIVE,
        ORDER,
        FINAL,
        SHOWING,
        TOKEN_MARK,
        TOKEN_ATTEMPT,
        WRAPS,
        SCREENS,
        FACTORS,
        BOTH_TOKENS,
        KIT_FACTORS,
        KIT_MARK,
        MAKER_PADS,
        DISTINCT,
        PASSED,
        DIGEST,
        PICK,
    ];
    let union = all.iter().fold(0, |sum, x| sum | x);
    assert!(all.iter().all(|x| x.is_power_of_two()) && union.count_ones() as usize == all.len());
}
