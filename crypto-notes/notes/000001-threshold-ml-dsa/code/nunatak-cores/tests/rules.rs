//! The rules that tests leave out.
#![cfg(feature = "lab")]
use nunatak_cores::rule::*;

/// A test that leaves out one rule leaves out no other.
#[test]
fn each_rule_has_a_bit_of_its_own() {
    let items = [SPEND, PART, SETS, LOCK, DROP_AT_FAIL, VOID, ONCE, APPROVALS];
    let pads = [TAGS, PADS, PAD_ATTEMPT, PAD_STEP, PAD_MESSAGE, PAD_VIEW, TAG_TARGET];
    let tests = [MARGIN, REMAINDER, MASK_RANGE, HINTS, NONCE_RANGE];
    let all = [&items[..], &pads, &tests].concat();
    assert!(all.iter().all(|r| r.is_power_of_two()));
    assert_eq!(all.iter().fold(0, |x, r| x | r).count_ones() as usize, all.len());
}
