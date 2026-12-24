//! Each rule has a bit of its own, so that a test that leaves one out keeps all others.
use frazil::rule::*;

#[test]
fn each_rule_has_a_bit_of_its_own() {
    #[allow(unused_mut)]
    let mut all = vec![
        COIN_KEY,
        ALL_SETS,
        SIZES,
        DISTINCT,
        SHOWING,
        FORGET,
        REJECT_KEY,
        KEEPER_KEY,
        KIT_MARK,
        DIGEST,
        POSITION,
        HIDDEN_COIN,
        COMMIT_ONCE,
        COVERS,
        OTHER_COVERS,
        ROW_NUMBER,
        GAMMA,
        FREE,
        FAIR_ROUNDING,
        SIGN,
        SIGNED_FORM,
        SENDERS,
        SECOND_MU,
        MOVE_BODY,
        MOVE_BOUND,
        APPROVAL,
        APPROVED_LIST,
        APPROVED_MESSAGE,
    ];
    #[cfg(feature = "sealed")]
    all.extend([GUARDS, SEEDS, TAGS, NAMED, ADMITTED]);
    #[cfg(feature = "levers")]
    all.extend([GROUPS, PIECES, FORM, REST_CHAIN, ZEROS]);
    let union = all.iter().fold(0, |sum, x| sum | x);
    assert!(all.iter().all(|x| x.is_power_of_two()) && union.count_ones() as usize == all.len());
}
