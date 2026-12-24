//! The numbers of the rules that tests leave out.
#![cfg(feature = "lab")]
use large_engine::rule::*;

#[test]
fn each_rule_has_a_bit_of_its_own() {
    let all = [
        LIST_ENDS, LIST_OWN, LIST_MACS, JOIN, FIRST, SECOND, NOTES, FORM, LAST_SUM, MIX, ECHO_ENDS,
        GROUP_ECHO, ON_NODE, KEPT_ROWS, ROOT_ROW, IOTA_ROW, DOMAIN, RAISED, BLIND, Y0, X0,
    ];
    assert_eq!(all.iter().fold(0, |x, rule| x | rule).count_ones() as usize, all.len());
    assert!(all.iter().all(|rule| rule.is_power_of_two()));
}
