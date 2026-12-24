//! The out-of-domain round of an opening counts the pairs of codewords in the next level's list.
use aggregate_circuits::boolean::opening::errors::{Ledger, code_at};

#[test]
fn the_out_of_domain_round_counts_pairs_in_the_next_list() {
    // So many queries meet the target at the least multiplicity, 3.
    let (mut opening, mut sample) = (Ledger::default(), Ledger::default());
    opening.opening(20, &[(4, 1, 1000, 0), (4, 2, 1000, 0)], 256.0, 128.0);
    let list = code_at(12, 2, 3).list;
    assert_eq!(list, 3.0);
    sample.pin("", 16, list, 256.0);
    let round = opening.0.iter().find(|r| r.0 == "level 0 out-of-domain").expect("the round");
    assert!((round.1 - (240.0 - 3f64.log2())).abs() < 1e-9 && round.1 == sample.min());
}
