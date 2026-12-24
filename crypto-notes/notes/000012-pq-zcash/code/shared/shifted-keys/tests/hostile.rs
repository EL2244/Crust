//! The toy ledger refuses sums that wrap and a note spent twice in one body.
use shifted_keys::{model::*, words::*};
const CHAIN: Chain = Chain { net: 1, id: [0x11; 32] };

#[test]
fn sums_do_not_wrap() {
    let (l, mut x, au) = (Ledger::default(), rng("wrap", 0), [5; 32]);
    let note = l.mint(&mut x, au, 10);
    for (note, pay, feemax, holds) in [(Some(note), 9, 1, true), (Some(note), u64::MAX, 1, false), (None, 0, 0, true), (None, u64::MAX, 1, false)] {
        let group = Group::new(&mut x, note, pay, feemax);
        let open = group.open(&CHAIN, &au, 0, 1);
        assert_eq!(l.value(&CHAIN, &value_public(&open.word(&CHAIN), &group.nf(), 0, 0), &Value { open, group }), holds);
    }
}
#[test]
fn one_note_is_spent_once_in_a_body() {
    let body = |nfs: Vec<Word>| Body { cells: vec![ZERO; nfs.len()], nfs, extra: vec![], memo: ZERO, expiry: 9, branch: 1 };
    let l = Ledger::default();
    assert!(!l.mine(&body(vec![[1; 32], [1; 32]])));
    assert!(l.mine(&body(vec![[1; 32], ZERO, ZERO])) && !l.mine(&body(vec![[1; 32]])));
}
