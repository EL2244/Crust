//! A block keeps its picks in boxes, in each form, so that an empty place has no room for kappa c.
#[allow(dead_code)]
mod common;
#[path = "../../core/tests/picks_support/mod.rs"]
mod picks_support;

use common::{Source, bound, rig};
use pingo::bound::Form;
#[cfg(feature = "lab")]
use pingo::lab::Cheat;

/// Under lab the last attempt of the first block is void at each signer.
#[test]
fn a_block_keeps_its_picks_in_boxes() {
    let none = |form: &str| {
        let (boxes, lists) = picks_support::found();
        assert!(boxes >= 3 && lists == 0, "{form}: {boxes} {lists}");
    };
    let mut run = rig::ready(2, 3, Source::Middle(0), &|_, _| {});
    #[cfg(feature = "lab")]
    for (i, p) in run.pools.iter_mut().enumerate() {
        p.iter_mut().for_each(|p| p.cheat(Cheat { void: Some((0, 2, i)), ..Cheat::default() }));
    }
    (0..2).for_each(|b| drop(run.whole(b)));
    drop(run);
    none("plain");
    for form in [Form::Bound, Form::Late] {
        let mut run = bound::ready_as(form, 2, 3, Source::Middle(0));
        #[cfg(feature = "lab")]
        for (i, s) in run.signers.iter_mut().enumerate() {
            s.iter_mut().for_each(|s| s.pool.cheat(Cheat { void: Some((0, 2, i)), ..Cheat::default() }));
        }
        (0..2).for_each(|b| drop(run.whole(b)));
        drop(run);
        none("bound");
    }
    picks_support::control();
}
