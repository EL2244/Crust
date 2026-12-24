//! A pool wipes the list of its blocks, whose unset words can hold old bytes of the stack.
mod blocks_support;
#[allow(dead_code)]
mod common;

use blocks_support::freed;
use common::bound::{Signer, Step};
use common::{Source, bound, rig};
use pingo::bound::Form;

/// A block takes five words in each form. Two blocks of eleven serve, and the others stay as Roots left them.
#[test]
fn a_dropped_pool_frees_its_blocks_wiped() {
    let mut run = rig::ready(11, 2, Source::Middle(0), &|_, _| {});
    (0..2).for_each(|b| drop(run.whole(b)));
    assert_eq!(freed(std::mem::take(&mut run.pools), 55), (5, 0), "plain");
    for form in [Form::Bound, Form::Late] {
        let mut run = bound::ready_as(form, 11, 2, Source::Middle(0));
        (0..2).for_each(|b| drop(run.whole(b)));
        assert_eq!(freed(std::mem::take(&mut run.signers), 55), (10, 0), "bound");
    }
    blocks_support::control();
}

/// A step of the pool out of turn ends it. The plain list goes at once, and the list of the bound form then or at the
/// drop. An echo is refused on each of these pools, which wait for none.
#[test]
fn an_ended_pool_frees_its_blocks_wiped() {
    for (form, step) in [(Form::Bound, Step::Echo), (Form::Late, Step::Echo), (Form::Late, Step::Toss)] {
        let mut run = bound::ready_as(form, 11, 2, Source::Middle(0));
        (0..2).for_each(|b| drop(run.whole(b)));
        let ends = Ends(std::mem::take(&mut run.signers), step, vec![0; 32]);
        assert_eq!(freed(ends, 55), (10, 0));
    }
}

/// A false echo ends a pool that waits for the true one.
#[test]
fn a_false_echo_frees_the_blocks_wiped() {
    let mut run = bound::ready_as(Form::Late, 11, 2, Source::Middle(0));
    for wrong in [vec![0; 32], vec![0; 31]] {
        let waiting = (0..5).map(|place| Some(run.at(place).copy_before(1))).collect();
        assert_eq!(freed(Ends(waiting, Step::Echo, wrong), 55), (10, 0));
    }
}

/// Signers that take a step which they refuse, when this value drops.
struct Ends(Vec<Option<Signer>>, Step, Vec<u8>);

impl Drop for Ends {
    fn drop(&mut self) {
        self.0.iter_mut().flatten().for_each(|s| assert!(s.step(&self.1, &self.2).is_err()));
    }
}
