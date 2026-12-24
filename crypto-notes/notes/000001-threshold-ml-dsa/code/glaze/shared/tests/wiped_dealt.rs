//! The calls that take dealt coins overwrite the stack, as Roots does.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use common::bound::Step;
use common::{Source, bound, rig};
use pingo::bound::Form;
use pingo::coordinator::Coordinator;
use pingo::engine::{Coins, Layout};
use pingo::session::Pool;
use std::hint::black_box;
use std::sync::Arc;

const PAINT: u8 = 0xa7;

/// Runs a call on a painted stack, and counts the bytes of paint from 160 to 240 KiB below.
#[inline(never)]
fn paint_left(call: &mut dyn FnMut()) -> usize {
    #[inline(never)]
    fn paint() {
        black_box(&mut [PAINT; 1 << 18]);
    }
    let here = 0u8;
    let top = black_box(&here as *const u8 as usize);
    paint();
    call();
    // SAFETY: paint has touched these bytes of the thread's stack. A read of a dead frame lies outside Rust's rules.
    (160 << 10..240 << 10).filter(|i| unsafe { ((top - i) as *const u8).read_volatile() } == PAINT).count()
}

#[test]
fn dealt_coins_wipe_the_stack() {
    let (keys, layout) = (rig::small(), Layout { blocks: 2, attempts: 2 });
    let (mut c, request) = Coordinator::new(keys[0].group().clone(), keys[0].set(), layout).unwrap();
    let name = |k| Pool::name(Arc::clone(k), &request, layout, &[3; 64]).unwrap();
    let (mut pools, fresh): (Vec<_>, Vec<_>) = keys.iter().map(name).unzip();
    pools[0].start_dealt(&c.named(&fresh).unwrap()).unwrap();
    let coins = || Coins { masked: vec![0; 4], digest: [0; 64] };
    assert_eq!(paint_left(&mut || drop(pools[0].coins_dealt(coins(), &[4; 32]).unwrap())), 0, "plain");
    for (form, after) in [(Form::Bound, 3), (Form::Late, 4)] {
        let mut signer = bound::ready_as(form, 2, 2, Source::Middle(0)).at(0).copy_before(after);
        let step = Step::Dealt(vec![0; 4]);
        assert_eq!(paint_left(&mut || drop(signer.step(&step, &[]).unwrap())), 0, "bound");
    }
    assert_eq!(paint_left(&mut || {}), 80 << 10, "the control");
}
