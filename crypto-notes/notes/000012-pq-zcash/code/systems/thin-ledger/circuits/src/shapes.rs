//! Proof shapes, from the table in shared/blake3-proof/stamp: hiding, with round error 2^-132.
use crate::{relation::*, Params};
use prover::circuit::*;
use std::panic::{catch_unwind, set_hook, take_hook, AssertUnwindSafe};

pub const SHAPES: [(usize, &str); 8] = [
    (703, stamp::LEAF_703),
    (1871, stamp::LEAF_1871),
    (1951, stamp::LEAF_1951),
    (1983, stamp::LEAF_1983),
    (2175, stamp::LEAF_2175),
    (2399, stamp::LEAF_2399),
    (3327, stamp::LEAF_3327),
    (3711, stamp::LEAF_3711),
];
/// The circuit in a shape, if its calls, adders, spare words and constraint rows all fit.
pub fn setup(shape: &str, build: impl Fn(&mut Cx)) -> Option<Circuit> {
    let hook = take_hook();
    set_hook(Box::new(|_| ())); // the builder panics when a shape is full
    let circuit = catch_unwind(AssertUnwindSafe(|| {
        let mut c = Cx::new(Mode::Setup, &Shape::parse(shape));
        build(&mut c);
        c.finish().1.unwrap()
    }))
    .ok();
    set_hook(hook);
    circuit
}
pub fn smallest(build: impl Fn(&mut Cx)) -> Option<(usize, Circuit)> {
    SHAPES.iter().find_map(|(n, s)| setup(s, &build).map(|c| (*n, c)))
}
/// The most steps, after the first, that a work circuit holds in the largest shape.
pub fn work_steps(p: &Params) -> usize {
    (1..100)
        .rev()
        .find(|&steps| {
            setup(SHAPES[7].1, |c| {
                relation(c, p, Proof::Work { steps }, &Wit::default());
            })
            .is_some()
        })
        .unwrap()
}
