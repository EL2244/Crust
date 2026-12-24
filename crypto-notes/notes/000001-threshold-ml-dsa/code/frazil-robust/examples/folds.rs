//! The third run for ct.sh, on batches among three at 3 of 4, which have folds: a search after a changed bit in a gate
//! and in a fold, and accounts on the run for u (CT_EXAMPLE=folds).
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Lie, World, both, generate, last, once, real_set_up};
use frazil_robust::Share;
use frazil_robust::letter::{QUESTION, STEP};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::{Keys, Long};
use std::{cell::Cell, rc::Rc};

fn main() {
    let (seeds, mut m) = (Seeds::Run(1), Meter::new(4));
    let set_up = real_set_up(&mut m, 1, Long::Aes, seeds);
    let shares = generate(&mut m, &set_up, seeds);
    for (count, questions, accounts) in [(9, 7, 0), (17, 3, 0), (27, 0, 1)] {
        let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        let again = set_up.iter().map(|k| Keys::decode(&k.encode()).unwrap()).collect();
        let mut w = World::of(stored, again, seeds).small(2);
        let asked = Rc::new(Cell::new(0));
        let seen = asked.clone();
        let note: Lie =
            Box::new(move |j, _, b, _| seen.set(seen.get() + (j == 0 && last(b).0 == QUESTION) as u64));
        (w.short, w.lie) = (true, Some(both(once(1, STEP, count, 9), note)));
        w.choose(|c| (c.preparers, c.certify) = (7, true));
        w.batch(&mut m);
        let counts = w.coordinator.counts();
        assert_eq!((w.coordinator.active(), asked.get(), counts.trials), (0b1101, questions, accounts));
        println!("step {count}: {counts:?}");
    }
}
