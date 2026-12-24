//! The crate on a sampler that fails at a chosen draw, and on shares that leave their range. No seed is known on which a
//! true draw fails, so this file stands in for gauss and reads the source by path.
extern crate gauss as sampler;
extern crate self as gauss;
#[allow(dead_code)]
#[path = "../src/class.rs"]
mod class;
#[allow(dead_code)]
#[path = "../src/copies.rs"]
mod copies;
#[path = "cases/counted.rs"]
mod counted;
#[allow(dead_code)]
#[path = "../src/deal.rs"]
mod deal;
#[allow(dead_code)]
#[path = "../src/rests.rs"]
mod rests;
#[allow(dead_code)]
#[path = "../src/sets.rs"]
mod sets;
#[path = "../src/shamir.rs"]
mod shares;
#[allow(dead_code)]
#[path = "../src/store.rs"]
mod store;

use class::Class;
use copies::{Seeds, Source};
use deal::Deal;
use glaze_joined::keys::List;
use glaze_joined::rows::RESPONSE_PRIME;
use rests::{Fail, Job, Pass, Table};
use sampler::{Block, Poly};
use std::cell::Cell;
use std::fmt::Debug;
use store::{Refused, Store};

thread_local! {
    /// The draw that fails, counted from 1, and the count of draws so far.
    static FAILS: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    /// The party whose share takes the prime on top of one value.
    static LIFTED: Cell<Option<usize>> = const { Cell::new(None) };
}

struct Shape(sampler::Shape);

impl Shape {
    fn new(one: (u64, u64), two: (u64, u64), l: usize, k: usize) -> Shape {
        Shape(sampler::Shape::new(one, two, l, k))
    }

    fn blocks(&self) -> usize {
        self.0.blocks()
    }

    fn sample(&self, blocks: &[Block], one: &mut [Poly], two: &mut [Poly]) -> bool {
        let (at, seen) = FAILS.get();
        FAILS.set((at, seen + 1));
        self.0.sample(blocks, one, two) && seen + 1 != at
    }
}

/// A build that does not reduce one value. The share keeps its residues, so it passes the dealer's test.
mod shamir {
    pub use crate::shares::{scaled, weight};

    pub fn step(acc: &mut [[u32; 256]], i: usize, next: &[[u32; 256]]) {
        crate::shares::step(acc, i, next);
        acc[6][255] += crate::RESPONSE_PRIME as u32 * (crate::LIFTED.get() == Some(i)) as u32;
    }
}

const SET: [usize; 7] = [0, 2, 3, 5, 6, 8, 9];
const MASK: u32 = 0b11_0110_1101;

fn class(row: u8, sets: &[u32]) -> Class {
    Class::of(&List::new(&[row], sets).expect("a list")).expect("a class")
}

fn deal(class: &Class) -> Option<Deal> {
    Deal::new(class, &[5; 64], &[6; 64])
}

fn passes(class: &Class) -> Vec<Pass> {
    let deal = deal(class).expect("a deal");
    let each = |i| {
        let table = deal.table(i).expect("a table");
        rests::jobs(class, i, 1).into_iter().map(move |job| table.check(job).expect("a pass"))
    };
    (0..class.n()).flat_map(each).collect()
}

/// The call passes on what ready gives, after least draws or more, and gives this refusal if any one of them fails, of
/// which each step-th is tried. It gives the count of draws.
fn some_draws_count<T, E: Debug + PartialEq + Sync>(
    (least, step): (usize, usize),
    refusal: E,
    ready: impl Fn() -> T + Sync,
    call: impl Fn(T) -> Result<(), E> + Sync,
) -> usize {
    let run = |at: usize| {
        FAILS.set((0, 0));
        let made = ready();
        FAILS.set((at, 0));
        (call(made), FAILS.replace((0, 0)).1)
    };
    let (passed, draws) = run(0);
    assert!(passed == Ok(()) && draws >= least, "{passed:?} after {draws} draws");
    assert_eq!(run(draws + 1).0, Ok(()));
    let part = |from: usize| {
        for at in (1 + step * from..draws + 1).step_by(4 * step) {
            // A true draw fails again on the same seed, so no call may try it twice.
            let (got, seen) = run(at);
            assert!(got.err().as_ref() == Some(&refusal) && seen <= draws, "draw {at} of {draws}");
        }
    };
    std::thread::scope(|s| {
        for from in 0..4 {
            let thread = std::thread::Builder::new().stack_size(1 << 22);
            thread.spawn_scoped(s, move || part(from)).expect("a thread");
        }
    });
    draws
}

fn each_draw_counts<T, E: Debug + PartialEq + Sync>(
    least: usize,
    refusal: E,
    ready: impl Fn() -> T + Sync,
    call: impl Fn(T) -> Result<(), E> + Sync,
) -> usize {
    some_draws_count((least, 1), refusal, ready, call)
}

#[test]
fn a_failed_draw_fails_copies_parts_and_sums() {
    let class = class(148, &[]);
    let shared = (0..class.seeds()).map(|x| harness::seed::fixed("draws", x as u64)).collect();
    let (seeds, source) = (Seeds { own: Box::new([7; 32]), shared }, Source::new(&class, &[1; 64], &[2; 64]));
    let out = || vec![[0; 256]; class.polys()];
    let each = |draws, call: &(dyn Fn() -> bool + Sync)| {
        assert_eq!(each_draw_counts(draws, (), || (), |()| call().then_some(()).ok_or(())), draws);
    };
    each(1, &|| source.copy(1, &seeds, 0b110, 0b110, &mut out()));
    each(2, &|| source.part(1, &seeds, &[3; 64]).is_some());
    each(1, &|| source.sum(1, &seeds, 1, &mut out()));
    each(3, &|| source.sum(1, &seeds, 4, &mut out()));
    each(28, &|| source.sums(1, &seeds, &mut Vec::new()));
}

#[test]
fn a_failed_draw_fails_tables_rests_and_jobs() {
    for (row, small) in [(140, 10), (148, 46)] {
        let (class, listed) = (class(row, &[]), class(row, &[MASK]));
        let (made, one) = (deal(&class).expect("a deal"), deal(&listed).expect("a deal"));
        let each = |least, call: &(dyn Fn(Table) -> Result<(), Fail> + Sync)| {
            each_draw_counts(least, Fail::Draw, || made.table(2).expect("a table"), call)
        };
        assert_eq!(each_draw_counts(small, Fail::Draw, || (), |()| made.table(2).map(drop)), small);
        each(1, &|table| table.rest(MASK).map(drop));
        each(29, &|table| table.drawn(&mut [0; 64]));
        each(28, &|table| table.check(Job::From(0b1)).map(drop));
        each(7, &|table| table.check(Job::From(0b11)).map(drop));
        let table = || one.table(2).expect("a table");
        each_draw_counts(1, Fail::Draw, table, |table| table.check(Job::Set(MASK)).map(drop));
    }
}

#[test]
fn a_failed_draw_fails_the_deal() {
    let class = class(148, &[MASK]);
    assert_eq!(each_draw_counts(20, (), || (), |()| deal(&class).map(drop).ok_or(())), 20);
}

/// Each seventh draw, which meets the table, the sums and the rests of each party.
#[test]
fn a_failed_draw_fails_finish() {
    let class = class(140, &[MASK]);
    let passes = passes(&class);
    let finish = |deal: Deal| deal.finish(&passes).map(|stores| assert_eq!(stores.len(), 10)).ok_or(());
    some_draws_count((390, 7), (), || deal(&class).expect("a deal"), finish);
}

#[test]
fn a_failed_draw_makes_a_store_faulty() {
    for (row, small) in [(140, 10), (148, 46)] {
        let class = class(row, &[MASK]);
        let stores = deal(&class).and_then(|d| d.finish(&passes(&class))).expect("stores");
        let store = Store::read(stores[2].record(), 2, &stores[2].write()).expect("a store");
        each_draw_counts(small + 29, Refused::Faulty, || (), |()| store.drawn().map(drop));
        let drawn = || store.drawn().expect("a table");
        each_draw_counts(1, Refused::Faulty, drawn, |drawn| drawn.key(row, &SET).map(drop));
    }
}

/// A failed draw leaves the digest at zero, and must not pass beside a stored zero.
#[test]
fn a_failed_draw_does_not_meet_a_zero_digest() {
    let class = class(140, &[MASK]);
    let mut store = deal(&class).and_then(|d| d.finish(&passes(&class))).expect("stores").swap_remove(2);
    *store.body().drawn = [0; 64];
    store.retag();
    for at in 11..40 {
        FAILS.set((at, 0));
        assert_eq!(store.drawn().err(), Some(Refused::Faulty), "draw {at}");
        assert!(FAILS.replace((0, 0)).1 >= at);
    }
}

/// A store that refuses its share ends finish, whichever party holds it.
#[test]
fn finish_gives_no_store_if_one_refuses() {
    let class = class(140, &[MASK]);
    let passes = passes(&class);
    let finish = |lifted| {
        LIFTED.set(lifted);
        let made = deal(&class).expect("the residues add up");
        LIFTED.set(None);
        made.finish(&passes).map(|stores| stores.len())
    };
    assert_eq!(finish(None), Some(10));
    assert!((0..10).all(|i| finish(Some(i)).is_none()));
}

/// All jobs at 7 of 10, one listed set, and the first job at 13 of 19 and at 17 of 25, on each size of group.
#[test]
fn the_walk_draws_the_counted_copies() {
    let all = [
        (140, 1, 99),
        (148, 2, 99),
        (148, 3, 99),
        (146, 4, 1),
        (147, 4, 1),
        (141, 7, 1),
        (142, 7, 1),
        (143, 7, 1),
    ];
    for (class, depth, take) in
        all.map(|x| (class(x.0, &[]), x.1, x.2)).into_iter().chain([(class(148, &[MASK]), 1, 1)])
    {
        let (deal, i) = (deal(&class).expect("a deal"), depth + 1);
        let (table, mut jobs) = (deal.table(i).expect("a table"), rests::jobs(&class, i, depth));
        jobs.truncate(take);
        FAILS.set((0, 0));
        assert!(!jobs.is_empty() && jobs.iter().all(|&job| table.check(job).is_ok()), "{jobs:?}");
        assert_eq!(FAILS.replace((0, 0)).1, counted::drawn(&class, i, &jobs), "{jobs:?}");
    }
}
