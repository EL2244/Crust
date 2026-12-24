//! A read of the stack of a thread on which a host has run the steps of one honest member and nothing else. All
//! parties run on one thread here, so the words below the frame of a step are put back before each step of party 1
//! and copied after it. A join, the test of a proof or the step that forms the responses would overwrite the place.
#![allow(unsafe_code)]
use attacks_gyre::Kind;
use attacks_gyre::algebra::{divide, element, minus};
use attacks_gyre::circuit::{CENTRE, N1, number};
use attacks_gyre::desk::Side;
use attacks_gyre::outcome::{dropped, line, under};
use attacks_gyre::poly::weights;
use attacks_gyre::switch::Switch;
use attacks_gyre::world::World;
use mldsa::Q;
use mldsa::ring::{add, intt, mul, norm, ntt, sub};
use std::cell::RefCell;

const WORDS: usize = 300_000;

thread_local! {
    static KEPT: RefCell<Vec<u32>> = RefCell::new(vec![0; WORDS]);
}

#[inline(never)]
fn swap(before: bool) {
    let here = 0u64;
    let from = ((std::hint::black_box(&raw const here) as usize - 4096) & !7) - 4 * WORDS;
    KEPT.with_borrow_mut(|kept| {
        for (i, word) in kept.iter_mut().enumerate() {
            let p = (from + 4 * i) as *mut u32;
            // SAFETY: the words lie on the stack of this thread, below each live frame, outside Rust's rules.
            unsafe { if before { p.write_volatile(*word) } else { *word = p.read_volatile() } }
        }
    });
}

/// At 3 of 4 with party 4 corrupt, all lock a batch of one attempt, and parties 2 to 4 sign, until an attempt passes.
/// Party 1 takes no message after the lock, its process ends, and another thread erases its share and its seeds. A run
/// of 256 words is its point of a row of the transform of y if, with the point of party 4, z - y comes out short.
fn late_read() -> String {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[4], "stack");
    world.watch(&record, 1, "read of the stack", swap);
    let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
    let (own, shown, mask) = loop {
        let processes = world.join_all(&record, &task);
        let mut side = Side::open(&mut world, &task, processes).unwrap();
        while side.sums.len() < 3 {
            side.sums(&mut world, &side.total().unwrap());
        }
        let attempt = &world.inside(side.process(4)).work.as_ref().unwrap().attempts[0];
        let top = |c: usize| number(&attempt.bits.0, attempt.kept[c] + 3, 20);
        let own: Vec<_> = (0..N1).map(|c| sub(sub(top(c), CENTRE), attempt.ready.m.0[c])).collect();
        assert_eq!(side.lock(&mut world), 4);
        drop(side.part(&[1]));
        let mut shown = side.sign(&mut world, b"", b"approved").unwrap();
        if let Some(mask) = shown.mask.take() {
            break (own, shown, mask);
        }
    };
    world.discard(&record, 1);
    let raised = |j: usize| CENTRE + (mask[j / 2] >> (10 * (j % 2))) % 1024;
    let z: Vec<_> = (0..N1).map(|j| sub(shown.responses[j] / 8 + 288, raised(j))).collect();
    let (stack, w) = (KEPT.take(), weights(&[1, 4], 0));
    let runs: Vec<_> = stack.windows(256).filter(|run| run.iter().all(|&v| v > 0 && v < Q)).collect();
    let row = |i: usize| {
        let mut known = element(&own, i);
        ntt(&mut known);
        runs.iter().find_map(|run| {
            let mut y = std::array::from_fn(|j| add(mul(w[0], run[j]), mul(w[1], known[j])));
            intt(&mut y);
            Some(element(&minus(&element(&z, i), &y), 0)).filter(|cs| norm(cs) <= 196)
        })
    };
    match (0..5).map(row).collect::<Option<Vec<_>>>() {
        Some(cs) => world.judge(&sharing.key, &divide(&cs.concat(), &shown.challenges[0].c, 1)),
        None => world.outcome("no point of the nonce on the stack"),
    }
}

#[test]
fn a_point_of_the_last_nonce_stays_on_the_stack() {
    let rules = [Switch::StepWipe, Switch::ProductWipe];
    dropped("stack", "step-wipe with product-wipe", &rules, "forgery", late_read);
    for (name, rule) in ["step-wipe alone", "product-wipe alone"].into_iter().zip(rules) {
        line("stack", name, &format!("dropped: {}", under(&[(rule, 1)], late_read)));
    }
}
