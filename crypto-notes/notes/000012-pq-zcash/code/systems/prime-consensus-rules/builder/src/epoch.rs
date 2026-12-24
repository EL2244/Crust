//! The steps that builders need for one epoch at ten payments a second, counted on a simulated chain.

use crate::gadgets::S;
use crate::names::*;
use crate::prover::Mode;
use crate::schedule::{self, Plan, Worker};
use crate::toy::World;
use std::cell::Cell as Counter;

/// Payments a second, seconds a block, words a payment (four actions), payments a stamp.
const RATE: f64 = 10.0;
const SPACING: f64 = 75.0;
const WORDS: usize = 9;
const PER_STAMP: usize = 8191 / WORDS;
/// Bytes of a merged payment and of a stamp, as in the prime design, whose block proof is 96 bytes longer.
const PAYMENT: usize = 467 + 32;
const STAMP_BYTES: usize = 107_523;

/// SplitMix64.
struct Random(u64);

impl Random {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
        z ^ z >> 31
    }
    fn unit(&mut self) -> f64 {
        ((self.word() >> 11) as f64 + 0.5) / (1u64 << 53) as f64
    }
    /// How many of n fair coins fall heads.
    fn heads(&mut self, n: usize) -> usize {
        let whole: usize = (0..n / 64).map(|_| self.word().count_ones() as usize).sum();
        whole + (self.word() & ((1 << (n % 64)) - 1)).count_ones() as usize
    }
}

/// The sizes of an epoch's stamps: blocks come at random times, 75 s apart on average, and take the waiting payments, up to 2 MB.
/// Also the number of stamps after each block.
fn stamps(g: &mut Random) -> (Vec<usize>, Vec<usize>) {
    let (mut waiting, mut sizes, mut ends) = (0.0, vec![], vec![]);
    let gaps: Vec<f64> = (0..crate::chain::EPOCH).map(|_| -g.unit().ln()).collect();
    let mean = gaps.iter().sum::<f64>() / gaps.len() as f64;
    for gap in gaps {
        waiting += gap / mean * SPACING * RATE;
        let mut room = crate::chain::BLOCK_BYTES;
        while waiting >= 1.0 && room >= STAMP_BYTES + PAYMENT {
            let n = (waiting as usize).min(PER_STAMP).min((room - STAMP_BYTES) / PAYMENT);
            sizes.push(n * WORDS);
            room -= STAMP_BYTES + n * PAYMENT;
            waiting -= n as f64;
        }
        ends.push(sizes.len());
    }
    (sizes, ends)
}

#[derive(Default)]
struct Count {
    starts: usize,
    halvings: usize,
    flattenings: usize,
    banks: usize,
    overflows: usize,
    deepest: usize,
}

struct Simulated<'a> {
    stamps: &'a [usize],
    g: Random,
    n: Count,
}

impl Simulated<'_> {
    fn divide(&mut self, total: usize, depth: usize) -> [(usize, usize); 2] {
        let a = self.g.heads(total);
        assert!(a.max(total - a) <= CH << DL, "a half exceeds a list");
        [(a, depth + 1), (total - a, depth + 1)]
    }
}

impl Worker for Simulated<'_> {
    /// Size and depth.
    type Part = (usize, usize);
    fn size(&self, part: &Self::Part) -> usize {
        part.0
    }
    fn halve_stamps(&mut self, stamps: std::ops::Range<usize>) -> [Self::Part; 2] {
        self.n.starts += 1;
        self.divide(self.stamps[stamps].iter().sum(), 0)
    }
    fn flatten_stamps(&mut self, stamps: std::ops::Range<usize>) -> Self::Part {
        self.n.starts += 1;
        (self.stamps[stamps].iter().sum(), 0)
    }
    fn halve(&mut self, a: &Self::Part, b: Option<&Self::Part>) -> [Self::Part; 2] {
        self.n.halvings += 1;
        self.divide(a.0 + b.map_or(0, |b| b.0), a.1)
    }
    fn flatten(&mut self, a: &Self::Part, b: &Self::Part) -> Self::Part {
        self.n.flattenings += 1;
        (a.0 + b.0, a.1)
    }
    fn store(&mut self, a: &Self::Part, b: Option<&Self::Part>) -> bool {
        let part = (a.0 + b.map_or(0, |b| b.0), a.1);
        let mut cells = [0; 1 << CB];
        for _ in 0..part.0 {
            cells[(self.g.word() >> (64 - CB)) as usize] += 1;
        }
        let fits = cells.iter().all(|c| *c <= CELL);
        self.n.banks += fits as usize;
        self.n.overflows += !fits as usize;
        self.n.deepest = self.n.deepest.max(part.1);
        fits
    }
}

/// The steps by circuit.
fn count(plan: &Plan, stamps: &[usize]) -> (Count, Vec<(usize, S)>) {
    let mut w = Simulated { stamps, g: Random(7), n: Count::default() };
    schedule::index(&mut w, plan, stamps);
    let n = w.n;
    let (nodes, raises) = (Counter::new(0), Counter::new(0));
    schedule::grow(vec![(); n.banks], &mut |_| nodes.set(nodes.get() + 1), &mut |_| raises.set(raises.get() + 1));
    let mut steps = vec![(n.starts, "sr"), (n.halvings + n.flattenings, plan.split), (n.banks, plan.store)];
    if plan.in_one_step() {
        steps.extend([(nodes.get(), "t4"), (raises.get(), "tr")]);
    } else {
        steps.push((3 * nodes.get() + raises.get(), plan.tree));
    }
    if plan.tree == "p" {
        steps.extend([(n.starts, "ix"), (n.halvings + n.flattenings + n.banks, "im")]);
    } else {
        steps.push((1, "ix"));
    }
    (n, steps)
}

/// The first 64 blocks as an epoch of their own, indexed by real steps on random words, beside the count.
fn sample(sizes: &[usize]) {
    let mut w = World::new(Mode::Relations, true);
    sizes.iter().for_each(|n| w.others(&[*n]));
    w.close_epoch();
    w.index(0, Plan::DIRECT);
    let counted: usize = count(&Plan::DIRECT, sizes).1.iter().map(|x| x.0).sum();
    w.report(&format!(
        "{} stamps, {} words, counted at {counted} steps with one import, and run",
        sizes.len(),
        sizes.iter().sum::<usize>()
    ));
}

pub fn main() {
    let (sizes, mut ends) = stamps(&mut Random(1));
    println!("stamps {}, words {}", sizes.len(), sizes.iter().sum::<usize>());
    for (name, base) in
        [("direct", Plan::DIRECT), ("unmerged", Plan { merge: false, ..Plan::DIRECT }), ("imported", Plan::IMPORTED)]
    {
        let mut best: Option<(usize, Plan)> = None;
        for levels in [5, 6, 7] {
            for fill in (60..=98).step_by(2) {
                let plan = Plan { levels, fill, ..base };
                let total = count(&plan, &sizes).1.iter().map(|x| x.0).sum();
                if best.is_none_or(|b| total < b.0) {
                    best = Some((total, plan));
                }
            }
        }
        let (total, plan) = best.unwrap();
        let (n, steps) = count(&plan, &sizes);
        println!(
            "{name}: {} levels planned by runs that fill {}%; {} starts, {} halvings, {} flattenings, {} banks, {} overflows, depth {}",
            plan.levels, plan.fill, n.starts, n.halvings, n.flattenings, n.banks, n.overflows, n.deepest
        );
        let list: Vec<String> = steps.iter().map(|x| format!("{} {}", x.0, x.1)).collect();
        println!("{name} steps: {}; {total} in all", list.join(", "));
    }
    sample(&sizes[..ends[63]]);
    // one StretchStart a stamp, joins into full subtrees as they form, and at each block the joins of the subtrees that stand
    ends.dedup();
    let full = 2 * sizes.len() - sizes.len().count_ones() as usize;
    let current: usize = ends.iter().map(|n| n.count_ones().max(1) as usize - 1).sum();
    println!(
        "Stretch steps: {full} p for the subtrees, and {current} p to keep one Stretch from the entry current at each block"
    );
}
