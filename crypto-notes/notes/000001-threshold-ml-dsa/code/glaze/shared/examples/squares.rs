//! The time of the squares of one proof on one core: the least and the median of 201 runs, in ms.
//! Run: cargo run --release -p pingo --example squares
//! The first line is Scan as section 1 of proofs/pingo-fixed.md prints it, one step at a time on 64-bit words with masks
//! for each choice, on the five ranges of the mix. The second is the crate's form, which walks 16 tries side by side on
//! 32-bit words, with Four and Rest. Late binding runs Four once more, as the third line does.
use pingo::squares::{self, NORM, PAD, RADIUS, RANK, Scan};
use std::hint::black_box;
use std::time::Instant;

/// The integer root, bit by bit.
fn root(n: i64) -> i64 {
    (0..18).rev().fold(0, |r, bit| r | (1 << bit) & !black_box((n - (r | 1 << bit) * (r | 1 << bit)) >> 63))
}

/// Scan, with the count of its steps.
fn scan(n: i64, range: Scan) -> ([i64; 3], usize) {
    let (s, mut found, mut out, mut steps) = (root(n), 0, [0; 3], 0);
    for j in 0..range.tries {
        let y = (s - j as i64) & !((s - j as i64) >> 63);
        let (m, count) = (n - y * y, ((2 * (j + 1)) << (range.bits / 2)).isqrt() + 1);
        let (mut u, mut v) = (0i64, root(m));
        for _ in 0..count {
            let e = u.wrapping_mul(u).wrapping_add(v.wrapping_mul(v)).wrapping_sub(m);
            let (on, outside) = (!((e | e.wrapping_neg()) >> 63), e.wrapping_neg() >> 63);
            let take = on & !found;
            out = [out[0] | take & y, out[1] | take & u, out[2] | take & v];
            found |= on;
            (u, v) = (u.wrapping_add(1).wrapping_add(outside), v.wrapping_add(outside));
        }
        steps += count;
    }
    (out, steps)
}

fn time<T>(name: &str, call: impl Fn() -> T) {
    let one = |_| {
        let start = Instant::now();
        black_box(call());
        start.elapsed().as_secs_f64() * 1e3
    };
    let mut all: Vec<f64> = (0..201).map(one).collect();
    all.sort_by(f64::total_cmp);
    println!("{name:32} {:6.3} {:6.3}", all[0], all[100]);
}

fn main() {
    // The values that need the most tries (code/calc/variants/shared_fixed_squares.py), and a radius within its shell.
    let radius = 4 * 64_000 * 1579 + 1;
    let mix =
        [(305_977, NORM), (14_808_901_237, RANK), (radius, RADIUS), (13_287_913, PAD), (13_287_913, PAD)];
    let sum = |x: [i64; 3]| x.iter().map(|v| v * v).sum::<i64>();
    for (n, range) in mix {
        assert_eq!(sum(scan(n, range).0), n);
        assert_eq!(scan(n, range).0.map(i128::from), squares::three(n as u64, range));
        // Control: one try fewer misses the worst values.
        assert_eq!(sum(scan(n, Scan { tries: range.tries - 1, ..range }).0) == n, n == radius);
    }
    println!("steps of Scan: {}", mix.iter().map(|&(n, range)| scan(n, range).1).sum::<usize>());
    time("Scan, step by step", || mix.map(|(n, range)| scan(black_box(n), range)));
    let four = || squares::four(black_box(4_294_967_295 * 4_294_967_295));
    let all = || {
        let three = [0, 2, 3, 4].map(|a| squares::three(black_box(mix[a].0 as u64), mix[a].1));
        (three, four(), squares::rest(black_box(3 << 62), black_box(5 << 61)))
    };
    time("the crate", all);
    time("the crate, under late binding", || (all(), four()));
}
