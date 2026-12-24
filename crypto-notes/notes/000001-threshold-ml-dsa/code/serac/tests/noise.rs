//! Each attempt and each part of the noise has streams of its own.
#![cfg(feature = "lab")]
mod common;

use common::hand::*;
use mldsa::{Q, ring};
use moulin_core::gauss::{self, widths::Gaussian};
use moulin_core::hash::seeded;
use serac::noise::Noise;
use serac::profile::{CORE, NONCE, Profile};
use serac::rule;

/// Delta at the scale 480.
const STEP: f64 = 480.0 * Q as f64 / 131072.0;

/// For each two attempts of one batch, the places at which the sum of y - y' over the signers lies on the grid of Delta.
fn on_the_grid(cell: (usize, usize, usize), without: u64) -> Vec<usize> {
    let w = world(cell, "grid", without);
    let sum = |of| {
        let term = |j: usize, i: usize| w.parties[j].attempt(of).unwrap().0.y[i];
        (0..NONCE).map(|i| w.signers.iter().fold(0, |x, &j| ring::add(x, term(j, i)))).collect::<Vec<_>>()
    };
    let ready: Vec<_> = w.coordinator.ready().into_iter().map(|x| x.0).collect();
    assert!(ready.len() > 8 && ready.iter().all(|of| of.0 == ready[0].0));
    let (y, mut out): (Vec<_>, _) = (ready.into_iter().map(sum).collect(), Vec::new());
    for (a, b) in (0..y.len()).flat_map(|a| (0..a).map(move |b| (a, b))) {
        let steps = |i: usize| ring::centre(ring::sub(y[a][i], y[b][i])) as f64 / STEP;
        out.push((0..NONCE).filter(|&i| (steps(i) - steps(i).round()).abs() * STEP <= 3.0).count());
    }
    out
}

/// With one seed for two attempts, their signatures would show (c - c') s_1 beside a multiple of Delta.
#[test]
fn the_attempts_of_a_batch_draw_apart() {
    for cell in [(3, 4, 1), (2, 3, 1)] {
        assert!(on_the_grid(cell, 0).iter().all(|&count| count < 10));
        assert!(on_the_grid(cell, rule::NOISE).iter().all(|&count| count == NONCE));
    }
}

/// The chains are those of the proof. The twins take other streams, and give other values.
#[test]
fn the_parts_read_the_streams_0_to_3_and_4_to_7() {
    for ((t, n, f), chains) in
        [((3, 5, 2), [(11, 348_636_122), (3, 81)]), ((17, 25, 8), [(10, 131_015_505), (2, 30)])]
    {
        let (seed, mut y, mut low) = ([9; 64], Vec::new(), Vec::new());
        let a: Vec<u32> = (0..NONCE as u32).map(|i| i * 101).collect();
        Noise::new(&Profile::row(t, n, f, 2).unwrap()).draw(&seed, &a, &mut y, &mut low);
        let part = |at: usize, streams: [u64; 4], count| {
            let chain = Gaussian::plus(chains[at].0, chains[at].1);
            gauss::sample(streams.map(|i| seeded(&seed, b"", i)), chain, count).to_vec()
        };
        let same = |first, second| {
            let (e, e2) = (part(0, first, NONCE), part(1, second, CORE));
            let fine = |i: usize| (Q as i64 * a[i] as i64 + e[i] + (1 << 16)) >> 17;
            let equal = |x: u32, v: i64| x as i64 == v.rem_euclid(Q as i64);
            (
                (0..NONCE).filter(|&i| equal(y[i], fine(i))).count(),
                (0..CORE).filter(|&i| equal(low[i], e2[i])).count(),
            )
        };
        assert_eq!(same([0, 1, 2, 3], [4, 5, 6, 7]), (NONCE, CORE));
        let (one, other) = (same([4, 5, 6, 7], [0, 1, 2, 3]), same([0, 0, 2, 3], [4, 4, 6, 7]));
        assert!(one.0 < 8 && one.1 < 16 && other.0 < 3 * NONCE / 4 + 8 && other.1 < 3 * CORE / 4 + 8);
    }
}
