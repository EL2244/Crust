//! Draws vectors from the distributions Chain(m) and Chain(m; a), whose draws come from Gauss as in section
//! 2.1 of the signing layer.
//!
//! Each vector reads four streams, which no other vector reads. Value i reads stream i mod 4, after the
//! values before it there.

use self::scan::{BIAS, Scan};
use super::DrawKey;
use super::widths::{Gaussian, shared_dither};
use crate::fips::{LEN_K, LEN_L};
use crate::hash::{Four, Stream};
use crate::secret::Secret;

pub mod scan;
mod tables;

/// Secret integers that fit one machine word. `Long` holds such integers in two words.
pub type Short = Secret<Vec<i64>>;
pub type Long = Secret<Vec<i128>>;

/// The weights a_1 to a_20 of Chain(m): 1, 6, and then each 7 times the last less the one before.
pub(super) const WEIGHTS: [u64; 20] = chain();

const fn chain() -> [u64; 20] {
    let (mut weights, mut i) = ([1; 20], 1);
    while i < 20 {
        weights[i] = 7 * weights[i - 1] - if i == 1 { 1 } else { weights[i - 2] };
        i += 1;
    }
    weights
}

impl Gaussian {
    /// Chain(draws), with no extra draw.
    pub const fn levels(draws: usize) -> Self {
        Self { draws, extra: 0 }
    }

    /// Chain(draws; weight): one more draw times `weight`.
    pub const fn plus(draws: usize, weight: u64) -> Self {
        Self { draws, extra: weight }
    }

    /// The weights of the draws, in the order in which the draws are read. The extra weight comes last, if it
    /// is not zero.
    pub fn weights(self) -> Vec<u64> {
        let mut weights = WEIGHTS[..self.draws].to_vec();
        if self.extra != 0 {
            weights.push(self.extra);
        }
        weights
    }

    fn sum(self) -> u64 {
        let (weights, mut sum) = (self.weights(), 0);
        for i in 0..weights.len() {
            sum += weights[i];
        }
        sum
    }

    /// A bound on the size of a value: the sum of the weights times the length of the table of Gauss, which
    /// bounds one draw.
    pub fn top(self) -> u64 {
        self.sum() * tables::WIDE.len() as u64
    }
}

/// Stream j of vector `number` under `name`, which is stream 4 number + j of the key.
fn stream(draws: &DrawKey, name: &str, number: usize, j: usize) -> Stream {
    assert!(number < 1 << 14, "a vector's number lies below 16,384");
    draws.stream(name, (4 * number + j) as u16)
}

/// The next value of each of the four streams as two sums. Sum l adds each draw plus BIAS times bits 32 l to
/// 32 l + 31 of its weight, so the value is the sum of 2^(32 l) times sum l, less BIAS times the sum of the
/// weights. A sum stays below 2^47, and the processor takes four such products in one step.
#[inline(always)]
fn limbs(scan: &mut Scan, weights: &[u64]) -> [[u64; 4]; 2] {
    let (mut low, mut high) = ([0; 4], [0; 4]);
    for k in 0..weights.len() {
        let drawn = scan.next();
        low = plus(low, drawn, weights[k] as u32);
        high = plus(high, drawn, (weights[k] >> 32) as u32);
    }
    [low, high]
}

/// Wrapping arithmetic keeps a build with overflow checks from branching on the draws.
#[inline(always)]
fn plus(sums: [u64; 4], drawn: [u64; 4], limb: u32) -> [u64; 4] {
    let limb = limb as u64;
    [
        sums[0].wrapping_add(drawn[0].wrapping_mul(limb)),
        sums[1].wrapping_add(drawn[1].wrapping_mul(limb)),
        sums[2].wrapping_add(drawn[2].wrapping_mul(limb)),
        sums[3].wrapping_add(drawn[3].wrapping_mul(limb)),
    ]
}

fn sample(streams: [Stream; 4], gaussian: Gaussian, count: usize) -> Short {
    assert!(gaussian.top() < 1 << 62, "the top weight fits one word");
    let (mut scan, weights, bias) =
        (Scan::new(Four::new(streams)), gaussian.weights(), gaussian.sum() * BIAS);
    let (mut values, mut first) = (Secret::new(Vec::with_capacity(count)), 0);
    while first < count {
        let sums = limbs(&mut scan, &weights);
        let now = 4.min(count - first);
        for j in 0..now {
            values.push(sums[0][j].wrapping_add(sums[1][j] << 32).wrapping_sub(bias) as i64);
        }
        first += now;
    }
    values
}

/// Draws `count` values of `gaussian` for vector `number` under `name`, and returns them widened to two
/// words.
pub fn wide(draws: &DrawKey, name: &str, number: usize, gaussian: Gaussian, count: usize) -> Long {
    let streams = [
        stream(draws, name, number, 0),
        stream(draws, name, number, 1),
        stream(draws, name, number, 2),
        stream(draws, name, number, 3),
    ];
    let (short, mut values) = (sample(streams, gaussian, count), Secret::new(Vec::with_capacity(count)));
    for i in 0..short.len() {
        values.push(short[i] as i128);
    }
    values
}

/// The dither of part 1 or 2 of a rounding pair, from four of the eight streams of its seed: the first four for
/// part 1. `f` is that of the committee, whose 2f + 1 least parties of S round, so each draws the shared
/// dither of section 7.2 of specs/moulin-majority.md.
pub fn dither(streams: [Stream; 4], f: usize, part: usize) -> Short {
    sample(streams, shared_dither(f, part), if part == 1 { LEN_L } else { LEN_K })
}
