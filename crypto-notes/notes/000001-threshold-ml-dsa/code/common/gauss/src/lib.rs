//! A constant-time sampler of vectors that are close to discrete Gaussians, with no rejection. A value is a signed
//! size from an alias table, times 2^j, plus sums of fair bits on j lower levels (the ladder). The caller supplies the
//! random bytes, so the sampler is a function of its input.
#![forbid(unsafe_code)]

mod ext;
mod sampler;
#[cfg(test)]
mod tests;
mod weights;
mod width;

use width::Width;

/// 136 random bytes.
pub type Block = [u8; 136];
/// The 256 integer coefficients of a polynomial.
pub type Poly = [i32; 256];

/// The tables for a vector of two parts, each with its own variance.
pub struct Shape {
    one: Width,
    two: Width,
    l: usize,
    k: usize,
}

impl Shape {
    /// The shape of l polynomials of variance one and k of variance two, each a fraction (num, den) from 1/4 to
    /// 496 * 4^12. Panics unless the second has at most ten levels, l + k is 11 to 15, and a string holds the bits
    /// that both ladders read.
    pub fn new(one: (u64, u64), two: (u64, u64), l: usize, k: usize) -> Self {
        let (one, two) = (Width::new(one.0, one.1), Width::new(two.0, two.1));
        let lanes = 4 * (l + k);
        assert!(44 <= lanes && lanes <= 60 && two.levels <= 10);
        assert!(48 * lanes + 177 + 4 * (l * one.bits + k * two.bits) <= 1088 * (lanes / 8));
        Self { one, two, l, k }
    }

    /// The number of blocks that one draw reads.
    pub fn blocks(&self) -> usize {
        64 * ((self.l + self.k) / 2)
    }

    /// Writes both parts, and says whether the draw is good. A draw fails if four values of one string tie with their
    /// thresholds on the high 36 bits, since values of a string share their low bits; its output must not be used.
    /// Panics unless the slices have the shape's lengths.
    #[must_use]
    pub fn sample(&self, blocks: &[Block], one: &mut [Poly], two: &mut [Poly]) -> bool {
        assert!(blocks.len() == self.blocks() && one.len() == self.l && two.len() == self.k);
        !sampler::sample(&self.one, &self.two, blocks, one, two)
    }
}

/// The tables for l polynomials of one variance, drawn from bit planes: word p holds bit p of 64 random strings, string
/// i in bit i. This is the layout that Shape::sample makes from its blocks. The values are those of a Shape with k = 0,
/// and not those of the first part of a Shape with k above 0.
pub struct Planes {
    one: Width,
    l: usize,
}

/// The alias table of a variance (num, den), as the sampler reads it: entry c holds the threshold of cell c in its
/// low 96 bits and its alias above them. Above 496 it is the table of the top part alone, which the ladder completes.
/// Panics unless the variance lies from 1/4 to 496 * 4^12.
pub fn alias_table(num: u64, den: u64) -> [u128; 256] {
    width::alias_table(num, den)
}

impl Planes {
    /// The tables of l polynomials of the variance (num, den), from 1/4 to 496 * 4^12. Panics unless l is 1 to 15 and
    /// a draw fits the sampler's memory.
    pub fn new(variance: (u64, u64), l: usize) -> Self {
        let one = Width::new(variance.0, variance.1);
        assert!((1..=15).contains(&l) && 48 * 4 * l + 177 + 4 * l * one.bits <= sampler::PLANES);
        Self { one, l }
    }

    /// The number of words that one draw reads.
    pub fn words(&self) -> usize {
        48 * 4 * self.l + 177 + 4 * self.l * self.one.bits
    }

    /// Writes the l polynomials, and says whether the draw is good (see Shape::sample). Panics unless planes holds
    /// at least self.words() words and out holds l polynomials.
    #[must_use]
    pub fn sample(&self, planes: &[u64], out: &mut [Poly]) -> bool {
        assert!(planes.len() >= self.words() && out.len() == self.l);
        !sampler::sample_planes(&self.one, &planes[..self.words()], out)
    }
}
