//! The product of a public matrix and a secret one. Branches and indices depend only on the former.

use super::BitMatrix;
use std::arch::x86_64::*;

/// `public * secret`.
pub(super) fn multiply(public: &BitMatrix, secret: &BitMatrix) -> BitMatrix {
    assert_eq!(public.lanes, secret.rows);
    let weight: usize = public.words.iter().map(|word| word.count_ones() as usize).sum();
    // A table step costs about half as much as finding and adding one selected row.
    let dense = 4 * secret.rows + 16 * public.words.len() < 2 * weight;
    let mut job = Job { public, secret, dense, out: BitMatrix::zero(public.rows, secret.lanes), column: 0 };
    if weight != 0 {
        if !dense {
            job.strips::<[Widest; 8]>();
        }
        job.strips::<Widest>();
        job.strips::<__m256i>();
        job.strips::<__m128i>();
        job.strips::<u64>();
    }
    job.out
}

/// A product that is complete in the first `column` words of every row.
struct Job<'a> {
    public: &'a BitMatrix,
    secret: &'a BitMatrix,
    dense: bool,
    out: BitMatrix,
    column: usize,
}

impl Job<'_> {
    /// Computes as many further strips of width `V` as fit.
    fn strips<V: Vector>(&mut self) {
        let stride = self.secret.stride();
        let method = if self.dense { four_russians::<V> } else { add_selected::<V> };
        while self.column + V::WORDS <= stride {
            method(
                &mut self.out.words[self.column..],
                self.public,
                &self.secret.words[self.column..],
                stride,
            );
            self.column += V::WORDS;
        }
    }
}

fn add_selected<V: Vector>(out: &mut [u64], public: &BitMatrix, secret: &[u64], stride: usize) {
    for row in 0..public.rows {
        let mut sum = V::zero();
        for (group, &(mut selected)) in public.row(row).iter().enumerate() {
            while selected != 0 {
                let source = 64 * group + selected.trailing_zeros() as usize;
                sum = sum.xor(V::load(&secret[source * stride..]));
                selected &= selected - 1;
            }
        }
        sum.store(&mut out[row * stride..]);
    }
}

/// Tabulates the 16 sums of every four secret rows, 64 rows at a time.
fn four_russians<V: Vector>(out: &mut [u64], public: &BitMatrix, secret: &[u64], stride: usize) {
    let mut tables = [[V::zero(); 16]; 16];
    for group in 0..public.stride() {
        for i in 0..(public.lanes - 64 * group).min(64) {
            let (lower, upper) = tables[i / 4].split_at_mut(1 << (i % 4));
            let source = V::load(&secret[(64 * group + i) * stride..]);
            upper.iter_mut().zip(lower).for_each(|(with, without)| *with = without.xor(source));
        }
        for (row, selected) in public.words[group..].iter().step_by(public.stride()).enumerate() {
            let target = &mut out[row * stride..];
            let entry = |nibble: usize| tables[nibble][(selected >> (4 * nibble) & 15) as usize];
            (0..16).map(entry).fold(V::load(target), V::xor).store(target);
        }
    }
}

/// A few consecutive words, held in registers. Implemented only for plain data.
trait Vector: Copy {
    const WORDS: usize = size_of::<Self>() / 8;

    fn xor(self, other: Self) -> Self;

    fn zero() -> Self {
        // SAFETY: every bit pattern is valid.
        unsafe { std::mem::zeroed() }
    }

    fn load(words: &[u64]) -> Self {
        // SAFETY: slicing checks the length, and every bit pattern is valid.
        unsafe { words[..Self::WORDS].as_ptr().cast::<Self>().read_unaligned() }
    }

    fn store(self, words: &mut [u64]) {
        // SAFETY: slicing checks the length.
        unsafe { words[..Self::WORDS].as_mut_ptr().cast::<Self>().write_unaligned(self) }
    }
}

impl Vector for u64 {
    fn xor(self, other: Self) -> Self {
        self ^ other
    }
}

impl Vector for __m128i {
    fn xor(self, other: Self) -> Self {
        // SAFETY: SSE2 is part of x86-64.
        unsafe { _mm_xor_si128(self, other) }
    }
}

impl Vector for __m256i {
    fn xor(self, other: Self) -> Self {
        // SAFETY: the crate only compiles with AVX2 enabled.
        unsafe { _mm256_xor_si256(self, other) }
    }
}

#[cfg(target_feature = "avx512f")]
impl Vector for __m512i {
    fn xor(self, other: Self) -> Self {
        // SAFETY: the feature is enabled at compile time.
        unsafe { _mm512_xor_si512(self, other) }
    }
}

#[cfg(target_feature = "avx512f")]
type Widest = __m512i;
#[cfg(not(target_feature = "avx512f"))]
type Widest = __m256i;

impl Vector for [Widest; 8] {
    fn xor(self, other: Self) -> Self {
        std::array::from_fn(|i| self[i].xor(other[i]))
    }
}

#[cfg(test)]
mod tests {
    use crate::{BitMatrix, Prg};

    #[test]
    fn matches_the_definition() {
        let mut prg = Prg::new([4; 32]);
        for (m, n, lanes) in
            [(0, 3, 200), (3, 0, 200), (2, 2, 0), (1, 1, 1), (8, 8, 5000), (70, 131, 950), (130, 64, 128)]
        {
            let secret = prg.matrix(n, lanes);
            for public in [prg.matrix(m, n), BitMatrix::from_fn(m, n, |i, j| (i + j) % 37 == 0)] {
                let entry =
                    |i, lane| (0..n).fold(false, |sum, j| sum ^ (public.get(i, j) & secret.get(j, lane)));
                let expected = BitMatrix::from_fn(m, lanes, entry);
                assert_eq!(secret.mix_rows(&public), expected);
                assert_eq!(secret.transpose().mix_lanes(&public), expected.transpose());
            }
        }
    }
}
