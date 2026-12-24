//! Dense matrices over F2.

mod product;
mod transpose;

pub use transpose::transpose_into;

use crate::Gf128;
use std::ops::{BitXor, BitXorAssign, Range};

/// The little-endian bytes of `words`.
pub fn bytes(words: &[u64]) -> &[u8] {
    // SAFETY: same memory, weaker alignment, and every bit pattern is valid for both types.
    unsafe { std::slice::from_raw_parts(words.as_ptr().cast(), size_of_val(words)) }
}

/// The little-endian bytes of `words`, writable.
pub fn bytes_mut(words: &mut [u64]) -> &mut [u8] {
    // SAFETY: same memory, weaker alignment, and every bit pattern is valid for both types.
    unsafe { std::slice::from_raw_parts_mut(words.as_mut_ptr().cast(), size_of_val(words)) }
}

/// `target ^= source`, for slices of equal length.
#[inline]
pub fn xor_into(target: &mut [u64], source: &[u64]) {
    assert_eq!(target.len(), source.len());
    for (t, s) in target.iter_mut().zip(source) {
        *t ^= s;
    }
}

/// XORs the bits `range` of `source` into `target`, starting at bit `at`.
#[inline]
pub fn xor_bits(target: &mut [u64], at: usize, source: &[u64], range: Range<usize>) {
    let head = range.len().min(at.wrapping_neg() % 64);
    if head != 0 {
        target[at / 64] ^= read_bits(source, range.start, head) << (at % 64);
    }
    let (first, from) = (at.div_ceil(64), range.start + head);
    let (words, tail) = ((range.len() - head) / 64, (range.len() - head) % 64);
    if words != 0 {
        let (body, source) = (&mut target[first..][..words], &source[from / 64..]);
        match from % 64 {
            0 => xor_into(body, &source[..words]),
            shift => {
                for ((word, low), high) in body.iter_mut().zip(source).zip(&source[1..=words]) {
                    *word ^= low >> shift | high << (64 - shift);
                }
            }
        }
    }
    if tail != 0 {
        target[first + words] ^= read_bits(source, range.end - tail, tail);
    }
}

/// The `count` bits starting at bit `from`, for `count` between 1 and 63.
#[inline]
fn read_bits(source: &[u64], from: usize, count: usize) -> u64 {
    let window = u128::from(source[(from + count - 1) / 64]) << 64 | u128::from(source[from / 64]);
    (window >> (from % 64)) as u64 & ((1 << count) - 1)
}

/// A matrix of `rows` bit strings, each `lanes` bits long.
///
/// Each row occupies [`stride`](Self::stride) words. The unused bits of its last word are zero;
/// code that writes whole words restores this with [`clear_padding`](Self::clear_padding).
/// `==` is not constant-time.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BitMatrix {
    rows: usize,
    lanes: usize,
    words: Vec<u64>,
}

crate::spare!(BitMatrix { rows, lanes, words });

impl BitMatrix {
    /// The zero matrix.
    pub fn zero(rows: usize, lanes: usize) -> Self {
        // Unsafe kernels rely on this length, so it must not wrap around.
        let length = rows.checked_mul(lanes.div_ceil(64)).expect("the matrix is too large");
        Self { rows, lanes, words: vec![0; length] }
    }

    /// The matrix whose entries are `bit(row, lane)`.
    pub fn from_fn(rows: usize, lanes: usize, mut bit: impl FnMut(usize, usize) -> bool) -> Self {
        let mut out = Self::zero(rows, lanes);
        for row in 0..rows {
            for lane in 0..lanes {
                out.row_mut(row)[lane / 64] |= u64::from(bit(row, lane)) << (lane % 64);
            }
        }
        out
    }

    /// Inverse of [`to_bytes`](Self::to_bytes). Padding bits are ignored.
    pub fn from_bytes(rows: usize, lanes: usize, encoding: &[u8]) -> Self {
        let width = lanes.div_ceil(8);
        assert_eq!(encoding.len(), rows * width);
        let mut out = Self::zero(rows, lanes);
        if width.is_multiple_of(8) {
            bytes_mut(&mut out.words).copy_from_slice(encoding);
        } else {
            for (row, source) in encoding.chunks_exact(width).enumerate() {
                bytes_mut(out.row_mut(row))[..width].copy_from_slice(source);
            }
        }
        out.clear_padding();
        out
    }

    /// The rows in order, each padded to a whole byte.
    pub fn to_bytes(&self) -> Vec<u8> {
        if self.lanes.is_multiple_of(64) {
            return bytes(&self.words).to_vec();
        }
        let mut out = Vec::with_capacity(self.rows * self.lanes.div_ceil(8));
        (0..self.rows).for_each(|row| out.extend_from_slice(self.row_bytes(row)));
        out
    }

    /// One 128-lane row per element.
    pub fn from_elements(elements: &[Gf128]) -> Self {
        let words = elements.iter().flat_map(|e| [e.to_u128() as u64, (e.to_u128() >> 64) as u64]);
        Self { rows: elements.len(), lanes: 128, words: words.collect() }
    }

    /// The rows of a 128-lane matrix as field elements.
    pub fn to_elements(&self) -> Vec<Gf128> {
        assert_eq!(self.lanes, 128);
        bytes(&self.words).as_chunks().0.iter().map(|&b| Gf128::from_bytes(b)).collect()
    }

    /// The number of rows.
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// The number of bits in a row.
    pub fn lanes(&self) -> usize {
        self.lanes
    }

    /// The number of words in a row.
    #[inline]
    pub fn stride(&self) -> usize {
        self.lanes.div_ceil(64)
    }

    /// All words, row by row.
    pub fn words(&self) -> &[u64] {
        &self.words
    }

    /// All words, row by row, writable.
    pub fn words_mut(&mut self) -> &mut [u64] {
        &mut self.words
    }

    /// One row.
    #[inline]
    pub fn row(&self, row: usize) -> &[u64] {
        &self.words[row * self.stride()..][..self.stride()]
    }

    /// One row, writable.
    #[inline]
    pub fn row_mut(&mut self, row: usize) -> &mut [u64] {
        let stride = self.stride();
        &mut self.words[row * stride..][..stride]
    }

    /// One row, padded to a whole byte.
    pub fn row_bytes(&self, row: usize) -> &[u8] {
        &bytes(self.row(row))[..self.lanes.div_ceil(8)]
    }

    /// One entry.
    #[inline]
    pub fn get(&self, row: usize, lane: usize) -> bool {
        assert!(lane < self.lanes);
        self.row(row)[lane / 64] >> (lane % 64) & 1 == 1
    }

    /// Zeroes the unused bits at the end of each row.
    pub fn clear_padding(&mut self) {
        let (stride, used) = (self.stride(), self.lanes % 64);
        if used != 0 {
            self.words.chunks_exact_mut(stride).for_each(|row| row[stride - 1] &= (1 << used) - 1);
        }
    }

    /// The listed rows, in the order given; a range or any other list of indices.
    pub fn select_rows(&self, rows: impl IntoIterator<Item = usize>) -> Self {
        let rows = rows.into_iter();
        let mut out = Self {
            rows: 0,
            lanes: self.lanes,
            words: Vec::with_capacity(rows.size_hint().0 * self.stride()),
        };
        for row in rows {
            // Most rows are one or two words, for which a call to `memcpy` costs more than the copy.
            match *self.row(row) {
                [word] => out.words.push(word),
                [low, high] => out.words.extend([low, high]),
                ref words => out.words.extend_from_slice(words),
            }
            out.rows += 1;
        }
        out
    }

    /// The lanes `range` of every row.
    pub fn slice_lanes(&self, range: Range<usize>) -> Self {
        let mut out = Self::zero(self.rows, range.len());
        out.xor_lanes(0, self, range);
        out
    }

    /// XORs the lanes `range` of `source` into this matrix, starting at lane `at`.
    pub fn xor_lanes(&mut self, at: usize, source: &Self, range: Range<usize>) {
        assert!(source.rows == self.rows && range.end <= source.lanes && at + range.len() <= self.lanes);
        if range.len() > 256 {
            return (0..self.rows)
                .for_each(|row| xor_bits(self.row_mut(row), at, source.row(row), range.clone()));
        }
        // Narrow ranges go column by column, in pieces that lie within one word on both sides.
        let (mut from, mut to, stride) = (range.start, at, self.stride());
        while from < range.end {
            let count = (range.end - from).min(64 - from % 64).min(64 - to % 64);
            for row in 0..self.rows {
                let piece =
                    source.words[row * source.stride() + from / 64] >> (from % 64) & u64::MAX >> (64 - count);
                self.words[row * stride + to / 64] ^= piece << (to % 64);
            }
            (from, to) = (from + count, to + count);
        }
    }

    /// XORs row `from` of `source`, which may have fewer lanes, into row `row`.
    pub fn xor_row(&mut self, row: usize, source: &Self, from: usize) {
        assert!(source.lanes <= self.lanes);
        xor_into(&mut self.row_mut(row)[..source.stride()], source.row(from));
    }

    /// The parts, of which there is at least one, on top of each other.
    pub fn stack(parts: &[&Self]) -> Self {
        let lanes = parts[0].lanes;
        assert!(parts.iter().all(|part| part.lanes == lanes));
        let words = parts.iter().map(|part| part.words()).collect::<Vec<_>>().concat();
        Self { rows: parts.iter().map(|part| part.rows).sum(), lanes, words }
    }

    /// The parts, of which there is at least one, side by side with no gaps.
    pub fn concat(parts: &[&Self]) -> Self {
        let mut out = Self::zero(parts[0].rows, parts.iter().map(|part| part.lanes).sum());
        let mut at = 0;
        for part in parts {
            out.xor_lanes(at, part, 0..part.lanes);
            at += part.lanes;
        }
        out
    }

    /// The same bits, read row by row with no gaps, cut into `rows` rows of `lanes` bits.
    pub fn reshape(&self, rows: usize, lanes: usize) -> Self {
        assert_eq!(rows * lanes, self.rows * self.lanes);
        if (lanes | self.lanes).is_multiple_of(64) {
            return Self { rows, lanes, words: self.words.clone() };
        }
        let mut out = Self::zero(rows, lanes);
        let (mut row, mut at) = (0, 0);
        for source in 0..self.rows {
            let mut from = 0;
            while from < self.lanes {
                let count = (lanes - at).min(self.lanes - from);
                xor_bits(out.row_mut(row), at, self.row(source), from..from + count);
                from += count;
                (row, at) = if at + count == lanes { (row + 1, 0) } else { (row, at + count) };
            }
        }
        out
    }

    /// The product `public * self`: row `i` is the sum of the rows that row `i` of `public` selects.
    /// Constant-time in `self` only.
    pub fn mix_rows(&self, public: &Self) -> Self {
        product::multiply(public, self)
    }

    /// The product `self * transpose(public)`: the linear map `public` applied to every row.
    /// Constant-time in `self` only.
    pub fn mix_lanes(&self, public: &Self) -> Self {
        self.transpose().mix_rows(public).transpose()
    }

    /// The matrix with rows and lanes exchanged.
    pub fn transpose(&self) -> Self {
        let mut out = Self::zero(self.lanes, self.rows);
        transpose_into(&mut out.words, &self.words, self.rows, self.lanes);
        out
    }
}

impl BitXorAssign<&BitMatrix> for BitMatrix {
    fn bitxor_assign(&mut self, rhs: &BitMatrix) {
        assert_eq!((self.rows, self.lanes), (rhs.rows, rhs.lanes));
        let (target, source) = crate::ct::settled(&mut self.words, &rhs.words);
        xor_into(target, source);
    }
}

impl BitXor<&BitMatrix> for BitMatrix {
    type Output = BitMatrix;
    fn bitxor(mut self, rhs: &BitMatrix) -> BitMatrix {
        self ^= rhs;
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Prg;

    #[test]
    fn lanes_move_between_any_offsets() {
        let mut prg = Prg::new([8; 32]);
        let (source, target) = (prg.matrix(3, 450), prg.matrix(3, 500));
        for (at, from) in
            [0, 1, 63, 64, 150].into_iter().flat_map(|at| [0, 7, 64, 100].map(|from| (at, from)))
        {
            for length in [0, 1, 63, 64, 65, 128, 256, 257, 350] {
                let mut sum = target.clone();
                sum.xor_lanes(at, &source, from..from + length);
                let moved = |r, l| (at..at + length).contains(&l) && source.get(r, from + l - at);
                assert_eq!(sum, BitMatrix::from_fn(3, 500, moved) ^ &target);
            }
        }
    }

    #[test]
    fn reshaping_matches_the_definitions() {
        let mut prg = Prg::new([2; 32]);
        for (rows, lanes) in [(1, 1), (3, 70), (128, 128), (130, 257)] {
            let m = prg.matrix(rows, lanes);
            let flat = |i| m.get(i / lanes, i % lanes);
            assert_eq!(m.reshape(lanes, rows), BitMatrix::from_fn(lanes, rows, |r, l| flat(r * rows + l)));
            assert_eq!(BitMatrix::from_bytes(rows, lanes, &m.to_bytes()), m);
            let (left, right) = (m.slice_lanes(0..lanes / 2), m.slice_lanes(lanes / 2..lanes));
            assert_eq!(right, BitMatrix::from_fn(rows, right.lanes(), |r, l| m.get(r, lanes / 2 + l)));
            assert_eq!(BitMatrix::concat(&[&left, &right]), m);
            assert_eq!(BitMatrix::stack(&[&m.select_rows(0..1), &m.select_rows(1..rows)]), m);
        }
        let (m, elements) = (prg.matrix(3, 70), prg.blocks::<3>());
        assert_eq!(
            m.reshape(35, 6),
            BitMatrix::from_fn(35, 6, |r, l| m.get((6 * r + l) / 70, (6 * r + l) % 70))
        );
        let rows = BitMatrix::from_elements(&elements);
        assert_eq!(rows, BitMatrix::from_fn(3, 128, |r, l| elements[r].to_u128() >> l & 1 == 1));
        assert_eq!(rows.to_elements(), elements);
    }

    #[test]
    fn a_row_is_added_to_the_start_of_another() {
        let mut prg = Prg::new([4; 32]);
        for lanes in [1, 64, 70, 200] {
            let (source, target) = (prg.matrix(2, lanes), prg.matrix(3, 200));
            let mut sum = target.clone();
            sum.xor_row(2, &source, 1);
            assert_eq!(
                sum,
                BitMatrix::from_fn(3, 200, |r, l| r == 2 && l < lanes && source.get(1, l)) ^ &target
            );
        }
    }

    #[test]
    #[should_panic]
    fn a_longer_row_is_not_added() {
        BitMatrix::zero(1, 65).xor_row(0, &BitMatrix::zero(1, 66), 0);
    }

    #[test]
    #[should_panic(expected = "too large")]
    fn the_size_cannot_wrap_around() {
        BitMatrix::zero(64, usize::MAX);
    }

    #[test]
    fn xor_bits_handles_every_alignment() {
        let mut prg = Prg::new([3; 32]);
        let (source, before) = (prg.matrix(1, 320), prg.matrix(1, 320));
        for count in [0, 1, 2, 63, 64, 65, 127, 128, 200, 256] {
            for at in 0..=64 {
                for from in 0..=64 {
                    let mut after = before.clone();
                    xor_bits(after.row_mut(0), at, source.row(0), from..from + count);
                    let moved = |_, l| (at..at + count).contains(&l) && source.get(0, l - at + from);
                    assert_eq!(after, BitMatrix::from_fn(1, 320, moved) ^ &before);
                }
            }
        }
    }
}
