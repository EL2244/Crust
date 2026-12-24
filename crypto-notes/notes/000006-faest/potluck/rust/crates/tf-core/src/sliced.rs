//! Straight-line XOR circuits over long rows, evaluated 512 lanes at a time.

use crate::BitMatrix;
use std::ops::{BitAnd, BitXor};

/// 512 lanes of one row.
#[derive(Clone, Copy, Default)]
#[repr(transparent)]
pub struct Wide([u64; 8]);

impl Wide {
    /// All lanes zero.
    pub const ZERO: Self = Self([0; 8]);

    /// `word` in each of the eight positions.
    #[inline(always)]
    pub fn splat(word: u64) -> Self {
        Self([word; 8])
    }

    /// Rotates each of the eight words.
    #[inline(always)]
    pub fn rotate_left(self, bits: u32) -> Self {
        kernel::rotate_left(self, bits)
    }
}

#[cfg(target_feature = "avx512f")]
mod kernel {
    use super::*;
    use std::arch::x86_64::*;
    use std::mem::transmute;

    /// Reads `count` words, between 1 and 8, from `source`, which must have that many.
    #[inline(always)]
    pub unsafe fn load(source: *const u64, count: usize) -> Wide {
        // SAFETY: the mask limits the access to `count` words.
        unsafe { transmute::<__m512i, Wide>(_mm512_maskz_loadu_epi64(0xff >> (8 - count), source.cast())) }
    }

    /// Writes `count` words, between 1 and 8, to `target`, which must have room for them.
    #[inline(always)]
    pub unsafe fn store(target: *mut u64, count: usize, value: Wide) {
        // SAFETY: the mask limits the access to `count` words.
        unsafe {
            _mm512_mask_storeu_epi64(target.cast(), 0xff >> (8 - count), transmute::<Wide, __m512i>(value))
        }
    }

    #[inline(always)]
    pub fn rotate_left(value: Wide, bits: u32) -> Wide {
        // SAFETY: AVX-512F is enabled, and both types are 64 bytes of plain data.
        unsafe {
            let rotated =
                _mm512_rolv_epi64(transmute::<Wide, __m512i>(value), _mm512_set1_epi64(bits.into()));
            transmute::<__m512i, Wide>(rotated)
        }
    }

    impl BitXor for Wide {
        type Output = Self;
        #[inline(always)]
        fn bitxor(self, rhs: Self) -> Self {
            // SAFETY: AVX-512F is enabled, and both types are 64 bytes of plain data.
            unsafe {
                transmute::<__m512i, Wide>(_mm512_xor_si512(
                    transmute::<Wide, __m512i>(self),
                    transmute::<Wide, __m512i>(rhs),
                ))
            }
        }
    }

    impl BitAnd for Wide {
        type Output = Self;
        #[inline(always)]
        fn bitand(self, rhs: Self) -> Self {
            // SAFETY: AVX-512F is enabled, and both types are 64 bytes of plain data.
            unsafe {
                transmute::<__m512i, Wide>(_mm512_and_si512(
                    transmute::<Wide, __m512i>(self),
                    transmute::<Wide, __m512i>(rhs),
                ))
            }
        }
    }
}

#[cfg(not(target_feature = "avx512f"))]
mod kernel {
    use super::*;

    /// Reads `count` words, between 1 and 8, from `source`, which must have that many.
    #[inline(always)]
    pub unsafe fn load(source: *const u64, count: usize) -> Wide {
        let mut value = Wide::ZERO;
        // SAFETY: both sides have at least `count` words.
        unsafe { source.copy_to_nonoverlapping(value.0.as_mut_ptr(), count) };
        value
    }

    /// Writes `count` words, between 1 and 8, to `target`, which must have room for them.
    #[inline(always)]
    pub unsafe fn store(target: *mut u64, count: usize, value: Wide) {
        // SAFETY: both sides have at least `count` words.
        unsafe { target.copy_from_nonoverlapping(value.0.as_ptr(), count) };
    }

    #[inline(always)]
    pub fn rotate_left(value: Wide, bits: u32) -> Wide {
        Wide(value.0.map(|word| word.rotate_left(bits)))
    }

    impl BitXor for Wide {
        type Output = Self;
        #[inline(always)]
        fn bitxor(self, rhs: Self) -> Self {
            Self(std::array::from_fn(|i| self.0[i] ^ rhs.0[i]))
        }
    }

    impl BitAnd for Wide {
        type Output = Self;
        #[inline(always)]
        fn bitand(self, rhs: Self) -> Self {
            Self(std::array::from_fn(|i| self.0[i] & rhs.0[i]))
        }
    }
}

/// Between one and eight consecutive words of a row.
#[derive(Clone, Copy)]
pub struct Window {
    start: usize,
    count: usize,
}

/// The windows that cover the first `words` words of a row.
#[inline(always)]
pub fn windows(words: usize) -> impl Iterator<Item = Window> {
    (0..words.div_ceil(8)).map(move |i| Window { start: 8 * i, count: (words - 8 * i).min(8) })
}

impl Window {
    /// This window, `words` words further along the row.
    #[inline(always)]
    pub fn shifted(self, words: usize) -> Self {
        Self { start: self.start + words, ..self }
    }

    #[inline(always)]
    fn assert_inside(self, matrix: &BitMatrix, rows: usize) {
        assert!(matrix.rows() == rows && self.count <= matrix.stride().saturating_sub(self.start));
    }

    /// Reads this window from each of the `N` rows of `matrix`.
    #[inline(always)]
    pub fn load<const N: usize>(self, matrix: &BitMatrix) -> [Wide; N] {
        self.assert_inside(matrix, N);
        let mut values = [Wide::ZERO; N];
        for row in 0..N {
            // SAFETY: the window lies inside the row.
            values[row] = unsafe {
                kernel::load(matrix.words().as_ptr().add(row * matrix.stride() + self.start), self.count)
            };
        }
        values
    }

    /// Overwrites this window in each of the `N` rows of `matrix`, padding bits included.
    #[inline(always)]
    pub fn store<const N: usize>(self, matrix: &mut BitMatrix, values: [Wide; N]) {
        self.assert_inside(matrix, N);
        let (stride, words) = (matrix.stride(), matrix.words_mut().as_mut_ptr());
        for row in 0..N {
            // SAFETY: the window lies inside the row.
            unsafe { kernel::store(words.add(row * stride + self.start), self.count, values[row]) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Prg;

    #[test]
    fn matches_a_bitwise_loop() {
        for lanes in [0, 1, 64, 500, 512, 1100] {
            let (input, mut output) = (Prg::new([3; 32]).matrix(2, lanes), BitMatrix::zero(2, lanes));
            for window in windows(input.stride()) {
                let [a, b] = window.load(&input);
                window.store(&mut output, [a, a ^ b]);
            }
            assert_eq!(
                output,
                BitMatrix::from_fn(2, lanes, |r, l| input.get(0, l) ^ (r == 1 && input.get(1, l)))
            );
        }
    }

    #[test]
    fn shifts_rotations_and_masks_match_words() {
        let (input, mut output) = (Prg::new([4; 32]).matrix(1, 13 * 64), BitMatrix::zero(1, 10 * 64));
        let mask = 0x0123_4567_89ab_cdef;
        for window in windows(10) {
            let [value] = window.shifted(3).load(&input);
            window.store(&mut output, [value.rotate_left(5) & Wide::splat(mask)]);
        }
        assert!(output.words().iter().zip(&input.words()[3..]).all(|(o, i)| *o == i.rotate_left(5) & mask));
    }

    #[test]
    fn a_window_must_lie_inside_the_matrix() {
        let load = |rows, words: usize| {
            let window = windows(8).next().unwrap().shifted(1);
            std::panic::catch_unwind(|| window.load::<2>(&BitMatrix::zero(rows, 64 * words))).is_ok()
        };
        assert_eq!([load(2, 9), load(2, 8), load(3, 9)], [true, false, false]);
    }

    #[test]
    #[should_panic]
    fn a_window_is_not_stored_in_a_matrix_of_another_height() {
        windows(1).for_each(|window| window.store(&mut BitMatrix::zero(2, 64), [Wide::ZERO]));
    }
}
