//! A 512-bit register: AVX-512 where available, otherwise a pair of AVX2 registers.

use std::alloc::{Layout, alloc_zeroed, handle_alloc_error};
use std::arch::x86_64::*;
use std::mem::transmute;
use std::ops::{BitAnd, BitXor, BitXorAssign};
use std::ptr::NonNull;
use tf_core::{BitMatrix, Gf128};

#[cfg(target_feature = "avx512bw")]
type Registers = [__m512i; 1];
#[cfg(not(target_feature = "avx512bw"))]
type Registers = [__m256i; 2];

/// Applies the first intrinsic (AVX-512) or the second (AVX2) to each register of the operands.
macro_rules! each_register {
    ($wide:ident, $narrow:ident, [$($operand:expr),*] $(, $extra:expr)?) => {{
        #[cfg(target_feature = "avx512bw")]
        use $wide as intrinsic;
        #[cfg(not(target_feature = "avx512bw"))]
        use $narrow as intrinsic;
        // SAFETY: the intrinsic's feature is enabled at compile time, and it touches no memory.
        Vector(std::array::from_fn(|_i| unsafe { intrinsic($($operand.0[_i],)* $($extra)?) }))
    }};
}

/// One bit from each of 512 lanes.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
pub struct Vector(Registers);

impl Vector {
    /// The number of bits.
    pub const LANES: usize = 512;
    /// The number of 64-bit words.
    pub const WORDS: usize = 8;
    /// All zeros.
    pub const ZERO: Self = Self::from_words([0; 8]);

    /// The vector whose lanes are the bits of `words`.
    #[inline(always)]
    pub const fn from_words(words: [u64; 8]) -> Self {
        // SAFETY: both types are 64 bytes of plain data.
        unsafe { transmute(words) }
    }

    /// Like `vec![ZERO; count]`, but lets the allocator skip writing memory that is already zero.
    pub fn zeros(count: usize) -> Vec<Self> {
        let capacity = count.max(1);
        let layout = Layout::array::<Self>(capacity).expect("it fits in memory");
        // SAFETY: the size is not zero, the layout is that of the capacity, and zeros are vectors.
        unsafe {
            let start = NonNull::new(alloc_zeroed(layout)).unwrap_or_else(|| handle_alloc_error(layout));
            Vec::from_raw_parts(start.as_ptr().cast(), count, capacity)
        }
    }

    /// The same memory, 64 lanes at a time.
    pub fn words(vectors: &[Self]) -> &[u64] {
        // SAFETY: same memory, weaker alignment, and every bit pattern is valid for both types.
        unsafe { std::slice::from_raw_parts(vectors.as_ptr().cast(), Self::WORDS * vectors.len()) }
    }

    /// The same memory, 64 lanes at a time and writable.
    pub fn words_mut(vectors: &mut [Self]) -> &mut [u64] {
        // SAFETY: same memory, weaker alignment, and every bit pattern is valid for both types.
        unsafe { std::slice::from_raw_parts_mut(vectors.as_mut_ptr().cast(), Self::WORDS * vectors.len()) }
    }

    /// The same memory, 128 lanes at a time.
    #[inline(always)]
    pub fn elements(vectors: &[Self]) -> &[Gf128] {
        // SAFETY: same memory, weaker alignment, and every bit pattern is valid for both types.
        unsafe { std::slice::from_raw_parts(vectors.as_ptr().cast(), 4 * vectors.len()) }
    }

    /// The same memory, 128 lanes at a time and writable.
    #[inline(always)]
    pub fn elements_mut(vectors: &mut [Self]) -> &mut [Gf128] {
        // SAFETY: same memory, weaker alignment, and every bit pattern is valid for both types.
        unsafe { std::slice::from_raw_parts_mut(vectors.as_mut_ptr().cast(), 4 * vectors.len()) }
    }

    /// The `index`-th 512 lanes of `N` rows from `first` on. Missing lanes and rows are zero.
    #[inline(always)]
    pub fn load_rows<const N: usize>(matrix: &BitMatrix, first: usize, index: usize) -> [Self; N] {
        let (stride, mut values) = (matrix.stride(), [Self::ZERO; N]);
        let count = (stride - 8 * index).min(8);
        for row in 0..N {
            if first + row < matrix.rows() {
                values[row] = Self::load(&matrix.words()[(first + row) * stride + 8 * index..][..count]);
            }
        }
        values
    }

    /// The inverse of [`load_rows`](Self::load_rows). It may set padding bits.
    #[inline(always)]
    pub fn store_rows<const N: usize>(matrix: &mut BitMatrix, first: usize, index: usize, values: [Self; N]) {
        let (rows, stride, words) = (matrix.rows(), matrix.stride(), matrix.words_mut());
        let count = (stride - 8 * index).min(8);
        for row in 0..N {
            if first + row < rows {
                values[row].store(&mut words[(first + row) * stride + 8 * index..][..count]);
            }
        }
    }

    /// Reads at most eight words.
    #[inline(always)]
    fn load(words: &[u64]) -> Self {
        #[cfg(target_feature = "avx512bw")]
        // SAFETY: the mask covers only words that exist.
        return Self([unsafe { _mm512_maskz_loadu_epi64(word_mask(words), words.as_ptr().cast()) }]);
        #[cfg(not(target_feature = "avx512bw"))]
        Self::from_words(std::array::from_fn(|i| words.get(i).copied().unwrap_or(0)))
    }

    /// Writes at most eight words.
    #[inline(always)]
    fn store(self, words: &mut [u64]) {
        // SAFETY: the mask covers only words that exist, and a vector is 64 bytes of plain data.
        unsafe {
            #[cfg(target_feature = "avx512bw")]
            _mm512_mask_storeu_epi64(words.as_mut_ptr().cast(), word_mask(words), self.0[0]);
            #[cfg(not(target_feature = "avx512bw"))]
            words.copy_from_slice(&transmute::<Self, [u64; 8]>(self)[..words.len()]);
        }
    }

    /// Copies the high half of each 128 lanes onto the low half.
    #[inline(always)]
    pub fn high_halves(self) -> Self {
        each_register!(_mm512_unpackhi_epi64, _mm256_unpackhi_epi64, [self, self])
    }

    /// Replaces each byte, which must be below 16, by that entry of `table`, in constant time.
    #[inline(always)]
    pub fn lookup(self, table: &[u8; 16]) -> Self {
        // SAFETY: both types are 16 bytes of plain data.
        let table: __m128i = unsafe { transmute(*table) };
        let table = each_register!(_mm512_broadcast_i32x4, _mm256_broadcastsi128_si256, [], table);
        each_register!(_mm512_shuffle_epi8, _mm256_shuffle_epi8, [table, self])
    }

    /// Shifts each 64-bit word towards its high end.
    #[inline(always)]
    pub fn shift_left(self, bits: usize) -> Self {
        each_register!(_mm512_sll_epi64, _mm256_sll_epi64, [self], _mm_cvtsi32_si128(bits as i32))
    }

    /// Shifts each 64-bit word towards its low end.
    #[inline(always)]
    pub fn shift_right(self, bits: usize) -> Self {
        each_register!(_mm512_srl_epi64, _mm256_srl_epi64, [self], _mm_cvtsi32_si128(bits as i32))
    }
}

/// One bit for each of the first eight words that exist.
#[cfg(target_feature = "avx512bw")]
#[inline(always)]
fn word_mask(words: &[u64]) -> u8 {
    ((1u32 << words.len().min(8)) - 1) as u8
}

impl BitXor for Vector {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        each_register!(_mm512_xor_si512, _mm256_xor_si256, [self, rhs])
    }
}

impl BitXorAssign for Vector {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        *self = *self ^ rhs;
    }
}

impl BitAnd for Vector {
    type Output = Self;
    #[inline(always)]
    fn bitand(self, rhs: Self) -> Self {
        each_register!(_mm512_and_si512, _mm256_and_si256, [self, rhs])
    }
}

/// Cuts the `N` vectors into cells of `bits` bits and transposes each `N` by `N` square of cells.
/// `N` is a power of two, at most 16, and `N * bits` is at most 128.
#[inline(always)]
pub fn transpose_cells<const N: usize>(rows: &mut [Vector; N], bits: usize) {
    swap_cells::<N, 1>(rows, bits);
    swap_cells::<N, 2>(rows, 2 * bits);
    swap_cells::<N, 4>(rows, 4 * bits);
    swap_cells::<N, 8>(rows, 8 * bits);
}

/// Exchanges the odd cells of each row with the even cells of the row `DISTANCE` below it.
#[inline(always)]
fn swap_cells<const N: usize, const DISTANCE: usize>(rows: &mut [Vector; N], bits: usize) {
    for upper in 0..N.saturating_sub(DISTANCE) {
        if upper & DISTANCE != 0 {
            continue;
        }
        let (a, b) = (rows[upper], rows[upper + DISTANCE]);
        (rows[upper], rows[upper + DISTANCE]) = if bits == 64 {
            (
                each_register!(_mm512_unpacklo_epi64, _mm256_unpacklo_epi64, [a, b]),
                each_register!(_mm512_unpackhi_epi64, _mm256_unpackhi_epi64, [a, b]),
            )
        } else {
            let even = Vector::from_words([u64::MAX / ((1 << bits) + 1); 8]);
            let difference = (a.shift_right(bits) ^ b) & even;
            (a ^ difference.shift_left(bits), b ^ difference)
        };
    }
}

/// Brings memory into the second-level cache a little at a time, so that no request has to wait.
pub struct Prefetcher(*const Vector);

impl Prefetcher {
    pub fn new(start: &[Vector]) -> Self {
        Self(start.as_ptr())
    }

    /// Asks for the next `count` vectors.
    #[inline(always)]
    pub fn fetch(&mut self, count: usize) {
        for _ in 0..count {
            // SAFETY: a prefetch has no effect on the program's state, whatever the address.
            unsafe { _mm_prefetch::<_MM_HINT_T1>(self.0.cast()) };
            self.0 = self.0.wrapping_add(1);
        }
    }
}
