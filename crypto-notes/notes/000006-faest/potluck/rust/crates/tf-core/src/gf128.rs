//! The field GF(2^128) = `F2[x] / (x^128 + x^7 + x^2 + x + 1)`, also used as a plain 128-bit block.

use std::arch::x86_64::*;
use std::mem::transmute;
use std::ops::{BitAnd, BitXor, BitXorAssign, Mul};

/// A field element; bit `i` is the coefficient of `x^i`. Addition is written `^`.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct Gf128(pub __m128i);

impl Gf128 {
    /// The additive identity.
    pub const ZERO: Self = Self::new(0);
    /// The multiplicative identity.
    pub const ONE: Self = Self::new(1);

    /// The element whose coefficients are the bits of `value`.
    #[inline]
    pub const fn new(value: u128) -> Self {
        // SAFETY: both types are 16 bytes of plain data.
        Self(unsafe { transmute::<u128, __m128i>(value) })
    }

    /// The coefficients as an integer.
    #[inline]
    pub const fn to_u128(self) -> u128 {
        // SAFETY: both types are 16 bytes of plain data.
        unsafe { transmute::<__m128i, u128>(self.0) }
    }

    /// Reads a little-endian encoding.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 16]) -> Self {
        Self::new(u128::from_le_bytes(bytes))
    }

    /// The little-endian encoding.
    #[inline]
    pub const fn to_bytes(self) -> [u8; 16] {
        self.to_u128().to_le_bytes()
    }

    /// The product in `F2[x]`, low half first.
    #[inline]
    pub fn carryless_mul(self, rhs: Self) -> [Self; 2] {
        let [low, middle, high] = self.partial_products(rhs);
        // SAFETY: SSE2 is part of x86-64.
        unsafe { [low ^ Self(_mm_slli_si128::<8>(middle.0)), high ^ Self(_mm_srli_si128::<8>(middle.0))] }
    }

    /// The inner product, with a single reduction.
    #[inline]
    pub fn dot<const N: usize>(a: &[Self; N], b: &[Self; N]) -> Self {
        let mut sums = [Self::ZERO; 3];
        for (a, b) in a.iter().zip(b) {
            sums.iter_mut().zip(a.partial_products(*b)).for_each(|(sum, part)| *sum ^= part);
        }
        Self::reduce(sums)
    }

    /// The unreduced product, as the coefficients of `1`, `x^64` and `x^128`.
    #[inline]
    pub fn partial_products(self, rhs: Self) -> [Self; 3] {
        let (a, b) = (self.0, rhs.0);
        // SAFETY: the crate only compiles with PCLMULQDQ enabled.
        unsafe {
            let middle = Self(_mm_clmulepi64_si128::<0x01>(a, b)) ^ Self(_mm_clmulepi64_si128::<0x10>(a, b));
            [Self(_mm_clmulepi64_si128::<0x00>(a, b)), middle, Self(_mm_clmulepi64_si128::<0x11>(a, b))]
        }
    }

    /// Reduces a sum of [`partial_products`](Self::partial_products).
    #[inline]
    pub fn reduce([low, middle, high]: [Self; 3]) -> Self {
        low ^ (middle ^ high.times_x64()).times_x64()
    }

    /// The product with `x^64`.
    #[inline]
    pub fn times_x64(self) -> Self {
        // SAFETY: the crate only compiles with PCLMULQDQ enabled.
        unsafe {
            Self(_mm_slli_si128::<8>(self.0)) ^ Self(_mm_clmulepi64_si128::<0x01>(self.0, Self::new(0x87).0))
        }
    }

    /// The inverse, or zero for zero.
    pub fn inverse(self) -> Self {
        // x^(2^128 - 2) is the square of x^(2^127 - 1).
        let root = (1..127).fold(self, |power, _| power * power * self);
        root * root
    }

    /// Adds `words` to the four 32-bit words of a block, each modulo 2^32.
    #[inline]
    pub fn add_words(self, words: [u32; 4]) -> Self {
        // SAFETY: SSE2 is part of x86-64, and both types are 16 bytes of plain data.
        Self(unsafe { _mm_add_epi32(self.0, transmute::<[u32; 4], __m128i>(words)) })
    }

    /// `self` if `bit` is set, otherwise zero.
    #[inline]
    pub fn times_bit(self, bit: bool) -> Self {
        // SAFETY: SSE2 is part of x86-64.
        self & Self(unsafe { _mm_set1_epi64x(crate::ct::mask(bit) as i64) })
    }
}

impl BitXor for Gf128 {
    type Output = Self;
    #[inline]
    fn bitxor(self, rhs: Self) -> Self {
        // SAFETY: SSE2 is part of x86-64.
        Self(unsafe { _mm_xor_si128(self.0, rhs.0) })
    }
}

impl BitXorAssign for Gf128 {
    #[inline]
    fn bitxor_assign(&mut self, rhs: Self) {
        *self = *self ^ rhs;
    }
}

impl BitAnd for Gf128 {
    type Output = Self;
    #[inline]
    fn bitand(self, rhs: Self) -> Self {
        // SAFETY: SSE2 is part of x86-64.
        Self(unsafe { _mm_and_si128(self.0, rhs.0) })
    }
}

impl Mul for Gf128 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self::reduce(self.partial_products(rhs))
    }
}

impl Default for Gf128 {
    fn default() -> Self {
        Self::ZERO
    }
}

impl PartialEq for Gf128 {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        let difference = (*self ^ *other).0;
        // SAFETY: the crate only compiles with AVX2, hence SSE4.1, enabled.
        unsafe { _mm_testz_si128(difference, difference) == 1 }
    }
}

impl Eq for Gf128 {}

impl std::fmt::Debug for Gf128 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:#034x}", self.to_u128())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Prg;

    #[test]
    fn product_matches_shift_and_add() {
        let mut prg = Prg::new([1; 32]);
        for _ in 0..100 {
            let (a, b) = (prg.gf128(), prg.gf128());
            let (mut shifted, mut sum) = (a.to_u128(), 0);
            for i in 0..128 {
                sum ^= shifted * (b.to_u128() >> i & 1);
                shifted = (shifted << 1) ^ (0x87 * (shifted >> 127));
            }
            assert_eq!(a * b, Gf128::new(sum));
        }
    }

    #[test]
    fn the_other_operations_match_integers() {
        let mut prg = Prg::new([2; 32]);
        for _ in 0..100 {
            let [a, b, c, d] = prg.blocks();
            let (x, y) = (a.to_u128(), b.to_u128());
            assert!(a != b && a != a ^ Gf128::ONE && a != a ^ Gf128::new(1 << 127));
            assert_eq!([a ^ b, a & b].map(Gf128::to_u128), [x ^ y, x & y]);
            assert_eq!(a.to_bytes(), x.to_le_bytes());
            assert_eq!([a.times_bit(false), a.times_bit(true)], [Gf128::ZERO, a]);
            assert_eq!(a * a.inverse(), Gf128::ONE);
            assert_eq!(Gf128::dot(&[a, b], &[c, d]), (a * c) ^ (b * d));
            let shifts = (0..128).filter(|i| y >> i & 1 == 1).map(|i| [x << i, x >> 1 >> (127 - i)]);
            let product = shifts.fold([0; 2], |[low, high], [l, h]| [low ^ l, high ^ h]);
            assert_eq!(a.carryless_mul(b).map(Gf128::to_u128), product);
        }
        assert_eq!(Gf128::ZERO.inverse(), Gf128::ZERO);
        assert_eq!(Gf128::new(u128::MAX).add_words([1, 0, 0, 2]), Gf128::new(!0 >> 31 & !0 << 32));
    }
}
