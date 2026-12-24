//! Multiply-accumulate in the field E, with sums kept in vector registers from load to store.
//! E is the field E_4 of aggregate-proof-system.md, section 1: K[Y]/(Y^4 + Y^3 + (X + 1) Y + 1).
//! The parent module builds this file only on x86_64 with AVX2 and PCLMULQDQ enabled.
#![allow(unsafe_code, reason = "vector instructions")]
use super::E;
use core::arch::x86_64::*;

/// An unreduced sum of products in E.
///
/// Word l of the sum is `plain[l]` + X `shifted[l]`, each a polynomial of degree at most 126 over GF(2).
/// One vector holds words 0 and 2, and the other holds words 1 and 3.
#[derive(Clone, Copy)]
pub struct Acc {
    plain: [__m256i; 2],
    shifted: [__m256i; 2],
}
impl Default for Acc {
    #[inline(always)]
    fn default() -> Self {
        // SAFETY: the intrinsic only sets a register, and the build enables AVX2.
        let zero = unsafe { _mm256_setzero_si256() };
        Self { plain: [zero; 2], shifted: [zero; 2] }
    }
}
/// Two words of K, or one product of two words before reduction.
type H = __m128i;
/// Splits an element into its words 0 and 1 and its words 2 and 3, the coefficients of 1, Y and Y^2, Y^3.
#[inline(always)]
fn halves(a: E) -> [H; 2] {
    // SAFETY: both types are 32 bytes, and every bit pattern is valid for each.
    unsafe { core::mem::transmute::<[u64; 4], [H; 2]>(a.0) }
}
/// The sum of two vectors in GF(2).
#[inline(always)]
fn xor(a: H, b: H) -> H {
    // SAFETY: the intrinsic acts on registers alone, and the build enables SSE2.
    unsafe { _mm_xor_si128(a, b) }
}
/// The carry-less product of a word of a and a word of b: bit 0 of W picks a's word, and bit 4 picks b's.
#[inline(always)]
fn clmul<const W: i32>(a: H, b: H) -> H {
    // SAFETY: the intrinsic acts on registers alone, and the build enables PCLMULQDQ.
    unsafe { _mm_clmulepi64_si128::<W>(a, b) }
}
/// The three coefficients of the product of two polynomials of degree 1 in Y, unreduced.
#[inline(always)]
fn linear(a: H, b: H) -> [H; 3] {
    [clmul::<0x00>(a, b), xor(clmul::<0x01>(a, b), clmul::<0x10>(a, b)), clmul::<0x11>(a, b)]
}
impl Acc {
    /// Adds the plain parts of words 0 to 3, and, if given, the shifted parts of words 1 to 3.
    #[inline(always)]
    fn add(&mut self, plain: [H; 4], shifted: Option<[H; 3]>) {
        // SAFETY: the intrinsics act on registers alone, and the build enables AVX2.
        unsafe {
            let add = |sum: &mut __m256i, low: H, high: H| {
                *sum = _mm256_xor_si256(*sum, _mm256_set_m128i(high, low))
            };
            add(&mut self.plain[0], plain[0], plain[2]);
            add(&mut self.plain[1], plain[1], plain[3]);
            if let Some([s1, s2, s3]) = shifted {
                add(&mut self.shifted[0], _mm_setzero_si128(), s2);
                add(&mut self.shifted[1], s1, s3)
            }
        }
    }
    /// Adds a b, by Karatsuba's method on the halves: twelve products in K and no shuffle of words.
    #[inline(always)]
    pub fn add_prod(&mut self, a: E, b: E) {
        let ([a0, a1], [b0, b1]) = (halves(a), halves(b));
        let (l, h, m) = (linear(a0, b0), linear(a1, b1), linear(xor(a0, a1), xor(b0, b1)));
        // c4 is the coefficient of Y^4, and h[1] and h[2] are those of Y^5 and Y^6.
        // Y^4 = Y^3 + (X + 1) Y + 1 folds them down; the parts times X go to the shifted sum.
        let (e, t) = (xor(l[2], h[0]), xor(h[1], h[2]));
        let c4 = xor(xor(m[2], h[2]), e);
        let u = xor(c4, t);
        let plain =
            [xor(l[0], u), xor(l[1], c4), xor(xor(e, m[0]), xor(l[0], h[1])), xor(xor(m[1], l[1]), c4)];
        self.add(plain, Some([u, t, h[2]]))
    }
    /// Adds a k for k in K.
    #[inline(always)]
    pub fn add_prod_k(&mut self, a: E, k: u64) {
        let ([a0, a1], [k, _]) = (halves(a), halves(E::from_k(k)));
        self.add(
            [clmul::<0x00>(a0, k), clmul::<0x01>(a0, k), clmul::<0x00>(a1, k), clmul::<0x01>(a1, k)],
            None,
        )
    }
    /// Adds a^2.
    #[inline(always)]
    pub fn add_square(&mut self, a: E) {
        let [a0, a1] = halves(a);
        let (c, d) = (clmul::<0x00>(a1, a1), clmul::<0x11>(a1, a1));
        let u = xor(c, d);
        self.add([xor(clmul::<0x00>(a0, a0), u), c, clmul::<0x11>(a0, a0), c], Some([u, d, d]))
    }
    /// Reduces the sum to an element of E.
    #[inline(always)]
    pub fn reduce(self) -> E {
        let ([p0, p1], [s0, s1]) = (self.plain, self.shifted);
        // SAFETY: the intrinsics act on registers alone, and the build enables AVX2.
        // The last step changes the type between two 32-byte forms, for which every bit pattern is valid.
        unsafe {
            // low and high gather bits 0 to 63 and 64 to 127 of words 0 to 3 in order.
            // The shifted parts have degree at most 126, so their product by X still fits in 128 bits.
            let (low, high) = (_mm256_unpacklo_epi64(s0, s1), _mm256_unpackhi_epi64(s0, s1));
            let carried = _mm256_or_si256(_mm256_slli_epi64::<1>(high), _mm256_srli_epi64::<63>(low));
            let low = _mm256_xor_si256(_mm256_unpacklo_epi64(p0, p1), _mm256_slli_epi64::<1>(low));
            let high = _mm256_xor_si256(_mm256_unpackhi_epi64(p0, p1), carried);
            // Modulo X^64 + X^4 + X^3 + X + 1, X^64 is (1 + X)(1 + X^3).
            // t adds to high the bits that this product pushes past bit 63; they lie below bit 4, so one pass suffices.
            let t = _mm256_xor_si256(_mm256_srli_epi64::<60>(high), _mm256_srli_epi64::<61>(high));
            let t = _mm256_xor_si256(_mm256_xor_si256(high, _mm256_srli_epi64::<63>(high)), t);
            let v = _mm256_xor_si256(t, _mm256_slli_epi64::<1>(t));
            let out = _mm256_xor_si256(_mm256_xor_si256(low, v), _mm256_slli_epi64::<3>(v));
            E(core::mem::transmute::<__m256i, [u64; 4]>(out))
        }
    }
}
