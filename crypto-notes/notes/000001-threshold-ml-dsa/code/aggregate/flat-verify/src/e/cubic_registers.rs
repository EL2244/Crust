//! Products in the field `E` of three words, K[Y]/(Y^3 + Y + 1), kept in vector registers from load to store.
//! This field serves the registered form at category 1 (moraine-flat.md, section 2).
//! The kernels need AVX2 and PCLMULQDQ.
#![allow(unsafe_code, reason = "vector instructions")]
use super::E;
use core::arch::x86_64::*;

type H = __m128i;
/// A sum of products in `E`, not yet reduced modulo the polynomial of K.
/// Each of its three words holds a product of degree at most 126.
#[derive(Clone, Copy)]
pub struct Acc([H; 3]);
impl Default for Acc {
    #[inline(always)]
    fn default() -> Self {
        // SAFETY: the intrinsic acts on registers alone, and the build enables the instructions it needs.
        Self([unsafe { _mm_setzero_si128() }; 3])
    }
}
/// Puts words 0 and 1 of `a` in one vector, and word 2 in the low half of another.
#[inline(always)]
fn halves(a: E) -> [H; 2] {
    // SAFETY: the intrinsics act on registers alone, and the build enables the instructions they need.
    unsafe { [_mm_set_epi64x(a.0[1] as i64, a.0[0] as i64), _mm_cvtsi64_si128(a.0[2] as i64)] }
}
/// Adds two vectors, which in characteristic 2 is their XOR.
#[inline(always)]
fn xor(a: H, b: H) -> H {
    // SAFETY: the intrinsic acts on registers alone, and the build enables the instructions it needs.
    unsafe { _mm_xor_si128(a, b) }
}
/// Multiplies a word of `a` by a word of `b` without carries.
/// Bit 0 of `W` picks the word of `a`, and bit 4 picks the word of `b`.
#[inline(always)]
fn clmul<const W: i32>(a: H, b: H) -> H {
    // SAFETY: the intrinsic acts on registers alone, and the build enables PCLMULQDQ.
    unsafe { _mm_clmulepi64_si128::<W>(a, b) }
}
impl Acc {
    /// Adds three unreduced words, one for each power of `Y`.
    #[inline(always)]
    fn add(&mut self, p: [H; 3]) {
        let s = self.0;
        self.0 = [xor(s[0], p[0]), xor(s[1], p[1]), xor(s[2], p[2])]
    }
    /// Adds the product `a b`, with nine products in K and no exchange of words between lanes.
    #[inline(always)]
    pub fn add_prod(&mut self, a: E, b: E) {
        let ([a, a2], [b, b2]) = (halves(a), halves(b));
        // c1 to c4 are the coefficients of Y to Y^4, less a0 b0 and a1 b1.
        let c1 = xor(clmul::<0x01>(a, b), clmul::<0x10>(a, b));
        let c2 = xor(clmul::<0x00>(a, b2), clmul::<0x00>(a2, b));
        let c3 = xor(clmul::<0x01>(a, b2), clmul::<0x10>(a2, b));
        let c4 = clmul::<0x00>(a2, b2);
        // Y^3 = Y + 1 and Y^4 = Y^2 + Y fold c3 and c4 into the three lower powers.
        self.add([xor(clmul::<0x00>(a, b), c3), xor(xor(c1, c3), c4), xor(xor(clmul::<0x11>(a, b), c2), c4)])
    }
    /// Adds the product `a k` for `k` in K.
    #[inline(always)]
    pub fn add_prod_k(&mut self, a: E, k: u64) {
        let ([a, a2], [k, _]) = (halves(a), halves(E::from_k(k)));
        self.add([clmul::<0x00>(a, k), clmul::<0x01>(a, k), clmul::<0x00>(a2, k)])
    }
    /// Adds the square `a^2`.
    #[inline(always)]
    pub fn add_square(&mut self, a: E) {
        let [a, a2] = halves(a);
        // The square is a0^2 + a2^2 Y + (a1^2 + a2^2) Y^2, since Y^4 = Y^2 + Y.
        let c = clmul::<0x00>(a2, a2);
        self.add([clmul::<0x00>(a, a), c, xor(clmul::<0x11>(a, a), c)])
    }
    /// Reduces each of the three words modulo X^64 + X^4 + X^3 + X + 1 and returns the sum as an element of `E`.
    #[inline(always)]
    pub fn reduce(self) -> E {
        let [p0, p1, p2] = self.0;
        // SAFETY: the intrinsics act on registers alone, and the build enables AVX2. The transmute changes
        // the type of 32 bytes between two plain integer types of one size.
        unsafe {
            // low holds the words' low halves in lanes 0 to 2, and high their high halves.
            let (even, odd) = (_mm256_set_m128i(p2, p0), _mm256_zextsi128_si256(p1));
            let (low, high) = (_mm256_unpacklo_epi64(even, odd), _mm256_unpackhi_epi64(even, odd));
            // X^64 maps to (1 + X)(1 + X^3). t adds to high the bits that this image pushes past bit 63.
            // Those bits fill at most four places, so one more pass cannot overflow.
            let t = _mm256_xor_si256(_mm256_srli_epi64::<60>(high), _mm256_srli_epi64::<61>(high));
            let t = _mm256_xor_si256(_mm256_xor_si256(high, _mm256_srli_epi64::<63>(high)), t);
            let v = _mm256_xor_si256(t, _mm256_slli_epi64::<1>(t));
            let out = _mm256_xor_si256(_mm256_xor_si256(low, v), _mm256_slli_epi64::<3>(v));
            let [a, b, c, _] = core::mem::transmute::<__m256i, [u64; 4]>(out);
            E([a, b, c])
        }
    }
}
