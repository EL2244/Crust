//! F = K[y]/(y^2 + Xy + 1) = GF(2^128), one element at a time and four at a time.
pub use prover::field::{kinv, kmul, omega};
use std::arch::x86_64::*;
use std::ops::{Add, AddAssign, Mul, MulAssign};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C, align(16))]
pub struct F(pub [u64; 2]);

/// What the sumcheck kernels need of a vector of N elements of F.
pub trait Lanes: Copy + Add<Output = Self> + Mul<Output = Self> {
    const N: usize;
    /// A sum of products, not yet reduced.
    type Wide: Copy;
    fn splat(a: F) -> Self;
    fn load(s: &[F], i: usize) -> Self;
    fn store(self, s: &mut [F], i: usize);
    /// The entries of even and of odd index among s[i..i + 2N].
    fn pairs(s: &[F], i: usize) -> (Self, Self);
    fn sum(self) -> F;
    fn zero() -> Self::Wide;
    fn mac(w: &mut Self::Wide, a: Self, b: Self);
    fn reduce(w: Self::Wide) -> Self;
}

macro_rules! arithmetic {
    ($v:ty, $clmul:ident, $xor:ident, $xor3:ident, $shl:ident, $shr:ident, $bshl:ident, $lo:ident, $hi:ident, $mac:ident, $red:ident) => {
        #[inline(always)]
        unsafe fn $mac(w: &mut [$v; 3], a: $v, b: $v) {
            w[0] = $xor(w[0], $clmul(a, b, 0x00));
            w[1] = $xor3(w[1], $clmul(a, b, 0x01), $clmul(a, b, 0x10), 0x96);
            w[2] = $xor(w[2], $clmul(a, b, 0x11));
        }
        /// y^2 = Xy + 1, and then X^64 = X^4 + X^3 + X + 1.
        #[inline(always)]
        unsafe fn $red(w: [$v; 3]) -> $v {
            let (c0, c1) = ($xor(w[0], w[2]), $xor3(w[1], $shl(w[2], 1), $bshl($shr(w[2], 63), 8), 0x96));
            let (lo, hi) = ($lo(c0, c1), $hi(c0, c1));
            let h = $xor($xor3(hi, $shr(hi, 63), $shr(hi, 61), 0x96), $shr(hi, 60));
            $xor3(lo, h, $xor3($shl(h, 1), $shl(h, 3), $shl(h, 4), 0x96), 0x96)
        }
    };
}
arithmetic!(__m128i, _mm_clmulepi64_si128, _mm_xor_si128, _mm_ternarylogic_epi64, _mm_slli_epi64, _mm_srli_epi64, _mm_bslli_si128, _mm_unpacklo_epi64, _mm_unpackhi_epi64, mac1, red1);
arithmetic!(__m512i, _mm512_clmulepi64_epi128, _mm512_xor_si512, _mm512_ternarylogic_epi64, _mm512_slli_epi64, _mm512_srli_epi64, _mm512_bslli_epi128, _mm512_unpacklo_epi64, _mm512_unpackhi_epi64, mac4, red4);

impl F {
    pub const ZERO: F = F([0, 0]);
    pub const ONE: F = F([1, 0]);
    pub const Y: F = F([0, 1]);
    #[inline(always)] pub fn k(a: u64) -> F { F([a, 0]) }
    #[inline(always)] fn v(self) -> __m128i { unsafe { std::mem::transmute(self) } }
    #[inline(always)] fn of(v: __m128i) -> F { unsafe { std::mem::transmute(v) } }
    #[inline(always)] pub fn mulk(self, a: u64) -> F { unsafe {
        let a = _mm_cvtsi64_si128(a as i64);
        F::of(red1([_mm_clmulepi64_si128(self.v(), a, 0), _mm_clmulepi64_si128(self.v(), a, 1), _mm_setzero_si128()]))
    } }
    #[inline(always)] pub fn sq(self) -> F { unsafe {
        F::of(red1([_mm_clmulepi64_si128(self.v(), self.v(), 0), _mm_setzero_si128(), _mm_clmulepi64_si128(self.v(), self.v(), 0x11)]))
    } }
    pub fn pow(self, e: u128) -> F { (0..128 - e.leading_zeros()).rev().fold(F::ONE, |r, i| if e >> i & 1 == 1 { r.sq() * self } else { r.sq() }) }
    /// Inverse through the norm to K; the conjugate of y is y + X. Zero maps to zero.
    pub fn inv(self) -> F { let c = F([self.0[0] ^ kmul(self.0[1], 2), self.0[1]]); c.mulk(kinv((self * c).0[0])) }
}
impl Add for F { type Output = F; #[inline(always)] fn add(self, o: F) -> F { unsafe { F::of(_mm_xor_si128(self.v(), o.v())) } } }
impl Mul for F { type Output = F; #[inline(always)] fn mul(self, o: F) -> F { let mut w = F::zero(); F::mac(&mut w, self, o); F::reduce(w) } }
impl AddAssign for F { #[inline(always)] fn add_assign(&mut self, o: F) { *self = *self + o } }
impl MulAssign for F { #[inline(always)] fn mul_assign(&mut self, o: F) { *self = *self * o } }
impl std::iter::Sum for F { fn sum<I: Iterator<Item = F>>(i: I) -> F { i.fold(F::ZERO, |a, b| a + b) } }
impl Lanes for F {
    const N: usize = 1;
    type Wide = [__m128i; 3];
    #[inline(always)] fn splat(a: F) -> F { a }
    #[inline(always)] fn load(s: &[F], i: usize) -> F { s[i] }
    #[inline(always)] fn store(self, s: &mut [F], i: usize) { s[i] = self }
    #[inline(always)] fn pairs(s: &[F], i: usize) -> (F, F) { (s[i], s[i + 1]) }
    #[inline(always)] fn sum(self) -> F { self }
    #[inline(always)] fn zero() -> Self::Wide { unsafe { [_mm_setzero_si128(); 3] } }
    #[inline(always)] fn mac(w: &mut Self::Wide, a: F, b: F) { unsafe { mac1(w, a.v(), b.v()) } }
    #[inline(always)] fn reduce(w: Self::Wide) -> F { unsafe { F::of(red1(w)) } }
}

#[derive(Clone, Copy)]
pub struct F4(pub __m512i);
impl F4 {
    /// Lane j is kept if bit j of m is set, and is zero otherwise.
    #[inline(always)] pub fn select(self, m: u64) -> F4 { unsafe { F4(_mm512_maskz_mov_epi64(_pdep_u32(m as u32, 0x55) as u8 * 3, self.0)) } }
    #[inline(always)] pub fn gather(t: &[F], i: [usize; 4]) -> F4 { unsafe {
        F4(_mm512_inserti64x4(_mm512_castsi256_si512(_mm256_set_m128i(t[i[1]].v(), t[i[0]].v())), _mm256_set_m128i(t[i[3]].v(), t[i[2]].v()), 1))
    } }
}
impl Add for F4 { type Output = F4; #[inline(always)] fn add(self, o: F4) -> F4 { unsafe { F4(_mm512_xor_si512(self.0, o.0)) } } }
impl Mul for F4 { type Output = F4; #[inline(always)] fn mul(self, o: F4) -> F4 { let mut w = F4::zero(); F4::mac(&mut w, self, o); F4::reduce(w) } }
impl Lanes for F4 {
    const N: usize = 4;
    type Wide = [__m512i; 3];
    #[inline(always)] fn splat(a: F) -> F4 { unsafe { F4(_mm512_broadcast_i64x2(a.v())) } }
    #[inline(always)] fn load(s: &[F], i: usize) -> F4 { unsafe { F4(_mm512_loadu_si512(s[i..i + 4].as_ptr() as *const _)) } }
    #[inline(always)] fn store(self, s: &mut [F], i: usize) { unsafe { _mm512_storeu_si512(s[i..i + 4].as_mut_ptr() as *mut _, self.0) } }
    #[inline(always)] fn pairs(s: &[F], i: usize) -> (F4, F4) { unsafe {
        let (a, b) = (F4::load(s, i).0, F4::load(s, i + 4).0);
        (F4(_mm512_shuffle_i64x2(a, b, 0x88)), F4(_mm512_shuffle_i64x2(a, b, 0xdd)))
    } }
    #[inline(always)] fn sum(self) -> F { let a: [F; 4] = unsafe { std::mem::transmute(self.0) }; a[0] + a[1] + a[2] + a[3] }
    #[inline(always)] fn zero() -> Self::Wide { unsafe { [_mm512_setzero_si512(); 3] } }
    #[inline(always)] fn mac(w: &mut Self::Wide, a: F4, b: F4) { unsafe { mac4(w, a.0, b.0) } }
    #[inline(always)] fn reduce(w: Self::Wide) -> F4 { unsafe { F4(red4(w)) } }
}

/// Eight products in K.
#[inline(always)]
pub unsafe fn kmul8(a: __m512i, b: __m512i) -> __m512i {
    let (p, q) = (_mm512_clmulepi64_epi128(a, b, 0x00), _mm512_clmulepi64_epi128(a, b, 0x11));
    let (lo, hi) = (_mm512_unpacklo_epi64(p, q), _mm512_unpackhi_epi64(p, q));
    let h = _mm512_ternarylogic_epi64(hi, _mm512_srli_epi64(hi, 61), _mm512_srli_epi64(hi, 60), 0x96);
    _mm512_ternarylogic_epi64(lo, h, _mm512_ternarylogic_epi64(_mm512_slli_epi64(h, 1), _mm512_slli_epi64(h, 3), _mm512_slli_epi64(h, 4), 0x96), 0x96)
}

/// eq(r, z) for all z, with bit b of z against r[b].
pub fn eq_table(r: &[F]) -> Vec<F> {
    let mut t = vec![F::ZERO; 1 << r.len()];
    t[0] = F::ONE;
    for (b, &rb) in r.iter().enumerate() {
        let h = 1 << b;
        if h < 4 { for i in 0..h { let p = t[i] * rb; t[i + h] = p; t[i] += p; } continue; }
        let rb = F4::splat(rb);
        for i in (0..h).step_by(4) { let a = F4::load(&t, i); let p = a * rb; p.store(&mut t, i + h); (a + p).store(&mut t, i); }
    }
    t
}
pub fn eq(r: &[F], x: &[F]) -> F { r.iter().zip(x).fold(F::ONE, |e, (&a, &b)| e * (F::ONE + a + b)) }
pub fn dot(a: &[F], b: &[F]) -> F {
    let n = a.len().min(b.len()); let m = n / 4 * 4; let mut w = F4::zero();
    for i in (0..m).step_by(4) { F4::mac(&mut w, F4::load(a, i), F4::load(b, i)); }
    F4::reduce(w).sum() + (m..n).map(|i| a[i] * b[i]).sum()
}
/// The sum over w of e[w] times row w of t, for rows of 64 entries.
pub fn fold_rows(e: &[F], t: &[F]) -> Vec<F> {
    let mut out = vec![F::ZERO; 64];
    for i in (0..64).step_by(16) {
        let mut w = [F4::zero(); 4];
        for (r, &ew) in t.chunks_exact(64).zip(e) { for j in 0..4 { F4::mac(&mut w[j], F4::splat(ew), F4::load(r, i + 4 * j)); } }
        for j in 0..4 { F4::reduce(w[j]).store(&mut out, i + 4 * j); }
    }
    out
}

/// Tables, one for each byte of the input, of the F2-linear map that sends bit i to image[i].
pub struct ByteTables(Vec<F>);
impl ByteTables {
    pub fn new(image: &[F]) -> Self {
        let mut t = vec![F::ZERO; image.len() * 32];
        for (c, e) in t.chunks_exact_mut(256).zip(image.chunks_exact(8)) {
            for b in 0..8 { let (lo, hi) = c.split_at_mut(1 << b); for (h, l) in hi.iter_mut().zip(lo.iter()) { *h = *l + e[b]; } }
        }
        ByteTables(t)
    }
    #[inline(always)] pub fn byte(&self, v: u8) -> F { self.0[v as usize] }
    /// The image of word number g of the input.
    #[inline(always)] pub fn word(&self, g: usize, w: u64) -> F {
        let t = &self.0[2048 * g..2048 * (g + 1)];
        (0..8).fold(F::ZERO, |a, i| a + t[256 * i + (w >> (8 * i) & 255) as usize])
    }
}
/// Byte i of the result holds bit i of each of eight words.
pub fn transpose(w: [u64; 8]) -> [u8; 64] { unsafe { let v: __m512i = std::mem::transmute(w); std::array::from_fn(|i| _mm512_test_epi64_mask(v, _mm512_set1_epi64(1 << i))) } }
/// The rank over F2 of a list of elements.
pub fn rank_f2(v: &[F]) -> usize {
    let mut pivot = [0u128; 128]; let mut rank = 0;
    for e in v {
        let mut x = e.0[0] as u128 | (e.0[1] as u128) << 64;
        while x != 0 { let t = 127 - x.leading_zeros() as usize; if pivot[t] == 0 { pivot[t] = x; rank += 1; break; } x ^= pivot[t]; }
    }
    rank
}
/// The first element y + a, for a = 0, 1, 2, ..., of order 2^128 - 1.
pub fn generator() -> F {
    const PRIMES: [u128; 9] = [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721];
    assert_eq!(PRIMES.iter().product::<u128>(), u128::MAX);
    (0..).map(|a| F([a, 1])).find(|g| g.pow(u128::MAX) == F::ONE && PRIMES.iter().all(|p| g.pow(u128::MAX / p) != F::ONE)).unwrap()
}
