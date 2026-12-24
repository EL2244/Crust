//! K = GF(2^64) = F2[X]/(X^64+X^4+X^3+X+1) as u64;  F = K[y]/(y^3+y+1) = GF(2^192), or K[y]/(y^5+y^2+1) = GF(2^320) with feature p2.
use std::arch::x86_64::*;
use std::ops::{Add, AddAssign, Mul};
use std::sync::OnceLock;

#[inline(always)]
unsafe fn red2(lo: __m128i, hi: __m128i) -> __m128i {
    // products have degree <= 126, so bit 63 of hi is zero
    let h = _mm_ternarylogic_epi64(hi, _mm_srli_epi64(hi, 61), _mm_srli_epi64(hi, 60), 0x96);
    let u = _mm_ternarylogic_epi64(_mm_slli_epi64(h, 1), _mm_slli_epi64(h, 3), _mm_slli_epi64(h, 4), 0x96);
    _mm_ternarylogic_epi64(lo, h, u, 0x96)
}
#[inline(always)]
pub fn kred(p: __m128i) -> u64 { unsafe { _mm_cvtsi128_si64(red2(p, _mm_unpackhi_epi64(p, p))) as u64 } }
#[inline(always)]
pub fn kwide(a: u64, b: u64) -> __m128i { unsafe { _mm_clmulepi64_si128(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64), 0) } }
#[inline(always)]
pub fn kmul(a: u64, b: u64) -> u64 { kred(kwide(a, b)) }
pub fn kinv(a: u64) -> u64 { let mut r = 1; let mut s = a; for _ in 1..64 { s = kmul(s, s); r = kmul(r, s); } r }

/// extension degree: y^3+y+1 (P1) or y^5+y^2+1 (P2)
pub const D: usize = if cfg!(feature = "p2") { 5 } else { 3 };
const YT: usize = if D == 5 { 2 } else { 1 };
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C)]
pub struct F(pub [u64; D]);
/// Unreduced accumulator for sums of products.
#[derive(Clone, Copy)]
pub struct Wide(pub [__m128i; D]);
unsafe impl Send for Wide {}
impl Wide {
    #[inline(always)] pub fn zero() -> Self { unsafe { Wide([_mm_setzero_si128(); D]) } }
    #[inline(always)] pub fn acc(&mut self, o: Wide) { unsafe { for i in 0..D { self.0[i] = _mm_xor_si128(self.0[i], o.0[i]); } } }
    #[inline(always)] pub fn red(self) -> F { unsafe { let mut o = F::ZERO; let s = self.0;
        for i in 0..D / 2 { _mm_storeu_si128(o.0.as_mut_ptr().add(2 * i) as *mut __m128i, red2(_mm_unpacklo_epi64(s[2 * i], s[2 * i + 1]), _mm_unpackhi_epi64(s[2 * i], s[2 * i + 1]))); }
        _mm_storel_epi64(o.0.as_mut_ptr().add(D - 1) as *mut __m128i, red2(s[D - 1], _mm_unpackhi_epi64(s[D - 1], s[D - 1]))); o } }
}
impl F {
    pub const ZERO: F = F([0; D]);
    pub const ONE: F = F::y(0);
    pub const fn y(i: usize) -> F { let mut o = [0; D]; o[i] = 1; F(o) }
    #[inline(always)] pub fn k(a: u64) -> F { let mut o = [0; D]; o[0] = a; F(o) }
    #[inline(always)] pub fn from(c: &[u64]) -> F { F(c[..D].try_into().unwrap()) }
    #[inline(always)] pub fn is_zero(&self) -> bool { self.0 == [0; D] }
    #[inline(always)] pub fn muly(&self) -> F { let mut o = [0; D]; for i in 0..D { o[(i + 1) % D] = self.0[i]; } o[YT] ^= o[0]; F(o) }
    #[cfg(not(feature = "p2"))]
    #[inline(always)] pub fn wide(&self, o: &F) -> Wide { unsafe {
        let a = _mm_loadu_si128(self.0.as_ptr() as *const __m128i); let b = _mm_loadu_si128(o.0.as_ptr() as *const __m128i);
        let a2 = _mm_set1_epi64x(self.0[2] as i64); let b2 = _mm_set1_epi64x(o.0[2] as i64);
        let p0 = _mm_clmulepi64_si128(a, b, 0x00); let p1 = _mm_clmulepi64_si128(a, b, 0x11); let p2 = _mm_clmulepi64_si128(a2, b2, 0x00);
        let c1 = _mm_xor_si128(_mm_clmulepi64_si128(a, b, 0x01), _mm_clmulepi64_si128(a, b, 0x10));
        let ax = _mm_xor_si128(a, a2); let bx = _mm_xor_si128(b, b2);
        let q02 = _mm_clmulepi64_si128(ax, bx, 0x00); let q12 = _mm_clmulepi64_si128(ax, bx, 0x11);
        let s = _mm_xor_si128(q12, p1);
        Wide([_mm_ternarylogic_epi64(p0, s, p2, 0x96), _mm_xor_si128(c1, s), _mm_ternarylogic_epi64(q02, p0, p1, 0x96)])
    } }
    #[cfg(feature = "p2")]
    #[inline(always)] pub fn wide(&self, o: &F) -> Wide { unsafe {
        let l = |f: &F| -> [__m128i; 5] { let p = f.0.as_ptr(); let (u, v, w) = (_mm_loadu_si128(p as _), _mm_loadu_si128(p.add(2) as _), _mm_set1_epi64x(f.0[4] as i64)); [u, _mm_alignr_epi8(v, u, 8), v, _mm_alignr_epi8(w, v, 8), w] };
        let (a, b) = (l(self), l(o)); let x = |u, v| _mm_xor_si128(u, v); let t = |u, v, w| _mm_ternarylogic_epi64(u, v, w, 0x96);
        let lo = |u, v| _mm_clmulepi64_si128(u, v, 0); let hi = |u, v| _mm_clmulepi64_si128(u, v, 0x11); let s = |i: usize, j: usize| (x(a[i], a[j]), x(b[i], b[j]));
        let (p0, p1, p2, p3, p4) = (lo(a[0], b[0]), hi(a[0], b[0]), lo(a[2], b[2]), hi(a[2], b[2]), lo(a[4], b[4]));
        let u = s(0, 1); let (q01, q12) = (lo(u.0, u.1), hi(u.0, u.1)); let u = s(0, 2); let (q02, q13) = (lo(u.0, u.1), hi(u.0, u.1));
        let u = s(0, 3); let (q03, q14) = (lo(u.0, u.1), hi(u.0, u.1)); let u = s(2, 3); let (q23, q34) = (lo(u.0, u.1), hi(u.0, u.1));
        let u = s(1, 3); let q24 = hi(u.0, u.1); let u = s(0, 4); let q04 = lo(u.0, u.1);
        let (s01, s34) = (x(p0, p1), x(p3, p4));
        let c1 = x(q01, s01); let c2 = t(q02, s01, p2); let c3 = t(t(q03, q12, s01), p2, p3); let c4 = t(t(q04, q13, s01), p2, s34);
        let c58 = t(t(q14, q23, p1), p2, p3); let c6 = t(q24, p2, s34); let c7 = x(q34, s34); // c58 = c5 + c8
        Wide([x(p0, c58), x(c1, c6), t(c2, c58, c7), t(c3, c6, p4), x(c4, c7)])
    } }
    #[inline(always)] pub fn widek(&self, k: u64) -> Wide { unsafe { let k = _mm_cvtsi64_si128(k as i64); let mut o = Wide::zero();
        for i in 0..D / 2 { let a = _mm_loadu_si128(self.0.as_ptr().add(2 * i) as *const __m128i); o.0[2 * i] = _mm_clmulepi64_si128(a, k, 0); o.0[2 * i + 1] = _mm_clmulepi64_si128(a, k, 1); }
        o.0[D - 1] = _mm_clmulepi64_si128(_mm_loadl_epi64(self.0.as_ptr().add(D - 1) as *const __m128i), k, 0); o } }
    #[inline(always)] pub fn mulk(&self, k: u64) -> F { self.widek(k).red() }
    #[inline(always)] pub fn sq(&self) -> F { unsafe { let mut c = [_mm_setzero_si128(); 2 * D - 1]; for i in 0..D { c[2 * i] = kwide(self.0[i], self.0[i]); }
        for i in (D..2 * D - 1).rev() { c[i - D] = _mm_xor_si128(c[i - D], c[i]); c[i - D + YT] = _mm_xor_si128(c[i - D + YT], c[i]); }
        Wide(std::array::from_fn(|i| c[i])).red() } }
    pub fn frob(&self, n: usize) -> F { let mut r = *self; for _ in 0..n { r = r.sq(); } r }
    /// Inverse (0 maps to 0), through the norm to K; y -> y^2 generates the Galois group over K.
    pub fn inv(&self) -> F { let c = |a: F| { let mut o = F::ZERO; for i in (0..D).rev() { o = o.muly().muly(); o.0[0] ^= a.0[i]; } o };
        let mut a = c(*self); let mut t = a; for _ in 2..D { a = c(a); t = t * a; } t.mulk(kinv((*self * t).0[0])) }
}
impl Add for F { type Output = F; #[inline(always)] fn add(self, o: F) -> F { F(std::array::from_fn(|i| self.0[i] ^ o.0[i])) } }
impl AddAssign for F { #[inline(always)] fn add_assign(&mut self, o: F) { *self = *self + o; } }
impl Mul for F { type Output = F; #[inline(always)] fn mul(self, o: F) -> F { self.wide(&o).red() } }

/// eq(r, x) for all x, bit b of x against r[b], scaled by s.
pub fn eq_table(r: &[F], s: F) -> Vec<F> {
    let mut t = vec![F::ZERO; 1 << r.len()]; t[0] = s;
    for (b, rb) in r.iter().enumerate() { let h = 1 << b; for i in 0..h { let p = t[i] * *rb; t[i + h] = p; t[i] += p; } }
    t
}
/// Cantor basis of K: b_0 = 1, b_i^2 + b_i = b_{i-1}.
pub fn cantor() -> &'static [u64; 64] {
    static C: OnceLock<[u64; 64]> = OnceLock::new();
    C.get_or_init(|| {
        let mut piv: Vec<(u64, u64)> = vec![];
        for i in 0..64 { let mut v = kmul(1 << i, 1 << i) ^ (1 << i); let mut p = 1u64 << i;
            for &(w, q) in &piv { if v ^ w < v { v ^= w; p ^= q; } }
            if v != 0 { piv.push((v, p)); piv.sort_by(|a, b| b.0.cmp(&a.0)); } }
        let mut c = [1u64; 64];
        for i in 1..64 { let mut v = c[i - 1]; let mut p = 0;
            for &(w, q) in &piv { if v ^ w < v { v ^= w; p ^= q; } }
            assert_eq!(v, 0); c[i] = p & !1; assert_eq!(kmul(c[i], c[i]) ^ c[i], c[i - 1]); }
        c })
}
pub fn omega(mut x: u64) -> u64 { let c = cantor(); let mut r = 0; while x != 0 { r ^= c[x.trailing_zeros() as usize]; x &= x - 1; } r }
/// moore()[j][i] = (X^i)^(2^-j)
pub fn moore() -> &'static Vec<[u64; 64]> {
    static C: OnceLock<Vec<[u64; 64]>> = OnceLock::new();
    C.get_or_init(|| { let mut m = vec![[0u64; 64]; 64];
        for i in 0..64 { let mut v = 1u64 << i; for s in 0..64 { m[(64 - s) % 64][i] = v; v = kmul(v, v); } } m })
}
/// Byte tables for the F2-linear map sending input bit i to img[i].
pub const DP: usize = D.next_power_of_two();
#[derive(Clone, Copy)] #[cfg_attr(feature = "p2", repr(align(64)))] #[cfg_attr(not(feature = "p2"), repr(align(32)))] pub struct Pad(pub [u64; DP]);
impl Pad { #[inline(always)] pub fn of(f: F) -> Pad { Pad(std::array::from_fn(|i| if i < D { f.0[i] } else { 0 })) }
    #[inline(always)] pub fn x(&mut self, o: &Pad) { for i in 0..DP { self.0[i] ^= o.0[i]; } } }
pub struct LinMap(pub Vec<Pad>);
impl LinMap {
    pub fn new(img: &[F]) -> Self { let mut t = vec![Pad([0; DP]); img.len() / 8 * 256];
        for g in 0..img.len() / 8 { for v in 1..256usize { let mut p = t[g * 256 + (v & (v - 1))]; p.x(&Pad::of(img[g * 8 + v.trailing_zeros() as usize])); t[g * 256 + v] = p; } }
        LinMap(t) }
    #[cfg(not(feature = "p2"))]
    #[inline(always)] pub fn word(&self, g: usize, w: u64) -> F { unsafe { let p = self.0.as_ptr().add(g * 2048);
        let l = |i: usize| _mm256_loadu_si256(p.add(i * 256 + ((w >> (8 * i)) & 255) as usize) as *const _); let t = |a, b, c| _mm256_ternarylogic_epi64(a, b, c, 0x96);
        let r: [u64; 4] = std::mem::transmute(_mm256_xor_si256(t(l(3), l(4), l(5)), t(t(l(0), l(1), l(2)), l(6), l(7)))); F::from(&r) } }
    #[cfg(feature = "p2")]
    #[inline(always)] pub fn word(&self, g: usize, w: u64) -> F { unsafe { let p = self.0.as_ptr().add(g * 2048);
        let l = |i: usize| _mm512_loadu_si512(p.add(i * 256 + ((w >> (8 * i)) & 255) as usize) as *const _); let t = |a, b, c| _mm512_ternarylogic_epi64(a, b, c, 0x96);
        let r: [u64; 8] = std::mem::transmute(_mm512_xor_si512(t(l(3), l(4), l(5)), t(t(l(0), l(1), l(2)), l(6), l(7)))); F::from(&r) } }
}
/// Rank over F2 of a list of elements of F.
pub fn rank_f2(v: &[F]) -> usize {
    let mut piv = [F::ZERO; 64 * D]; let mut r = 0;
    for e in v { let mut x = *e;
        while let Some(i) = (0..D).rev().find(|&i| x.0[i] != 0) { let t = 64 * i + 63 - x.0[i].leading_zeros() as usize; if piv[t].is_zero() { piv[t] = x; r += 1; break; } x += piv[t]; }
        if r == 64 * D { break; } }
    r
}
/// In-place 64x64 bit transpose in each of 8 lanes: out[i] bit j = in[j] bit i.
#[inline]
pub unsafe fn transpose64(a: &mut [__m512i; 64]) {
    macro_rules! st { ($s:expr, $m:expr) => { let m = _mm512_set1_epi64($m as u64 as i64);
        let mut k = 0; while k < 64 { for i in k..k + $s { let (x, y) = (a[i], a[i + $s]);
            a[i] = _mm512_ternarylogic_epi64(m, x, _mm512_slli_epi64(y, $s), 0xca);
            a[i + $s] = _mm512_ternarylogic_epi64(m, _mm512_srli_epi64(x, $s), y, 0xca); } k += 2 * $s; } } }
    st!(32, 0x00000000ffffffffu64); st!(16, 0x0000ffff0000ffffu64); st!(8, 0x00ff00ff00ff00ffu64);
    st!(4, 0x0f0f0f0f0f0f0f0fu64); st!(2, 0x3333333333333333u64); st!(1, 0x5555555555555555u64);
}
