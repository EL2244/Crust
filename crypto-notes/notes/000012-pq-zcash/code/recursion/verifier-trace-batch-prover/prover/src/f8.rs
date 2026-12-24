//! Eight elements of F at a time, one vector per limb.
use crate::F;
use std::arch::x86_64::*;
pub type V = __m512i;
#[derive(Clone, Copy)]
#[repr(C, align(64))]
pub struct F8(pub [V; 3]);
#[inline(always)] pub fn x2(a: V, b: V) -> V { unsafe { _mm512_xor_si512(a, b) } }
#[inline(always)] pub fn x3(a: V, b: V, c: V) -> V { unsafe { _mm512_ternarylogic_epi64(a, b, c, 0x96) } }
#[inline(always)] pub fn zero() -> V { unsafe { _mm512_setzero_si512() } }
#[inline(always)] pub fn bc(x: u64) -> V { unsafe { _mm512_set1_epi64(x as i64) } }
#[inline(always)] pub fn cl<const I: i32>(a: V, b: V) -> V { unsafe { _mm512_clmulepi64_epi128(a, b, I) } }
/// Reduce the 128-bit products of the even lanes (e) and the odd lanes (o) to eight elements of K.
#[inline(always)] pub fn red(e: V, o: V) -> V { unsafe {
    let (lo, hi) = (_mm512_unpacklo_epi64(e, o), _mm512_unpackhi_epi64(e, o));
    let u = x3(hi, _mm512_srli_epi64(hi, 60), _mm512_srli_epi64(hi, 61)); // bit 63 of hi is zero
    x3(x3(lo, u, _mm512_add_epi64(u, u)), _mm512_slli_epi64(u, 3), _mm512_slli_epi64(u, 4)) } }
#[inline(always)] pub fn kmul8(a: V, b: V) -> V { red(cl::<0>(a, b), cl::<17>(a, b)) }
impl F8 {
    #[inline(always)] pub fn zero() -> F8 { F8([zero(); 3]) }
    #[inline(always)] pub fn splat(a: F) -> F8 { F8([bc(a.0[0]), bc(a.0[1]), bc(a.0[2])]) }
    #[inline(always)] fn words(&self) -> &[[u64; 8]; 3] { unsafe { &*(self as *const F8 as *const [[u64; 8]; 3]) } }
    #[inline(always)] fn words_mut(&mut self) -> &mut [[u64; 8]; 3] { unsafe { &mut *(self as *mut F8 as *mut [[u64; 8]; 3]) } }
    #[inline(always)] pub fn get(&self, i: usize) -> F { let w = self.words(); F([w[0][i], w[1][i], w[2][i]]) }
    #[inline(always)] pub fn set(&mut self, i: usize, a: F) { let w = self.words_mut(); for l in 0..3 { w[l][i] = a.0[l]; } }
    #[inline(always)] pub fn add_at(&mut self, i: usize, a: F) { let w = self.words_mut(); for l in 0..3 { w[l][i] ^= a.0[l]; } }
    pub fn from(a: &[F]) -> F8 { let mut o = F8::zero(); for (i, x) in a.iter().enumerate() { o.set(i, *x); } o }
    #[inline(always)] pub fn add(&self, o: &F8) -> F8 { F8([x2(self.0[0], o.0[0]), x2(self.0[1], o.0[1]), x2(self.0[2], o.0[2])]) }
    #[inline(always)] pub fn wide(&self, o: &F8) -> W8 {
        let ([p, q, r], [x, y, z]) = (self.0, o.0);
        let (pq, pr, qr, xy, xz, yz) = (x2(p, q), x2(p, r), x2(q, r), x2(x, y), x2(x, z), x2(y, z));
        // Karatsuba, with Y^3 = Y + 1 folded in
        macro_rules! half { ($m:expr) => {{ let (p0, p1) = (cl::<$m>(p, x), cl::<$m>(q, y)); let u = x2(p0, cl::<$m>(qr, yz));
            [x3(u, p1, cl::<$m>(r, z)), x2(u, cl::<$m>(pq, xy)), x3(p0, p1, cl::<$m>(pr, xz))] }} }
        W8(half!(0), half!(17)) }
    #[inline(always)] pub fn widek(&self, k: V) -> W8 { let a = &self.0;
        W8([cl::<0>(a[0], k), cl::<0>(a[1], k), cl::<0>(a[2], k)], [cl::<17>(a[0], k), cl::<17>(a[1], k), cl::<17>(a[2], k)]) }
    #[inline(always)] pub fn mul(&self, o: &F8) -> F8 { self.wide(o).red() }
    #[inline(always)] pub fn mulk(&self, k: V) -> F8 { self.widek(k).red() }
    /// self + r (self + o): the fold of a pair
    #[inline(always)] pub fn fold(&self, o: &F8, r: &F8) -> F8 { self.add(&self.add(o).mul(r)) }
    pub fn sum(&self) -> F { (0..8).fold(F::ZERO, |s, i| s + self.get(i)) }
    /// The even and the odd entries of the sixteen in (self, o).
    #[inline(always)] pub fn split(&self, o: &F8) -> (F8, F8) { unsafe {
        let (e, d) = (_mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15));
        let f = |i: V| F8([0, 1, 2].map(|l| _mm512_permutex2var_epi64(self.0[l], i, o.0[l]))); (f(e), f(d)) } }
}
/// Unreduced products, even lanes and odd lanes.
#[derive(Clone, Copy)]
pub struct W8(pub [V; 3], pub [V; 3]);
impl W8 {
    #[inline(always)] pub fn zero() -> W8 { W8([zero(); 3], [zero(); 3]) }
    #[inline(always)] pub fn acc(&mut self, o: &W8) { for l in 0..3 { self.0[l] = x2(self.0[l], o.0[l]); self.1[l] = x2(self.1[l], o.1[l]); } }
    #[inline(always)] pub fn red(&self) -> F8 { F8([red(self.0[0], self.1[0]), red(self.0[1], self.1[1]), red(self.0[2], self.1[2])]) }
}
/// An unreduced sum over all lanes.
#[derive(Clone, Copy)]
pub struct Sum(pub [V; 3]);
impl Sum {
    #[inline(always)] pub fn zero() -> Sum { Sum([zero(); 3]) }
    #[inline(always)] pub fn acc(&mut self, o: &W8) { for l in 0..3 { self.0[l] = x3(self.0[l], o.0[l], o.1[l]); } }
    pub fn get(&self) -> F { let r = W8(self.0, [zero(); 3]).red(); r.get(0) + r.get(2) + r.get(4) + r.get(6) }
}
pub fn pack(a: &[F]) -> Vec<F8> { a.chunks(8).map(F8::from).collect() }
pub fn unpack(a: &[F8]) -> Vec<F> { a.iter().flat_map(|x| (0..8).map(|i| x.get(i))).collect() }
/// s eq(r, x) for x below 8 n, where r has at least three entries
pub fn eq8(r: &[F], s: F, n: usize) -> Vec<F8> {
    let mut t = Vec::with_capacity(n); t.push(F8::from(&crate::eq_table(&r[..3], s)));
    for (b, rb) in r[3..].iter().enumerate() { let (h, rb) = (1usize << b, F8::splat(*rb));
        for i in 0..h.min(n) { let p = t[i].mul(&rb); t[i] = t[i].add(&p); if i + h < n { t.push(p); } } }
    t }
