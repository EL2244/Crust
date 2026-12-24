//! E = F_q[x]/(x^6 - 10), and evaluations in E of members of F_q[Y]/(Y^256 + 1).
use std::ops::{Add, Mul, Neg, Sub};
pub const Q: u32 = 8380417;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct E(pub [u32; 6]);
impl E {
    pub const ZERO: E = E([0; 6]);
    pub const ONE: E = E([1, 0, 0, 0, 0, 0]);
    #[inline(always)] pub fn scale(self, a: u32) -> E { E(self.0.map(|x| (x as u64 * a as u64 % Q as u64) as u32)) }
    /// Inverse as the power q^6 - 2. Only the tests need it.
    pub fn inv(self) -> E {
        let pow = |a: E, e: u64| (0..24).rev().fold(E::ONE, |r, i| if e >> i & 1 == 1 { r * r * a } else { r * r });
        let q = Q as u64; // q^6 - 2 has the digits q - 1, ..., q - 1, q - 2 in base q
        let top = (0..5).fold(E::ONE, |r, _| pow(r, q) * pow(self, q - 1));
        pow(top, q) * pow(self, q - 2)
    }
}
impl Add for E { type Output = E; #[inline(always)] fn add(self, o: E) -> E { E(std::array::from_fn(|i| { let s = self.0[i] + o.0[i]; s.min(s.wrapping_sub(Q)) })) } }
impl Neg for E { type Output = E; #[inline(always)] fn neg(self) -> E { E::ZERO - self } }
impl Sub for E { type Output = E; #[inline(always)] fn sub(self, o: E) -> E { E(std::array::from_fn(|i| { let s = self.0[i].wrapping_sub(o.0[i]); s.min(s.wrapping_add(Q)) })) } }
impl Mul for E { type Output = E; #[inline] fn mul(self, o: E) -> E {
    let mut c = [0u64; 12];
    for i in 0..6 { for j in 0..6 { c[i + j] += self.0[i] as u64 * o.0[j] as u64; } }
    E(std::array::from_fn(|i| ((c[i] + 10 * c[i + 6]) % Q as u64) as u32))
} }
impl std::iter::Sum for E { fn sum<I: Iterator<Item = E>>(i: I) -> E { i.fold(E::ZERO, |a, b| a + b) } }

pub fn powers(r: E, n: usize) -> Vec<E> { std::iter::successors(Some(E::ONE), |p| Some(*p * r)).take(n).collect() }
pub fn eq_table(r: &[E]) -> Vec<E> {
    let mut t = vec![E::ONE];
    for &rb in r { let hi: Vec<E> = t.iter().map(|&a| a * rb).collect(); for (a, &h) in t.iter_mut().zip(&hi) { *a = *a - h; } t.extend(hi); }
    t
}
/// (Y^v p mod Y^256 + 1)(r) for v < 256. Multiplying by Y carries the top coefficient past Y^256 = -1.
pub fn shifts(p: &[E], r: E) -> Vec<E> {
    let wrap = (0..8).fold(r, |a, _| a * a) + E::ONE;
    let mut out = vec![p.iter().rev().fold(E::ZERO, |a, &c| a * r + c)];
    for v in 0..255 { out.push(out[v] * r - p[255 - v] * wrap); }
    out
}
/// Two elements in five words, at 23 bits for each coordinate.
pub fn pack(e: &[E; 2]) -> [u64; 5] {
    let mut w = [0; 5];
    for (n, &c) in e[0].0.iter().chain(&e[1].0).enumerate() {
        let (i, s) = (23 * n / 64, 23 * n % 64);
        w[i] |= (c as u64) << s;
        if s > 41 { w[i + 1] |= c as u64 >> (64 - s); }
    }
    w
}
/// The inverse of pack, which refuses unreduced coordinates and spare bits that are set.
pub fn unpack(w: &[u64]) -> Option<[E; 2]> {
    let c = |n: usize| { let (i, s) = (23 * n / 64, 23 * n % 64); ((w[i] as u128 | (w[(i + 1).min(4)] as u128) << 64) >> s) as u32 & 0x7fffff };
    let e = [E(std::array::from_fn(c)), E(std::array::from_fn(|n| c(n + 6)))];
    (e.iter().all(|x| x.0.iter().all(|&c| c < Q)) && pack(&e) == w).then_some(e)
}
