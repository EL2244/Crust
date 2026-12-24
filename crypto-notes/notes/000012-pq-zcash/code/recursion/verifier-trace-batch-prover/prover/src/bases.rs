//! The subfields G = GF(2^8) and H = GF(2^16) of K, the embedding of Lemma 1, and polynomials in the basis chi.
use crate::*;
use std::sync::OnceLock;
/// The constants of Lemma 1, in the field of AES.
pub const V_AES: [u8; 4] = [0x02, 0x10, 0x4d, 0x5e];
pub const LAMBDA_AES: [u8; 4] = [0x93, 0x8a, 0xda, 0x7e];
pub struct Bases {
    /// beta[k + 8 j] = g^k omega_256^j, where g is a root of the AES polynomial. So the two bytes of a symbol are its coordinates over G.
    pub beta: [u64; 16], pub delta: [u64; 16], pub v: [u64; 4], pub lambda: [u64; 4],
    /// the coordinates of omega_x in the basis beta, for x = 2^i
    cantor: [u16; 16],
}
pub fn ksq(a: u64, n: usize) -> u64 { (0..n).fold(a, |x, _| kmul(x, x)) }
pub fn trace(a: u64, n: usize) -> u64 { (0..n).fold(0, |s, j| s ^ ksq(a, j)) }
pub fn span(b: &[u64], x: usize) -> u64 { b.iter().enumerate().fold(0, |s, (i, e)| if x >> i & 1 == 1 { s ^ e } else { s }) }
pub fn bases() -> &'static Bases { static B: OnceLock<Bases> = OnceLock::new(); B.get_or_init(|| {
    let pw = |a: u64, n: usize| (0..n).fold(1, |x, _| kmul(x, a));
    let g = (2..256).map(omega).find(|&a| pw(a, 8) ^ pw(a, 4) ^ pw(a, 3) ^ a ^ 1 == 0).unwrap();
    let beta: [u64; 16] = std::array::from_fn(|i| kmul(pw(g, i & 7), if i < 8 { 1 } else { omega(256) }));
    // the dual basis, by inverting the matrix of traces
    let mut m: Vec<u32> = (0..16).map(|i| (0..16).fold(1 << (16 + i), |s, j| s | (trace(kmul(beta[i], beta[j]), 16) as u32) << j)).collect();
    for c in 0..16 { let p = (c..16).find(|&r| m[r] >> c & 1 == 1).unwrap(); m.swap(c, p); for r in 0..16 { if r != c && m[r] >> c & 1 == 1 { m[r] ^= m[c]; } } }
    let delta: [u64; 16] = std::array::from_fn(|i| span(&beta, m[i] as usize >> 16));
    let co = |x: u64| (0..16).fold(0u16, |s, b| s | (trace(kmul(x, delta[b]), 16) as u16) << b);
    Bases { beta, delta, v: V_AES.map(|a| span(&beta, a as usize)), lambda: LAMBDA_AES.map(|a| span(&beta, a as usize)), cantor: std::array::from_fn(|i| co(omega(1 << i))) } }) }
/// omega_x in the basis beta
pub fn omega_h(x: usize) -> u16 { let c = &bases().cantor; (0..16).fold(0, |s, i| if x >> i & 1 == 1 { s ^ c[i] } else { s }) }
pub fn gmul(mut a: u8, mut b: u8) -> u8 { let mut r = 0; while b != 0 { if b & 1 == 1 { r ^= a; } b >>= 1; a = a << 1 ^ if a >> 7 == 1 { 0x1b } else { 0 }; } r }
/// The 8 x 8 matrix over F2, in the form that the affine instruction takes, that sends input bit k to im[k].
pub fn mat(im: [u8; 8]) -> u64 { let mut m = 0; for i in 0..8 { for k in 0..8 { m |= ((im[k] >> i & 1) as u64) << (8 * (7 - i) + k); } } m }

pub fn eq1(a: F, b: F) -> F { F::ONE + a + b }
pub fn eq_pt(a: &[F], b: &[F]) -> F { a.iter().zip(b).fold(F::ONE, |s, (x, y)| s * eq1(*x, *y)) }
pub fn squares(a: F, n: usize) -> Vec<F> { let mut o = vec![a]; for i in 1..n { o.push(o[i - 1].sq()); } o }
pub fn powers(a: F, n: usize) -> Vec<F> { let mut o = vec![F::ONE]; for i in 1..n { o.push(o[i - 1] * a); } o }
pub fn dot(a: &[F], b: &[F]) -> F { let mut s = Wide::zero(); for (x, y) in a.iter().zip(b) { s.acc(x.wide(y)); } s.red() }
/// s_0(z), ..., s_{n-1}(z)
pub fn subspace(z: F, n: usize) -> Vec<F> { let mut o = vec![z]; for i in 1..n { o.push(o[i - 1].sq() + o[i - 1]); } o }
/// The extension of a table, zero beyond its end, at r.
pub fn mle(t: &[F], r: &[F]) -> F { let mut t = t.to_vec();
    for x in r { t = t.chunks(2).map(|p| p[0] + *x * (p[0] + *p.get(1).unwrap_or(&F::ZERO))).collect(); } t[0] }
/// L_d(z) for d in G, when z is not in G
pub fn lagrange(z: F) -> Vec<F> { let d: Vec<F> = (0..256).map(|i| z + F::k(omega(i))).collect();
    let mut o = vec![F::ONE; 256]; for i in 1..256 { o[i] = o[i - 1] * d[i - 1]; }
    let mut s = F::ONE; for i in (0..256).rev() { o[i] = o[i] * s; s = s * d[i]; } o }
/// Coefficients to values at the points x0, x0 + 1, ..., in place; x0 is a multiple of the length.
pub fn fft(a: &mut [F], x0: usize) { let n = a.len(); for j in (0..n.trailing_zeros()).rev() { let s = 1 << j;
    for p in (0..n).step_by(2 * s) { let t = omega(((x0 + p) >> j) as u64); for i in p..p + s { let h = a[i + s]; a[i] += h.mulk(t); let l = a[i]; a[i + s] += l; } } } }
pub fn ifft(a: &mut [F], x0: usize) { let n = a.len(); for j in 0..n.trailing_zeros() { let s = 1 << j;
    for p in (0..n).step_by(2 * s) { let t = omega(((x0 + p) >> j) as u64); for i in p..p + s { let l = a[i]; a[i + s] += l; let h = a[i + s]; a[i] += h.mulk(t); } } } }
