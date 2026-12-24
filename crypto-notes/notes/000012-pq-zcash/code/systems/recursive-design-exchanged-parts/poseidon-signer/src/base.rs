//! Base field, extension field of degree D (5, or 8 with feature d8) and Poseidon2 (2023/323) at widths 16 and 24; the sponge has width 24 and rate 15.
use std::ops::*;
/// the prime field of order p = 2^31 - 2^24 + 1, canonical representatives
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)] pub struct F(u32);
const PP: u32 = 0x7f000001;
impl F { pub const ORDER_U32: u32 = PP; pub const ZERO: F = F(0); pub const ONE: F = F(1); pub const TWO: F = F(2); pub const NEG_ONE: F = F(PP - 1);
  pub fn from_u32(x: u32) -> F { F(x % PP) } pub fn from_i64(x: i64) -> F { F(x.rem_euclid(PP as i64) as u32) } pub fn from_bool(b: bool) -> F { F(b as u32) } pub fn value(&self) -> u32 { self.0 }
  pub fn is_zero(&self) -> bool { self.0 == 0 } pub fn double(self) -> F { self + self } pub fn cube(self) -> F { self * self * self }
  pub fn pow(self, e: u64) -> F { (0..64 - e.leading_zeros()).rev().fold(F::ONE, |a, i| if e >> i & 1 == 1 { a * a * self } else { a * a }) } pub fn inverse(self) -> F { assert!(self.0 != 0); self.pow(PP as u64 - 2) } }
impl Add for F { type Output = F; fn add(self, o: F) -> F { let c = self.0 + o.0; F(if c >= PP { c - PP } else { c }) } }
impl Sub for F { type Output = F; fn sub(self, o: F) -> F { F(if self.0 >= o.0 { self.0 - o.0 } else { self.0 + PP - o.0 }) } }
impl Mul for F { type Output = F; fn mul(self, o: F) -> F { F((self.0 as u64 * o.0 as u64 % PP as u64) as u32) } }
impl Neg for F { type Output = F; fn neg(self) -> F { F::ZERO - self } }
impl AddAssign for F { fn add_assign(&mut self, o: F) { *self = *self + o } } impl SubAssign for F { fn sub_assign(&mut self, o: F) { *self = *self - o } } impl MulAssign for F { fn mul_assign(&mut self, o: F) { *self = *self * o } }
impl std::iter::Sum for F { fn sum<I: Iterator<Item = F>>(i: I) -> F { i.fold(F::ZERO, |a, b| a + b) } } impl std::iter::Product for F { fn product<I: Iterator<Item = F>>(i: I) -> F { i.fold(F::ONE, |a, b| a * b) } }
impl std::fmt::Display for F { fn fmt(&self, o: &mut std::fmt::Formatter) -> std::fmt::Result { self.0.fmt(o) } } impl std::fmt::Debug for F { fn fmt(&self, o: &mut std::fmt::Formatter) -> std::fmt::Result { self.0.fmt(o) } }
#[cfg(not(feature = "d8"))] pub const D: usize = 5;
#[cfg(feature = "d8")] pub const D: usize = 8;
pub const W: usize = 24;
pub const R: usize = 15;
pub fn f(x: u32) -> F { F::from_u32(x) }
/// a generator of the subgroup of order 2^k; 3 generates the multiplicative group
pub fn root2(k: usize) -> F { f(3).pow((PP as u64 - 1) >> k) }
/// F[X] modulo X^5 + X^2 - 1, or modulo X^8 - 3
#[derive(Clone, Copy, PartialEq, Eq, Debug)] pub struct EF([F; D]);
impl EF { pub const ZERO: EF = EF([F::ZERO; D]); pub const ONE: EF = { let mut a = [F::ZERO; D]; a[0] = F::ONE; EF(a) };
  pub fn from_bool(b: bool) -> EF { F::from_bool(b).into() } pub fn is_zero(&self) -> bool { *self == EF::ZERO }
  pub fn pow(self, e: u64) -> EF { (0..64 - e.leading_zeros()).rev().fold(EF::ONE, |a, i| if e >> i & 1 == 1 { a * a * self } else { a * a }) }
  pub fn powers(self, n: usize) -> Vec<EF> { std::iter::successors(Some(EF::ONE), |a| Some(*a * self)).take(n).collect() }
  /// the product of the other conjugates, over the norm
  pub fn inverse(self) -> EF { let (mut c, mut u) = (self, EF::ONE); for _ in 1..D { c = c.pow(PP as u64); u = u * c } u * (u * self).0[0].inverse() } }
impl From<F> for EF { fn from(x: F) -> EF { word(&[x]) } }
impl Add for EF { type Output = EF; fn add(self, o: EF) -> EF { EF(std::array::from_fn(|i| self.0[i] + o.0[i])) } }
impl Sub for EF { type Output = EF; fn sub(self, o: EF) -> EF { EF(std::array::from_fn(|i| self.0[i] - o.0[i])) } }
impl Neg for EF { type Output = EF; fn neg(self) -> EF { EF(self.0.map(|x| -x)) } }
impl Add<F> for EF { type Output = EF; fn add(mut self, o: F) -> EF { self.0[0] += o; self } }
impl Mul<F> for EF { type Output = EF; fn mul(self, o: F) -> EF { EF(self.0.map(|x| x * o)) } }
impl Mul for EF { type Output = EF; fn mul(self, o: EF) -> EF { let mut c = [F::ZERO; 2 * D - 1]; for i in 0..D { for j in 0..D { c[i + j] += self.0[i] * o.0[j] } }
  for i in (D..2 * D - 1).rev() { let x = c[i]; if D == 5 { c[i - 5] += x; c[i - 3] -= x } else { c[i - D] += x * F(3) } } word(&c) } }
impl Div for EF { type Output = EF; fn div(self, o: EF) -> EF { self * o.inverse() } }
impl AddAssign for EF { fn add_assign(&mut self, o: EF) { *self = *self + o } } impl SubAssign for EF { fn sub_assign(&mut self, o: EF) { *self = *self - o } }
impl std::iter::Sum for EF { fn sum<I: Iterator<Item = EF>>(i: I) -> EF { i.fold(EF::ZERO, |a, b| a + b) } }
/// the first D elements, zero padded, as one extension element
pub fn word(x: &[F]) -> EF { EF(std::array::from_fn(|i| x.get(i).copied().unwrap_or(F::ZERO))) }
pub fn words(x: &[F]) -> Vec<EF> { x.chunks(D).map(word).collect() }
pub fn co(x: &EF) -> &[F] { &x.0 }
/// Poseidon2 with the cube as S-box: 4 full rounds, 20 or 23 partial rounds, 4 full rounds
pub struct Perm<const T: usize> { /** a full round has T constants, a partial round one */ pub rc: Vec<Vec<F>>, /** the partial rounds' matrix is all ones plus this diagonal */ pub diag: [F; T] }
impl<const T: usize> Perm<T> {
  pub fn new() -> Self { let rp = if T == 16 { 20 } else { 23 };
    // round constants from the Grain register of Poseidon (2019/458), in round order, values of p or more skipped
    let mut s: Vec<u8> = [(1, 2), (0, 4), (31, 12), (T, 12), (8, 10), (rp, 10), ((1 << 30) - 1, 30)].iter().flat_map(|&(v, n)| (0..n).rev().map(move |i| (v >> i & 1) as u8)).collect();
    let mut step = || { let b = s[62] ^ s[51] ^ s[38] ^ s[23] ^ s[13] ^ s[0]; s.remove(0); s.push(b); b }; for _ in 0..160 { step(); }
    let mut bit = || loop { let (a, b) = (step(), step()); if a == 1 { break b as u32 } }; let mut el = || loop { let x = (0..31).fold(0, |a, _| a << 1 | bit()); if x < PP { break F(x) } };
    let rc = (0..8 + rp).map(|r| (0..if (4..4 + rp).contains(&r) { 1 } else { T }).map(|_| el()).collect()).collect();
    // diagonal: nine small entries, then signed powers of 1/2
    let h = F::TWO.inverse(); let e: &[i64] = if T == 16 { &[8, 3, 24, -8, -3, -4, -24] } else { &[8, 2, 3, 4, 5, 6, 24, -8, -3, -4, -5, -6, -7, -9, -24] };
    let d: Vec<F> = [-f(2), f(1), f(2), h, f(3), f(4), -h, -f(3), -f(4)].into_iter().chain(e.iter().map(|k| h.pow(k.unsigned_abs()) * F::from_i64(k.signum()))).collect(); Perm { rc, diag: d.try_into().unwrap() } }
  /// the circulant (2, 3, 1, 1) on each four words, then the sum over the blocks added
  pub fn ext(&self, x: &mut [F; T]) { for c in x.chunks_mut(4) { let (u, s): ([F; 4], F) = ((&*c).try_into().unwrap(), c.iter().copied().sum()); for i in 0..4 { c[i] = s + u[i] + u[(i + 1) % 4].double() } }
    let s: [F; 4] = std::array::from_fn(|i| x.iter().skip(i).step_by(4).copied().sum()); for i in 0..T { x[i] += s[i % 4] } }
  pub fn int(&self, x: &mut [F; T]) { let s: F = x.iter().copied().sum(); for i in 0..T { x[i] = x[i] * self.diag[i] + s } }
  pub fn run(&self, x: &mut [F; T]) { self.ext(x); for c in &self.rc { for (a, k) in x.iter_mut().zip(c) { *a = (*a + *k).cube() } if c.len() > 1 { self.ext(x) } else { self.int(x) } } } }
pub fn p16() -> &'static Perm<16> { static P: std::sync::OnceLock<Perm<16>> = std::sync::OnceLock::new(); P.get_or_init(Perm::new) }
pub fn p24() -> &'static Perm<W> { static P: std::sync::OnceLock<Perm<W>> = std::sync::OnceLock::new(); P.get_or_init(Perm::new) }
