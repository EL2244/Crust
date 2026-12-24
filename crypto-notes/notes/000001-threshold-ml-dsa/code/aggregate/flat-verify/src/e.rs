//! The binary fields K = GF(2)`[X]`/(X^64 + X^4 + X^3 + X + 1) and E, with the eq functions and tables over E.
//! E is `K[Y]`/(Y^4 + Y^3 + (X + 1) Y + 1), four words an element, lowest power of Y first.
//! With the feature gf192, E is `K[Y]`/(Y^3 + Y + 1), three words an element, for the registered form at category 1.
//! The fields follow aggregate-proof-system.md, section 1, and moraine-flat.md, section 2.
//! In every table, variable k is bit k of the index.
use alloc::vec::Vec;
use core::ops::Add;
use core::ops::AddAssign;
use core::ops::Mul;
use core::ops::MulAssign;

#[cfg(any(test, not(feature = "vector")))]
mod plain;
#[cfg(feature = "vector")]
mod quick;
#[cfg(not(feature = "vector"))]
use plain as kernels;
#[cfg(feature = "vector")]
use quick as kernels;

pub use kernels::dot;
pub use kernels::eq_table_scaled;
pub use kernels::mle;

/// The bits of w at the places k modulo 4.
#[inline(always)]
const fn part(w: u64, k: u32) -> u128 {
    (w & (0x1111_1111_1111_1111 << (k % 4))) as u128
}
/// A quarter of the product a b, for r under 4. Parts with gaps of three bits multiply as integers, and the places r
/// modulo 4 are kept. The low four bits of a are taken apart, so that no column sums sixteen terms. Their product
/// with part r of b has one term in a column.
#[inline(always)]
const fn quarter(a: u64, b: u64, r: u32) -> u128 {
    let (low, high) = ((a & 15) as u128, a & !15);
    let even = part(high, 0).wrapping_mul(part(b, r)) ^ part(high, 2).wrapping_mul(part(b, r + 2));
    let odd = part(high, 1).wrapping_mul(part(b, r + 3)) ^ part(high, 3).wrapping_mul(part(b, r + 1));
    let places = 0x1111_1111_1111_1111_1111_1111_1111_1111 << r;
    ((even ^ odd) & places) ^ low.wrapping_mul(part(b, r))
}
/// The carry-less product of two words.
pub const fn clmul_plain(a: u64, b: u64) -> u128 {
    let front = quarter(a, b, 0) ^ quarter(a, b, 1);
    let back = quarter(a, b, 2) ^ quarter(a, b, 3);
    front ^ back
}
/// The carry-less product of two words, by the processor's PCLMULQDQ instruction.
#[cfg(all(feature = "vector", target_arch = "x86_64", target_feature = "pclmulqdq"))]
#[allow(unsafe_code, reason = "a vector instruction")]
#[inline(always)]
fn clmul(a: u64, b: u64) -> u128 {
    use core::arch::x86_64::*;
    // SAFETY: the build enables PCLMULQDQ, x86_64 always has SSE2, and a 128-bit register and u128 have one size
    // with every bit pattern valid.
    unsafe {
        core::mem::transmute(_mm_clmulepi64_si128::<0>(
            _mm_cvtsi64_si128(a as i64),
            _mm_cvtsi64_si128(b as i64),
        ))
    }
}
#[cfg(not(all(feature = "vector", target_arch = "x86_64", target_feature = "pclmulqdq")))]
use clmul_plain as clmul;

/// Reduces a polynomial of degree at most 127 modulo K's polynomial.
#[inline(always)]
pub const fn reduce(p: u128) -> u64 {
    let (lo, hi) = (p as u64, (p >> 64) as u64);
    let t = hi ^ (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
    lo ^ t ^ (t << 1) ^ (t << 3) ^ (t << 4)
}
/// The product of two elements of K.
#[inline(always)]
pub fn mul_k(a: u64, b: u64) -> u64 {
    reduce(clmul(a, b))
}

/// The Cantor basis of the code: entry i - 1 is x^2 + x at entry i, and entry 0 is 1.
pub const CANTOR: [u64; 64] = {
    let mut b = [0u64; 64];
    b[63] = 0x9dc338f8399031b4;
    let mut i = 63;
    while i > 0 {
        b[i - 1] = reduce(clmul_plain(b[i], b[i])) ^ b[i];
        i -= 1;
    }
    b
};
/// The point cm(m) of the code's domain: the sum of the basis entries at the set bits of m.
pub fn cantor_point(mut m: u64) -> u64 {
    let mut r = 0;
    while m != 0 {
        r ^= CANTOR[m.trailing_zeros() as usize];
        m &= m - 1
    }
    r
}

/// The count of words in an element of E.
#[cfg(not(feature = "gf192"))]
const WORDS: usize = 4;
#[cfg(feature = "gf192")]
const WORDS: usize = 3;
/// Builds an array with one value for each word of an element. It writes the values out, so a kernel keeps no loop.
#[cfg(not(feature = "gf192"))]
macro_rules! each_word {
    (|$l:ident| $x:expr) => {
        each_word!($l, $x, 0 1 2 3)
    };
    ($l:ident, $x:expr, $($k:literal)*) => {
        [$({ let $l: usize = $k; $x }),*]
    };
}
/// Builds an array with one value for each word of an element. It writes the values out, so a kernel keeps no loop.
#[cfg(feature = "gf192")]
macro_rules! each_word {
    (|$l:ident| $x:expr) => {
        each_word!($l, $x, 0 1 2)
    };
    ($l:ident, $x:expr, $($k:literal)*) => {
        [$({ let $l: usize = $k; $x }),*]
    };
}
#[allow(unused_imports, reason = "some builds use it in this file alone")]
pub(crate) use each_word;

/// An element of E.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct E(
    /// The coefficients in K, lowest power of Y first.
    pub [u64; WORDS],
);

/// The accumulator in registers for the field of three words, with AVX2 and PCLMULQDQ.
#[cfg(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
#[cfg(feature = "gf192")]
#[path = "e/cubic_registers.rs"]
mod registers;
/// The accumulator in registers for the field of four words, with AVX2 and PCLMULQDQ.
#[cfg(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
#[cfg(not(feature = "gf192"))]
mod registers;
/// The accumulator of sums of products; without the processor's kernels it is the portable one.
#[cfg(not(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
)))]
pub use PlainAcc as Acc;
/// The accumulator of sums of products, kept in registers.
#[cfg(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq"
))]
pub use registers::Acc;

/// A sum of products, reduced modulo Y's polynomial but not yet modulo K's. It is the portable form of Acc.
#[derive(Clone, Copy)]
pub struct PlainAcc([u128; WORDS]);
impl Default for PlainAcc {
    #[inline(always)]
    fn default() -> Self {
        Self([0; WORDS])
    }
}

/// Folds the powers Y^3 and Y^4 down by Y^3 = Y + 1 and Y^4 = Y^2 + Y.
#[cfg(feature = "gf192")]
#[inline(always)]
const fn fold(c: [u128; 5]) -> [u128; 3] {
    [c[0] ^ c[3], c[1] ^ c[3] ^ c[4], c[2] ^ c[4]]
}
#[cfg(feature = "gf192")]
impl PlainAcc {
    /// Adds a b, by Karatsuba's method with six products in K.
    #[inline(always)]
    pub fn add_prod(&mut self, a: E, b: E) {
        let ([a0, a1, a2], [b0, b1, b2]) = (a.0, b.0);
        let (p0, p1, p2) = (clmul(a0, b0), clmul(a1, b1), clmul(a2, b2));
        self.add(fold([
            p0,
            clmul(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1,
            clmul(a0 ^ a2, b0 ^ b2) ^ p0 ^ p1 ^ p2,
            clmul(a1 ^ a2, b1 ^ b2) ^ p1 ^ p2,
            p2,
        ]))
    }
    /// Adds a^2.
    #[inline(always)]
    pub fn add_square(&mut self, a: E) {
        let [a0, a1, a2] = a.0;
        self.add(fold([clmul(a0, a0), 0, clmul(a1, a1), 0, clmul(a2, a2)]))
    }
}
/// Folds the powers Y^4 to Y^6 down by Y^4 = Y^3 + (X + 1) Y + 1.
#[cfg(not(feature = "gf192"))]
#[inline(always)]
const fn fold(c: [u128; 7]) -> [u128; 4] {
    // A product has degree at most 126 in X, so one shift by X stays within 128 bits.
    let (t, u) = (c[5] ^ c[6], c[4] ^ c[5] ^ c[6]);
    [c[0] ^ u, c[1] ^ c[4] ^ u << 1, c[2] ^ c[5] ^ t << 1, c[3] ^ c[4] ^ c[5] ^ c[6] << 1]
}
impl PlainAcc {
    /// Adds a b, by two levels of Karatsuba's method with nine products in K.
    #[cfg(not(feature = "gf192"))]
    #[inline(always)]
    pub fn add_prod(&mut self, a: E, b: E) {
        let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (a.0, b.0);
        let (p0, p1, p2, p3) = (clmul(a0, b0), clmul(a1, b1), clmul(a2, b2), clmul(a3, b3));
        let low = clmul(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1;
        let high = clmul(a2 ^ a3, b2 ^ b3) ^ p2 ^ p3;
        let (m0, m2) = (clmul(a0 ^ a2, b0 ^ b2), clmul(a1 ^ a3, b1 ^ b3));
        let m1 = clmul(a0 ^ a1 ^ a2 ^ a3, b0 ^ b1 ^ b2 ^ b3) ^ m0 ^ m2;
        self.add(fold([p0, low, p1 ^ m0 ^ p0 ^ p2, m1 ^ low ^ high, m2 ^ p1 ^ p3 ^ p2, high, p3]))
    }
    /// Adds a k, for k in K.
    #[inline(always)]
    pub fn add_prod_k(&mut self, a: E, k: u64) {
        let a = a.0;
        self.add(each_word!(|l| clmul(a[l], k)))
    }
    /// Adds a^2.
    #[cfg(not(feature = "gf192"))]
    #[inline(always)]
    pub fn add_square(&mut self, a: E) {
        let [a0, a1, a2, a3] = a.0;
        self.add(fold([clmul(a0, a0), 0, clmul(a1, a1), 0, clmul(a2, a2), 0, clmul(a3, a3)]))
    }
    /// Adds unreduced coefficients word by word.
    #[inline(always)]
    fn add(&mut self, p: [u128; WORDS]) {
        let a = self.0;
        self.0 = each_word!(|l| a[l] ^ p[l])
    }
    /// The sum as an element of E, each coefficient reduced modulo K's polynomial.
    #[inline(always)]
    pub fn reduce(self) -> E {
        let a = self.0;
        E(each_word!(|l| reduce(a[l])))
    }
}
impl Add for E {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        let (a, b) = (self.0, o.0);
        Self(each_word!(|l| a[l] ^ b[l]))
    }
}
impl AddAssign for E {
    #[inline(always)]
    fn add_assign(&mut self, o: Self) {
        *self = *self + o
    }
}
impl Mul for E {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        let mut a = Acc::default();
        a.add_prod(self, o);
        a.reduce()
    }
}
impl MulAssign for E {
    #[inline(always)]
    fn mul_assign(&mut self, o: Self) {
        *self = *self * o
    }
}
impl core::iter::Sum for E {
    fn sum<I: Iterator<Item = Self>>(i: I) -> Self {
        i.fold(Self::ZERO, |a, b| a + b)
    }
}
impl core::iter::Product for E {
    fn product<I: Iterator<Item = Self>>(i: I) -> Self {
        i.fold(Self::ONE, |a, b| a * b)
    }
}
impl E {
    /// The element 0.
    pub const ZERO: Self = Self([0; WORDS]);
    /// The element 1.
    pub const ONE: Self = Self::from_k(1);
    /// The count of words in an element.
    pub const WORDS: usize = WORDS;
    /// The count of bits in an element.
    pub const BITS: usize = 64 * WORDS;
    /// The element k of K, embedded in E.
    #[inline(always)]
    pub const fn from_k(k: u64) -> Self {
        let mut a = [0; WORDS];
        a[0] = k;
        Self(a)
    }
    /// The element k Y, for k in K.
    pub const fn times_y(k: u64) -> Self {
        let mut a = [0; WORDS];
        a[1] = k;
        Self(a)
    }
    /// The element 1 + self.
    #[inline(always)]
    pub fn plus_one(self) -> Self {
        self + Self::ONE
    }
    /// The product of self and k, for k in K.
    #[inline(always)]
    pub fn mul_k(self, k: u64) -> Self {
        let mut a = Acc::default();
        a.add_prod_k(self, k);
        a.reduce()
    }
    /// The square of self.
    #[inline(always)]
    pub fn sq(self) -> Self {
        let mut a = Acc::default();
        a.add_square(self);
        a.reduce()
    }
    /// The power self^(2^k); k counts modulo the bits of an element.
    pub fn frob(self, k: usize) -> Self {
        kernels::frob(self, k)
    }
    /// The power self^e, with 0^0 = 1.
    pub fn pow(self, mut e: u64) -> Self {
        let (mut r, mut a) = (Self::ONE, self);
        while e != 0 {
            if e & 1 == 1 {
                r *= a
            }
            a = a.sq();
            e >>= 1
        }
        r
    }
    /// The inverse, with zero for zero.
    pub fn inv(self) -> Self {
        kernels::inv(self)
    }
}

/// The value eq(a, b). Panics if the points differ in length.
pub fn eq_eval(a: &[E], b: &[E]) -> E {
    assert!(a.len() == b.len());
    let mut r = E::ONE;
    for k in 0..a.len() {
        r *= (a[k] + b[k]).plus_one()
    }
    r
}
/// The value eq(p, x) for the integer x, with bit k of x paired with coordinate k of p.
pub fn eq_at(p: &[E], x: usize) -> E {
    let mut r = E::ONE;
    for k in 0..p.len() {
        r *= if x >> k & 1 == 1 { p[k] } else { p[k].plus_one() }
    }
    r
}
/// The table of eq(p, x), over x below 2^len, where len is the length of p.
pub fn eq_table(p: &[E]) -> Vec<E> {
    eq_table_scaled(p, E::ONE)
}
/// Entry k is the product of the entries of x before k. The second value is the product of all entries.
fn products_before(x: &[E]) -> (Vec<E>, E) {
    let (mut before, mut all) = (Vec::with_capacity(x.len()), E::ONE);
    for k in 0..x.len() {
        before.push(all);
        all *= x[k]
    }
    (before, all)
}
/// The inverses of all elements with one inversion, or None if one of them is zero.
pub fn inverses(x: &[E]) -> Option<Vec<E>> {
    let (mut out, all) = products_before(x);
    if all == E::ZERO {
        return None;
    }
    let (n, mut inverse) = (x.len(), all.inv());
    for j in 0..n {
        let k = n - 1 - j;
        let own = out[k] * inverse;
        out[k] = own;
        inverse *= x[k]
    }
    Some(out)
}

#[cfg(all(test, feature = "vector"))]
mod tests;
