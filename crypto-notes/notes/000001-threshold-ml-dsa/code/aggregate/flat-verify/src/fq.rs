//! The prime field F_q of ML-DSA, and the extension F used by the flat forms' ring rounds.
//! F is `F_q[X]`/(X^6 - 7) for the whole forms at category 1 (feature gf128), and `F_q[X]`/(X^9 - 2) otherwise.
//! The registered form at category 1 (feature gf192) also takes X^9 - 2, as moraine-flat.md, section 2 says.
//! Every coordinate is held as a least residue in [0, q).
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Add;
use core::ops::Mul;
use core::ops::Sub;

/// The prime q of ML-DSA.
pub const Q: u32 = 8_380_417;
/// The degree of F over F_q: 6 at category 1 in the whole forms, else 9.
#[cfg(feature = "gf128")]
pub const DEGREE: usize = 6;
/// The degree of F over F_q: 6 at category 1 in the whole forms, else 9.
#[cfg(not(feature = "gf128"))]
pub const DEGREE: usize = 9;
/// The proof words of one element: two coordinates a word, low half-word first.
pub const WORDS: usize = DEGREE.div_ceil(2);
/// The value of X^DEGREE in F; X^6 - 7 and X^9 - 2 are irreducible over F_q.
#[cfg(feature = "gf128")]
pub const NONRESIDUE: u32 = 7;
/// The value of X^DEGREE in F; X^6 - 7 and X^9 - 2 are irreducible over F_q.
#[cfg(not(feature = "gf128"))]
pub const NONRESIDUE: u32 = 2;

/// The sum of two least residues modulo q.
#[inline(always)]
pub const fn addq(a: u32, b: u32) -> u32 {
    let s = a + b;
    if s >= Q { s - Q } else { s }
}
/// The difference of two least residues modulo q.
#[inline(always)]
pub const fn subq(a: u32, b: u32) -> u32 {
    if a >= b { a - b } else { a + Q - b }
}
/// The product of two least residues modulo q.
#[inline(always)]
pub const fn mulq(a: u32, b: u32) -> u32 {
    (a as u64 * b as u64 % Q as u64) as u32
}
/// The power a^e modulo q, by square and multiply.
pub const fn powq(mut a: u32, mut e: u64) -> u32 {
    let mut r = 1;
    while e != 0 {
        if e & 1 == 1 {
            r = mulq(r, a)
        }
        a = mulq(a, a);
        e >>= 1
    }
    r
}

/// An element of F.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct F(
    /// The coordinates, lowest power of X first, each a least residue modulo q.
    pub [u32; DEGREE],
);
impl Add for F {
    type Output = Self;
    #[inline]
    fn add(self, o: Self) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = addq(self.0[t], o.0[t])
        }
        Self(out)
    }
}
impl Sub for F {
    type Output = Self;
    #[inline]
    fn sub(self, o: Self) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = subq(self.0[t], o.0[t])
        }
        Self(out)
    }
}
/// Coordinate t of a b.
#[inline(always)]
fn coordinate(a: &F, b: &F, t: usize) -> u32 {
    // The sum has DEGREE products, each below NONRESIDUE q^2, so it stays below 2^52.
    let mut sum = 0;
    for u in 0..DEGREE {
        let y = if u <= t { b.0[t - u] } else { NONRESIDUE * b.0[t + DEGREE - u] };
        sum += a.0[u] as u64 * y as u64
    }
    (sum % Q as u64) as u32
}
impl Mul for F {
    type Output = Self;
    #[inline]
    fn mul(self, o: Self) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = coordinate(&self, &o, t)
        }
        Self(out)
    }
}
impl core::iter::Sum for F {
    fn sum<I: Iterator<Item = Self>>(i: I) -> Self {
        i.fold(Self::ZERO, |a, b| a + b)
    }
}
impl F {
    /// The zero of F.
    pub const ZERO: Self = Self([0; DEGREE]);
    /// The one of F.
    pub const ONE: Self = Self::base(1);
    /// The element x of F_q inside F, for x below q.
    pub const fn base(x: u32) -> Self {
        let mut a = [0; DEGREE];
        a[0] = x;
        Self(a)
    }
    /// The power X^k, for k below the degree.
    pub const fn power_of_x(k: usize) -> Self {
        let mut a = [0; DEGREE];
        a[k] = 1;
        Self(a)
    }
    /// The product X^k times self, for k below the degree.
    pub fn times_power_of_x(self, k: usize) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = if t >= k { self.0[t - k] } else { mulq(NONRESIDUE, self.0[t + DEGREE - k]) }
        }
        Self(out)
    }
    /// The product of self and the element x of F_q.
    pub fn scale(self, x: u32) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = mulq(self.0[t], x)
        }
        Self(out)
    }
    /// ChalF: coordinate t is (lo + 8191 hi) mod q, with lo and hi the low 23 bits of drawn word t's half-words.
    pub fn from_draw(words: &[u64; DEGREE]) -> Self {
        const LOW: u64 = (1 << 23) - 1;
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = (((words[t] & LOW) + 8191 * (words[t] >> 32 & LOW)) % Q as u64) as u32
        }
        Self(out)
    }
    /// ReadF: coordinate t is the low 23 bits of half-word t, reduced modulo q; no other bit is read.
    pub fn from_words(words: &[u64; WORDS]) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = ((words[t / 2] >> (32 * (t % 2))) as u32 & ((1 << 23) - 1)) % Q
        }
        Self(out)
    }
    /// The proof words of self, as ReadF reads them, with a zero half-word after an odd count of coordinates.
    pub fn to_words(self) -> [u64; WORDS] {
        let half = |t: usize| self.0.get(t).map_or(0, |x| *x as u64);
        core::array::from_fn(|i| half(2 * i) | half(2 * i + 1) << 32)
    }
}
/// The table of eq(p, x) for x below 2^len, where coordinate k of p pairs with bit k of x.
pub fn eq_table(p: &[F]) -> Vec<F> {
    eq_table_scaled(p, F::ONE)
}
/// Splits the first `half` entries by one more variable v: entries with its bit set take v, and the others 1 - v.
fn split(t: &mut [F], half: usize, v: F) {
    for i in 0..half {
        let (all, high) = (t[i], t[i] * v);
        t[i] = all - high;
        t[half + i] = high
    }
}
/// The table of scale times eq(p, x), in the order of `eq_table`.
pub fn eq_table_scaled(p: &[F], scale: F) -> Vec<F> {
    let mut t = vec![F::ZERO; 1 << p.len()];
    t[0] = scale;
    for k in 0..p.len() {
        split(&mut t, 1 << k, p[k])
    }
    t
}
