//! The prime field F_p with p = 2^41 - 1,318,911, and its extension F' (moraine-flat.md, section 2).
//! F' is `F_p[X]`/(X^4 - 3) for the whole forms at category 1 (feature gf128).
//! It is `F_p[X]`/(X^5 - 2) at category 3 and for the registered form at category 1 (feature gf192).
//! Coordinates stay in `[0, p)`.
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Add;
use core::ops::Mul;
use core::ops::Sub;

/// The bit length of p, where p = 2^BITS - GAP.
pub const BITS: u32 = 41;
/// The gap between 2^BITS and p.
pub const GAP: u64 = 1_318_911;
/// The prime p of F_p.
pub const P: u64 = (1 << BITS) - GAP;
/// The degree of F', which is also the count of words of an element in a proof and in a draw.
#[cfg(feature = "gf128")]
pub const DEGREE: usize = 4;
/// The degree of F', which is also the count of words of an element in a proof and in a draw.
#[cfg(not(feature = "gf128"))]
pub const DEGREE: usize = 5;
/// X^DEGREE in F'. Three is not a square mod p, and p is 1 mod 4, so X^4 - 3 is irreducible.
#[cfg(feature = "gf128")]
pub const NONRESIDUE: u64 = 3;
/// X^DEGREE in F'.
#[cfg(not(feature = "gf128"))]
pub const NONRESIDUE: u64 = 2;

/// The sum of a and b mod p, for a and b below p.
#[inline(always)]
pub const fn addp(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P { s - P } else { s }
}
/// The difference a - b mod p, for a and b below p.
#[inline(always)]
pub const fn subp(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + P - b }
}
/// The product of a and b mod p, for a and b below p.
#[inline(always)]
pub const fn mulp(a: u64, b: u64) -> u64 {
    reduce(a as u128 * b as u128)
}
/// x mod p for x below 2^104, which holds a sum of 2^22 products of values below p.
///
/// Each step replaces 2^BITS by GAP, which is below 2^20.4.
#[inline(always)]
pub const fn reduce(x: u128) -> u64 {
    const LOW: u64 = (1 << BITS) - 1;
    // The four values are below 2^84, 2^63.4, 2^43.1 and 2 p, so the last three fit in a u64.
    let x = (x >> BITS) as u64 as u128 * GAP as u128 + (x as u64 & LOW) as u128;
    let x = (x >> BITS) as u64 * GAP + (x as u64 & LOW);
    let x = (x >> BITS) * GAP + (x & LOW);
    let x = (x >> BITS) * GAP + (x & LOW);
    if x >= P { x - P } else { x }
}

/// An element of F', lowest power of X first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct Fp(
    /// The coordinates, lowest power of X first, each in `[0, p)`.
    pub [u64; DEGREE],
);
impl Add for Fp {
    type Output = Self;
    #[inline]
    fn add(self, o: Self) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = addp(self.0[t], o.0[t])
        }
        Self(out)
    }
}
impl Sub for Fp {
    type Output = Self;
    #[inline]
    fn sub(self, o: Self) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = subp(self.0[t], o.0[t])
        }
        Self(out)
    }
}
/// Coordinate t of a b.
#[inline(always)]
fn coordinate(a: &Fp, b: &Fp, t: usize) -> u64 {
    // The sum has DEGREE products below NONRESIDUE p^2 < 2^84, far below 2^104.
    let mut sum = 0;
    for u in 0..DEGREE {
        // A power of X at DEGREE or above wraps to the low end, times NONRESIDUE.
        let y = if u <= t { b.0[t - u] } else { NONRESIDUE * b.0[t + DEGREE - u] };
        sum += a.0[u] as u128 * y as u128
    }
    reduce(sum)
}
impl Mul for Fp {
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
impl core::iter::Sum for Fp {
    fn sum<I: Iterator<Item = Self>>(i: I) -> Self {
        i.fold(Self::ZERO, |a, b| a + b)
    }
}
impl Fp {
    /// The zero of F'.
    pub const ZERO: Self = Self([0; DEGREE]);
    /// The one of F'.
    pub const ONE: Self = Self::base(1);
    /// The element x of F_p in F', for x below p.
    pub const fn base(x: u64) -> Self {
        let mut a = [0; DEGREE];
        a[0] = x;
        Self(a)
    }
    /// Self times the element x of F_p, for x below p.
    pub fn scale(self, x: u64) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = mulp(self.0[t], x)
        }
        Self(out)
    }
    /// X times self.
    pub fn times_x(self) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = if t == 0 { mulp(NONRESIDUE, self.0[DEGREE - 1]) } else { self.0[t - 1] }
        }
        Self(out)
    }
    /// An element from DEGREE words of a proof or a draw, each word read mod p.
    pub fn from_words(words: &[u64; DEGREE]) -> Self {
        let mut out = [0; DEGREE];
        for t in 0..DEGREE {
            out[t] = words[t] % P
        }
        Self(out)
    }
}
/// The table of eq(p, x) over x below 2^len, with len the length of p; variable k is bit k of x.
pub fn eq_table(p: &[Fp]) -> Vec<Fp> {
    eq_table_scaled(p, Fp::ONE)
}
/// Splits the first `half` entries by one more variable v: entries with its bit set take v, and the others 1 - v.
fn split(t: &mut [Fp], half: usize, v: Fp) {
    for i in 0..half {
        let (all, high) = (t[i], t[i] * v);
        t[i] = all - high;
        t[half + i] = high
    }
}
/// The table of scale times eq(p, x) over x below 2^len, with len the length of p.
pub fn eq_table_scaled(p: &[Fp], scale: Fp) -> Vec<Fp> {
    let mut t = vec![Fp::ZERO; 1 << p.len()];
    t[0] = scale;
    for k in 0..p.len() {
        split(&mut t, 1 << k, p[k])
    }
    t
}
