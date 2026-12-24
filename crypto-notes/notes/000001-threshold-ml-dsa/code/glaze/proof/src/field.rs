//! The field of the scores: P = 240 q 2^13 + 1 with q = 8,380,417, a prime of 44 bits whose group of units has a
//! subgroup of order 2^17. Elements are kept in Montgomery form with R = 2^64, so that a product costs one
//! multiplication of 64 by 64 bits and one reduction, with no division.

use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// The modulus.
pub const P: u64 = 16_476_570_255_361;
/// Bits of an encoded element.
pub const BITS: u32 = 44;
/// -1/P modulo 2^64.
const NEG_P_INV: u64 = 15_445_389_008_143_515_647;
/// 2^128 modulo P, which moves a value into Montgomery form.
const R2: u64 = 4_702_848_617_921;
/// A generator of the group of units; a power of it shifts the commitment's coset (pcs::domain_shift).
pub const GENERATOR: u64 = 7;
/// An element of order 2^17.
const ROOT_2_17: u64 = 148_483_674_554;
/// The largest power of two that divides P - 1.
pub const TWO_ADICITY: u32 = 17;

/// An element of F_P.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct Fp(u64);

impl core::fmt::Debug for Fp {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}", self.to_u64())
    }
}

impl zeroize::DefaultIsZeroes for Fp {}

/// P if the flag is set, else 0, with no branch.
#[inline(always)]
fn p_if(flag: bool) -> u64 {
    P & 0u64.wrapping_sub(flag as u64)
}

/// Subtracts P once if the value is at least P, with no branch.
#[inline(always)]
fn reduce_once(u: u64) -> u64 {
    let (t, borrow) = u.overflowing_sub(P);
    t.wrapping_add(p_if(borrow))
}

/// Montgomery reduction of t below 2^64 P: t / 2^64 modulo P.
#[inline(always)]
fn redc(t: u128) -> u64 {
    let m = (t as u64).wrapping_mul(NEG_P_INV);
    // t + m P is below 2^109 and divisible by 2^64; the quotient is below 2 P.
    reduce_once((t.wrapping_add((m as u128) * (P as u128)) >> 64) as u64)
}

/// All ones if x is negative, else zero. The mask passes through black_box, a best-effort barrier that keeps the
/// compiler from turning it back into a branch.
#[inline(always)]
pub(crate) fn negative(x: i64) -> i64 {
    core::hint::black_box(x >> 63)
}

/// floor(x / d) for x below 2^63 and a public d of at least 1, as a product: with s = 63 + (the bits of d) and
/// m = floor(2^s / d) + 1, x m / 2^s exceeds x / d by less than 1 / d.
#[inline(always)]
pub fn quotient(x: u64, d: u64) -> u64 {
    let s = 127 - d.leading_zeros();
    let m = (1u128 << s) / d as u128 + 1;
    ((x as u128).wrapping_mul(m) >> s) as u64
}

impl Fp {
    /// Zero.
    pub const ZERO: Fp = Fp(0);
    /// One, which is 2^64 mod P in Montgomery form.
    pub const ONE: Fp = Fp(4_406_634_015_402);

    /// The element x mod P.
    #[inline]
    pub fn new(x: u64) -> Fp {
        Fp(redc((x as u128) * (R2 as u128)))
    }

    /// The element x mod P for |x| < 2^62.
    #[inline]
    pub fn from_i64(x: i64) -> Fp {
        // P 2^19 is above 2^62 and below 2^63, so the sum is positive and fits.
        Fp::new((x as i128 + ((P as i128) << 19)) as u64)
    }

    /// The element for an encoding below P, or None.
    #[inline]
    pub fn from_canonical(x: u64) -> Option<Fp> {
        if x < P { Some(Fp::new(x)) } else { None }
    }

    /// The representative in [0, P).
    #[inline]
    pub fn to_u64(self) -> u64 {
        redc(self.0 as u128)
    }

    /// The representative in (-P/2, P/2).
    pub fn centered(self) -> i64 {
        let v = self.to_u64() as i64;
        v - (P as i64 & negative((P / 2) as i64 - v))
    }

    /// self^e for a public exponent.
    pub fn pow(self, mut e: u64) -> Fp {
        let (mut base, mut acc) = (self, Fp::ONE);
        while e > 0 {
            if e & 1 == 1 {
                acc *= base;
            }
            base *= base;
            e >>= 1;
        }
        acc
    }

    /// The inverse, or zero for zero.
    pub fn inverse(self) -> Fp {
        self.pow(P - 2)
    }

    /// An element of order n, for n a power of two up to 2^17.
    pub fn root_of_unity(n: usize) -> Fp {
        assert!(n.is_power_of_two() && n <= 1 << TWO_ADICITY);
        Fp::new(ROOT_2_17).pow((1u64 << TWO_ADICITY) / n as u64)
    }

    /// The little-endian bytes of the representative, for hashing.
    #[inline]
    pub fn to_bytes(self) -> [u8; 8] {
        self.to_u64().to_le_bytes()
    }
}

/// Inverts every element of a slice of nonzero elements with one inversion.
pub fn batch_inverse(v: &mut [Fp]) {
    let n = v.len();
    let mut prefix = Vec::with_capacity(n);
    let mut acc = Fp::ONE;
    for i in 0..n {
        prefix.push(acc);
        acc *= v[i];
    }
    let mut inv = acc.inverse();
    for j in 0..n {
        let i = n - 1 - j;
        let x = v[i];
        v[i] = inv * prefix[i];
        inv *= x;
    }
}

impl Add for Fp {
    type Output = Fp;
    #[inline(always)]
    fn add(self, o: Fp) -> Fp {
        Fp(reduce_once(self.0.wrapping_add(o.0)))
    }
}

impl Sub for Fp {
    type Output = Fp;
    #[inline(always)]
    fn sub(self, o: Fp) -> Fp {
        let (t, borrow) = self.0.overflowing_sub(o.0);
        Fp(t.wrapping_add(p_if(borrow)))
    }
}

impl Neg for Fp {
    type Output = Fp;
    #[inline(always)]
    fn neg(self) -> Fp {
        Fp::ZERO - self
    }
}

impl Mul for Fp {
    type Output = Fp;
    #[inline(always)]
    fn mul(self, o: Fp) -> Fp {
        Fp(redc((self.0 as u128) * (o.0 as u128)))
    }
}

impl AddAssign for Fp {
    #[inline(always)]
    fn add_assign(&mut self, o: Fp) {
        *self = *self + o;
    }
}

impl SubAssign for Fp {
    #[inline(always)]
    fn sub_assign(&mut self, o: Fp) {
        *self = *self - o;
    }
}

impl MulAssign for Fp {
    #[inline(always)]
    fn mul_assign(&mut self, o: Fp) {
        *self = *self * o;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arithmetic_agrees_with_integers() {
        let xs = [0u64, 1, 2, 12345, P - 1, P - 2, 1 << 43, 9_999_999_999_999];
        for &a in &xs {
            for &b in &xs {
                let (fa, fb) = (Fp::new(a), Fp::new(b));
                assert_eq!((fa + fb).to_u64(), ((a as u128 + b as u128) % P as u128) as u64);
                assert_eq!((fa - fb).to_u64(), ((a as u128 + P as u128 - b as u128) % P as u128) as u64);
                assert_eq!((fa * fb).to_u64(), ((a as u128 * b as u128) % P as u128) as u64);
            }
        }
        assert_eq!(Fp::ONE.to_u64(), 1);
        assert_eq!(Fp::from_i64(-5).to_u64(), P - 5);
        for x in [0, 5, -5, (P / 2) as i64, -((P / 2) as i64)] {
            assert_eq!(Fp::from_i64(x).centered(), x);
        }
        for x in [P, 2 * P - 1, u64::MAX] {
            assert_eq!(Fp::new(x).to_u64(), x % P);
        }
        assert_eq!((Fp::new(12345).inverse() * Fp::new(12345)).to_u64(), 1);
    }

    #[test]
    fn quotients_are_exact() {
        for d in [1u64, 2, 3, 9, 8184, 531_441, 1 << 20, P, (1 << 63) - 1, u64::MAX] {
            let top = ((1u64 << 63) - 1) / d;
            for q in [0, 1, 2, 1000, top / 3, top.saturating_sub(1), top] {
                for x in [q.saturating_mul(d), q.saturating_mul(d).saturating_add(d - 1)] {
                    let x = x.min((1 << 63) - 1);
                    assert_eq!(quotient(x, d), x / d, "{x} / {d}");
                }
            }
        }
    }

    #[test]
    fn roots_have_their_order() {
        let w = Fp::root_of_unity(1 << 17);
        assert_eq!(w.pow(1 << 16).to_u64(), P - 1);
        assert_eq!(w.pow(1 << 17), Fp::ONE);
        // 7 generates: it is not a square, and not a power of order dividing (P - 1) / 3, / 5 or / q.
        for p in [2u64, 3, 5, 8_380_417] {
            assert_ne!(Fp::new(GENERATOR).pow((P - 1) / p), Fp::ONE);
        }
    }
}
