//! The fields of the two halves (aggregate-inner-proof.md, section 1): F_hf is the polynomials over the
//! integers modulo q_hf, reduced by X^9 - 2. Half 0 works modulo q, ML-DSA's prime, and half 1 modulo q' =
//! 8,257,537. Values keep their coordinates in [0, q_hf), and code that fills a coordinate reduces it first.

use core::ops::Add;
use core::ops::AddAssign;
use core::ops::Mul;
use core::ops::MulAssign;
use core::ops::Neg;
use core::ops::Sub;
use core::ops::SubAssign;

/// ML-DSA's prime q.
pub const Q: u32 = 8380417;
/// The constant of the reduction X^9 = NU. X^9 - 2 is irreducible modulo both primes: 3 divides each prime
/// less one, and 2 is not a cube.
pub const NU: u32 = 2;
/// The coordinates of an element.
pub const DF: usize = 9;
/// The words of an element as the transcript reads it: coordinate t is half-word t mod 2 of word t div 2.
pub const FW: usize = DF.div_ceil(2);

/// a b modulo q, for a and b below q.
#[inline(always)]
pub const fn mulq(a: u32, b: u32) -> u32 {
    mulm(a, b, Q)
}
/// a^e modulo q.
pub const fn powq(a: u32, e: u64) -> u32 {
    powm(a, e, Q)
}
/// The inverse of a modulo q, and zero for zero.
pub const fn invq(a: u32) -> u32 {
    invm(a, Q)
}

/// The prime q' of half 1: 2^23 - 2^17 + 1, so that 2^17 divides q' - 1.
pub const P2: u32 = 8_257_537;
/// FIPS 204's root of unity of order 512 modulo q.
pub const ZETA: u32 = 1753;
/// The primes of the two halves.
pub const PRIMES: [u32; 2] = [Q, P2];
/// The generator of the units modulo each half's prime. The key table's positions in a half are its powers
/// (aggregate-inner-proof.md, section 3).
pub const GENS: [u32; 2] = [10, 5];
/// a + b modulo m, for a and b below m.
#[inline(always)]
pub(crate) const fn addm(a: u32, b: u32, m: u32) -> u32 {
    let s = a + b;
    if s >= m { s - m } else { s }
}
/// a - b modulo m, for a and b below m.
#[inline(always)]
pub(crate) const fn subm(a: u32, b: u32, m: u32) -> u32 {
    if a >= b { a - b } else { a + m - b }
}
/// a b modulo m, for a and b below m.
#[inline(always)]
pub const fn mulm(a: u32, b: u32, m: u32) -> u32 {
    (a as u64 * b as u64 % m as u64) as u32
}
/// a^e modulo m.
pub const fn powm(mut a: u32, mut e: u64, m: u32) -> u32 {
    let mut r = 1 % m;
    a %= m;
    while e != 0 {
        if e & 1 != 0 {
            r = mulm(r, a, m);
        }
        a = mulm(a, a, m);
        e >>= 1;
    }
    r
}
/// The inverse of a modulo a prime m, and zero for zero.
pub const fn invm(a: u32, m: u32) -> u32 {
    powm(a, m as u64 - 2, m)
}

/// An element of F_M[X]/(X^9 - 2) for a prime M, by its coordinates, each in [0, M). G<Q> is half 0's field,
/// and G<P2> half 1's.
#[derive(Copy, Clone, Default, Debug, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct G<const M: u32>(pub [u32; DF]);
/// The field of half 0. Tables that hold values of either half use it to carry their coordinates.
pub type F = G<Q>;
impl<const M: u32> G<M> {
    /// Zero.
    pub const ZERO: Self = Self([0; DF]);
    /// One.
    pub const ONE: Self = {
        let mut a = [0; DF];
        a[0] = 1;
        Self(a)
    };
    /// The element whose coordinate 0 is x mod M and whose others are zero.
    pub const fn base(x: u32) -> Self {
        let mut a = [0; DF];
        a[0] = x % M;
        Self(a)
    }
    /// The element whose coordinates are DF integers reduced modulo M.
    pub fn from_ints(s: &[u64]) -> Self {
        Self(crate::boolean::arr::from_fn(|t| (s[t] % M as u64) as u32))
    }
    /// The element times X^v, for v < DF.
    #[inline]
    pub fn mul_x(self, v: usize) -> Self {
        Self(crate::boolean::arr::from_fn(|t| {
            if t >= v { self.0[t - v] } else { mulm(self.0[t + DF - v], NU, M) }
        }))
    }
}
impl<const M: u32> Add for G<M> {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(crate::boolean::arr::from_fn(|i| addm(self.0[i], o.0[i], M)))
    }
}
impl<const M: u32> Sub for G<M> {
    type Output = Self;
    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        Self(crate::boolean::arr::from_fn(|i| subm(self.0[i], o.0[i], M)))
    }
}
impl<const M: u32> Neg for G<M> {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}
impl<const M: u32> Mul for G<M> {
    type Output = Self;
    #[inline]
    // Each coordinate sums nine products below 2^47 before its one reduction.
    fn mul(self, o: Self) -> Self {
        let mut a = [0u64; DF];
        for t in 0..DF {
            for u in 0..DF {
                let (x, y) = (self.0[u] as u64, o.0[(t + DF - u) % DF] as u64);
                a[t] += x * if u <= t { y } else { y * NU as u64 };
            }
        }
        Self(crate::boolean::arr::map(a, |x| (x % M as u64) as u32))
    }
}
impl<const M: u32> Mul<u32> for G<M> {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: u32) -> Self {
        Self(crate::boolean::arr::map(self.0, |x| mulm(x, o % M, M)))
    }
}
impl<const M: u32> AddAssign for G<M> {
    #[inline(always)]
    fn add_assign(&mut self, o: Self) {
        *self = *self + o
    }
}
impl<const M: u32> SubAssign for G<M> {
    #[inline(always)]
    fn sub_assign(&mut self, o: Self) {
        *self = *self - o
    }
}
impl<const M: u32> MulAssign for G<M> {
    #[inline(always)]
    fn mul_assign(&mut self, o: Self) {
        *self = *self * o
    }
}
impl<const M: u32> From<u32> for G<M> {
    #[inline(always)]
    fn from(x: u32) -> Self {
        Self::base(x)
    }
}
impl<const M: u32> core::iter::Sum for G<M> {
    fn sum<I: Iterator<Item = Self>>(i: I) -> Self {
        i.fold(Self::ZERO, |a, b| a + b)
    }
}
impl<const M: u32> core::iter::Product for G<M> {
    fn product<I: Iterator<Item = Self>>(i: I) -> Self {
        i.fold(Self::ONE, |a, b| a * b)
    }
}

/// The words of the elements, FW each, as the transcript reads them. The last half-word of each is zero.
pub fn pack(v: &[F]) -> Vec<u64> {
    v.iter()
        .flat_map(|f| {
            crate::boolean::arr::from_fn::<u64, FW, _>(|i| {
                f.0[2 * i] as u64 | (*f.0.get(2 * i + 1).unwrap_or(&0) as u64) << 32
            })
        })
        .collect()
}
