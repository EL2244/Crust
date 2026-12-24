//! The extension fields in which coins lie: F_P[Z]/(Z^N - 7) and F_q[Z]/(Z^N - 5). They are fields for each power of 2,
//! since 7 and 5 are no squares and both primes are 1 mod 4.
use core::ops::{Add, Mul, Sub};

use moulin_core::field::{Element, Fp, Fq, Scalar};

use crate::suite::{D, DQ};

/// An element of the extension of degree N, with the coefficient of Z^0 first.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Ext<F, const N: usize>(pub [F; N]);

/// The field of the check's coins mod P.
pub type K = Ext<Fp, D>;
/// The field of the check's coin mod q.
pub type Kq = Ext<Fq, DQ>;

impl<F: Scalar, const N: usize> Default for Ext<F, N> {
    fn default() -> Self {
        Self::ZERO
    }
}

impl<F: Scalar, const N: usize> zeroize::DefaultIsZeroes for Ext<F, N> {}

impl<F: Scalar, const N: usize> Ext<F, N> {
    /// The element 0.
    pub const ZERO: Self = Self::of(F::ZERO);
    /// The element 1.
    pub const ONE: Self = Self::of(F::ONE);

    /// An element of the prime field.
    pub const fn of(x: F) -> Self {
        let mut values = [F::ZERO; N];
        values[0] = x;
        Self(values)
    }

    /// Element i of a row of values, N to an element.
    pub fn at(values: &[F], i: usize) -> Self {
        let mut out = Self::ZERO;
        out.0.copy_from_slice(&values[N * i..N * (i + 1)]);
        out
    }

    /// The product with an element of the prime field.
    #[inline(always)]
    pub fn scale(mut self, x: F) -> Self {
        for c in 0..N {
            self.0[c] = self.0[c] * x;
        }
        self
    }

    /// The matrix of the product with self, which serves many products by one element.
    pub fn matrix(self) -> [[F; N]; N] {
        let (mut matrix, w) = ([[F::ZERO; N]; N], F::small(if F::MODULUS == Fp::MODULUS { 7 } else { 5 }));
        for n in 0..N * N {
            let (c, s) = (n / N, n % N);
            matrix[c][s] = if s <= c { self.0[c - s] } else { w * self.0[N + c - s] };
        }
        matrix
    }

    /// The product with the element whose matrix this is.
    #[inline(always)]
    pub fn under(self, matrix: &[[F; N]; N]) -> Self {
        let mut product = [F::ZERO; N];
        for c in 0..N {
            product[c] = F::dot(&matrix[c], &self.0);
        }
        Self(product)
    }

    /// self^e, for a public e.
    pub fn pow(self, e: u64) -> Self {
        let mut power = Self::ONE;
        for back in 0..64 {
            power = power * power;
            if e >> (63 - back) & 1 == 1 {
                power = power * self;
            }
        }
        power
    }

    /// The inverse of a public element, and 0 for 0. Each step multiplies by a conjugate, which halves the degree.
    pub fn inv(self) -> Self {
        let (mut above, mut left, mut step) = (Self::ONE, self, 1);
        while step < N {
            let mut other = left;
            for c in 0..N {
                if c / step % 2 == 1 {
                    other.0[c] = -other.0[c];
                }
            }
            above = above * other;
            left = left * other;
            step *= 2;
        }
        above.scale(left.0[0].inv())
    }
}

impl<F: Scalar, const N: usize> Add for Ext<F, N> {
    type Output = Self;
    #[inline(always)]
    fn add(mut self, o: Self) -> Self {
        for c in 0..N {
            self.0[c] = self.0[c] + o.0[c];
        }
        self
    }
}

impl<F: Scalar, const N: usize> Sub for Ext<F, N> {
    type Output = Self;
    fn sub(mut self, o: Self) -> Self {
        for c in 0..N {
            self.0[c] = self.0[c] - o.0[c];
        }
        self
    }
}

impl<F: Scalar, const N: usize> Mul for Ext<F, N> {
    type Output = Self;
    fn mul(self, o: Self) -> Self {
        o.under(&self.matrix())
    }
}

impl<F: Scalar, const N: usize> Element<F> for Ext<F, N> {
    const DEGREE: usize = N;

    fn zero() -> Self {
        Self::ZERO
    }

    fn one() -> Self {
        Self::ONE
    }

    fn read(values: &[F], i: usize) -> Self {
        Self::at(values, i)
    }

    fn value(&self, c: usize) -> F {
        self.0[c]
    }

    fn values(&self) -> &[F] {
        &self.0
    }
}
