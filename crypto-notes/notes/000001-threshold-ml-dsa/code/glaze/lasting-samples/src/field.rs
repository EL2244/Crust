//! The field K = F_P[X] / (X^5 - 2).
use core::ops::{Add, Mul, Neg, Sub};
use moulin_core::field::Fp;

/// An element, lowest coefficient first.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct K(pub [Fp; 5]);

impl zeroize::DefaultIsZeroes for K {}

impl K {
    /// 0.
    pub const ZERO: K = K([Fp::ZERO; 5]);

    /// The element of the base field.
    pub fn of(x: Fp) -> K {
        K([x, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    /// The product with an element of the base field.
    pub fn scale(self, x: Fp) -> K {
        let mut out = self;
        for i in 0..5 {
            out.0[i] = out.0[i] * x;
        }
        out
    }
}

impl Add for K {
    type Output = K;
    fn add(mut self, b: K) -> K {
        for i in 0..5 {
            self.0[i] = self.0[i] + b.0[i];
        }
        self
    }
}

impl Sub for K {
    type Output = K;
    fn sub(mut self, b: K) -> K {
        for i in 0..5 {
            self.0[i] = self.0[i] - b.0[i];
        }
        self
    }
}

impl Neg for K {
    type Output = K;
    fn neg(self) -> K {
        K::ZERO - self
    }
}

impl Mul for K {
    type Output = K;
    #[inline]
    fn mul(self, b: K) -> K {
        let mut out = [Fp::ZERO; 5];
        for e in 0..5 {
            out[e] = coefficient(&self.0, &b.0, e);
        }
        K(out)
    }
}

/// Coefficient e of a product.
#[inline(always)]
fn coefficient(a: &[Fp; 5], b: &[Fp; 5], e: usize) -> Fp {
    // At most nine products below 2^88.
    let mut sum = 0u128;
    for i in 0..5 {
        let term = a[i].times(b[(e + 5 - i) % 5]);
        sum = sum.wrapping_add(if i <= e { term } else { term << 1 });
    }
    Fp::reduce_wide(sum)
}
