//! The values are 64-bit integers. Each product is brought back to its centred residue modulo P, with
//! no branch.
use crate::field::P;

/// 2^106 / P, rounded down.
const RECIPROCAL: i64 = ((1u128 << 106) / P as u128) as i64;
const HALF: i64 = (P as i64 - 1) / 2;

/// The residue of x mod P that lies in -(P - 1)/2 to (P - 1)/2, for |x| < 2^95. The estimate of x/P errs by less
/// than 1, so one step up or down remains.
#[inline(always)]
fn centred(x: i128) -> i64 {
    let scaled = ((x >> 40) as i64 as i128).wrapping_mul(RECIPROCAL as i128);
    let quotient = (scaled.wrapping_add(1 << 65) >> 66) as i64;
    let near = (x as i64).wrapping_sub(quotient.wrapping_mul(P as i64));
    let near = near.wrapping_sub(P as i64 & (HALF.wrapping_sub(near) >> 63));
    near.wrapping_add(P as i64 & (near.wrapping_add(HALF) >> 63))
}

/// An integer of size below 2^53.
#[derive(Clone, Copy, Default)]
pub struct Held(i64);

impl Held {
    pub const ZERO: Self = Self(0);

    #[inline(always)]
    pub fn of(x: i64) -> Self {
        Self(x)
    }

    #[inline(always)]
    pub fn integer(self) -> i64 {
        self.0
    }

    /// The centred residue of the product modulo P, for |ab| < 2^51 P.
    #[inline(always)]
    pub fn times(self, o: Self) -> Self {
        Self(centred((self.0 as i128).wrapping_mul(o.0 as i128)))
    }

    /// The centred residue modulo P, in -(P - 1)/2 to (P - 1)/2.
    #[inline(always)]
    pub fn least(self) -> Self {
        Self(centred(self.0 as i128))
    }
}

impl core::ops::Add for Held {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(self.0.wrapping_add(o.0))
    }
}

impl core::ops::Sub for Held {
    type Output = Self;
    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        Self(self.0.wrapping_sub(o.0))
    }
}
