//! Integers of any size, from the crate num-bigint.
use num_bigint::BigInt;
use num_bigint::Sign;

/// An integer.
pub(crate) struct Big(BigInt);

pub(crate) fn big(x: u64) -> Big {
    Big(BigInt::from(x))
}
pub(crate) fn copy(a: &Big) -> Big {
    Big(a.0.clone())
}
pub(crate) fn add(a: &Big, b: &Big) -> Big {
    Big(&a.0 + &b.0)
}
pub(crate) fn sub(a: &Big, b: &Big) -> Big {
    Big(&a.0 - &b.0)
}
pub(crate) fn mul(a: &Big, b: &Big) -> Big {
    Big(&a.0 * &b.0)
}
/// a 2^e.
pub(crate) fn shl(a: &Big, e: usize) -> Big {
    Big(&a.0 << e)
}
/// a / 2^e, rounded down.
pub(crate) fn shr(a: &Big, e: usize) -> Big {
    Big(&a.0 >> e)
}
/// a / b, rounded towards zero. Panics if b is zero.
pub(crate) fn quotient(a: &Big, b: &Big) -> Big {
    Big(&a.0 / &b.0)
}
/// What the quotient leaves, with the sign of a. Panics if b is zero.
pub(crate) fn remainder(a: &Big, b: &Big) -> Big {
    Big(&a.0 % &b.0)
}
/// -1, 0 or 1.
pub(crate) fn sign(a: &Big) -> i8 {
    match a.0.sign() {
        Sign::Minus => -1,
        Sign::NoSign => 0,
        Sign::Plus => 1,
    }
}
/// a as a word. Panics unless 0 <= a < 2^128.
pub(crate) fn word(a: &Big) -> u128 {
    u128::try_from(&a.0).expect("a weight is not negative")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(x: i64) -> Big {
        Big(BigInt::from(x))
    }

    /// The cases of Refine.Gauss.integers, which the Lean models of these calls meet too.
    #[test]
    fn signs_and_edges() {
        let same = |a: Big, b: i64| assert_eq!(a.0, BigInt::from(b));
        for (a, b, q, r) in [(7, 2, 3, 1), (-7, 2, -3, -1), (7, -2, -3, 1), (-7, -2, 3, -1), (-6, 2, -3, 0)] {
            same(quotient(&int(a), &int(b)), q);
            same(remainder(&int(a), &int(b)), r);
        }
        for (a, e, down) in [(5, 1, 2), (-5, 1, -3), (-4, 2, -1), (-1, 250, -1)] {
            same(shr(&int(a), e), down);
        }
        same(shr(&shl(&int(-3), 200), 199), -6);
        same(sub(&mul(&int(-3), &int(5)), &add(&big(2), &copy(&int(-9)))), -8);
        assert_eq!([sign(&int(-3)), sign(&int(0)), sign(&int(3))], [-1, 0, 1]);
        assert_eq!(word(&sub(&shl(&big(1), 128), &big(1))), u128::MAX);
    }

    #[test]
    fn the_partial_calls_panic() {
        let panics = |f: fn()| assert!(std::panic::catch_unwind(f).is_err());
        panics(|| drop(quotient(&int(1), &int(0))));
        panics(|| drop(remainder(&int(1), &int(0))));
        panics(|| _ = word(&int(-1)));
        panics(|| _ = word(&shl(&big(1), 128)));
    }
}
