//! Tests of the arithmetic modulo p'.
#![allow(missing_docs)]
use super::*;

pub fn reduction_is_the_remainder_and_inverses_invert() {
    assert!((2..1025).all(|d| PRIME % d != 0));
    let words = crate::units::stream(b"prime", 8 * 50_000);
    let drawn = words.chunks(8).enumerate().map(|(i, b)| crate::pack::number(b, 0) >> (i % 64));
    for x in drawn.chain([0, 1, P - 1, P, P + 1, 2 * P - 1, 2 * P, 1 << 20, u64::MAX, u64::MAX - 1]) {
        assert_eq!(u64::from(reduce(x)), x % P);
        let s = (x >> 2) as i64 - (1 << 61) + 1;
        assert_eq!(i64::from(reduce_signed(s)), s.rem_euclid(P as i64));
    }
    assert_eq!(mul(PRIME - 1, PRIME - 1), 1);
    assert!([1, 2, 3, 24, 1000, PRIME - 1].iter().all(|&x| mul(x, inverse(x)) == 1));
}
