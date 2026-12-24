//! Tests of fixed point against floats.
#![allow(missing_docs)]
use super::*;

fn real(x: u128) -> f64 {
    x as f64 / ONE as f64
}

fn one_is_neutral_and_products_round_down() {
    for x in [0, 1, ONE - 1, ONE, ONE + 12345, u128::MAX, 0x1234_5678_9abc_def0_0fed_cba9_8765_4321] {
        assert_eq!(mul(x, ONE), x);
        assert_eq!(mul(ONE, x), x);
    }
    assert_eq!(mul(ONE - 1, ONE - 1), ONE - 4);
}

fn exp_meets_floats_and_its_halves_multiply_to_one() {
    for i in 0..70u128 {
        let y = ONE / 100 * i;
        let (up, down) = exp_both(y >> 4, 4, 5);
        assert!((real(up) / real(y).exp() - 1.0).abs() < 1e-15);
        assert_eq!(down, exp_down(y >> 4, 4, 5));
        assert!(mul(up, down).abs_diff(ONE) < 1 << 52);
        // The control: a series of lower degree misses this bound.
        let (a, b) = exp_both(y >> 4, 4, 2);
        assert!(i < 20 || mul(a, b).abs_diff(ONE) > 1 << 52);
    }
}

pub const ALL: &[(&str, fn())] = &[
    ("one_is_neutral_and_products_round_down", one_is_neutral_and_products_round_down),
    ("exp_meets_floats_and_its_halves_multiply_to_one", exp_meets_floats_and_its_halves_multiply_to_one),
];
