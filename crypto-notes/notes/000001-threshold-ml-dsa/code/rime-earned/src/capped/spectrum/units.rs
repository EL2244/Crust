//! Tests of the spectrum and the autocorrelation against direct sums.
#![allow(missing_docs)]
use super::*;

fn challenge(n: u64) -> Poly {
    mldsa::sample::sample_in_ball(&n.to_le_bytes(), 49)
}

fn the_spectrum_is_the_direct_sum_and_bounds_the_true_one() {
    let tables = Tables::new();
    for n in 0..200 {
        let c = challenge(n);
        let spec = Sparse::of(&c).spectrum(&tables);
        for t in 0..ROOTS {
            let (mut re, mut im, mut x, mut y) = (0i64, 0i64, 0f64, 0f64);
            for i in 0..256 {
                let (s, turn) = (i64::from(mldsa::ring::centre(c[i])), i * (2 * t + 1));
                re += s * i64::from(cosine(turn % 512));
                im += s * i64::from(cosine((turn + 384) % 512));
                x += s as f64 * (std::f64::consts::PI * turn as f64 / 256.0).cos();
                y += s as f64 * (std::f64::consts::PI * turn as f64 / 256.0).sin();
            }
            let (a, b) = (re.abs() + 49, im.abs() + 49);
            assert_eq!(i64::from(spec[t]), ((a * a + b * b) >> 40) + 1);
            let exact = 256.0 * (x * x + y * y);
            assert!(exact <= f64::from(spec[t]) && f64::from(spec[t]) < exact + 1.1);
        }
    }
}

fn the_autocorrelation_is_the_product_with_the_conjugate() {
    for n in 0..50 {
        let c = challenge(n);
        let mut conjugate = [0i32; 256];
        conjugate[0] = mldsa::ring::centre(c[0]);
        for i in 1..256 {
            conjugate[256 - i] = -mldsa::ring::centre(c[i]);
        }
        assert_eq!(Sparse::of(&c).auto()[..], mldsa::ring::challenge_times(&c, &conjugate)[..128]);
    }
}

pub const ALL: &[(&str, fn())] = &[
    (
        "the_spectrum_is_the_direct_sum_and_bounds_the_true_one",
        the_spectrum_is_the_direct_sum_and_bounds_the_true_one,
    ),
    (
        "the_autocorrelation_is_the_product_with_the_conjugate",
        the_autocorrelation_is_the_product_with_the_conjugate,
    ),
];
