//! Tests of Factor against floats and at the ends of its range.
#![allow(missing_docs)]
use super::*;

/// The logarithm of the determinant of a positive definite matrix, in floats.
pub(crate) fn ln_det(a: &[f64], n: usize) -> Option<f64> {
    let (mut l, mut sum) = (vec![0.0; n * n], 0.0);
    for i in 0..n {
        for j in 0..=i {
            let v = a[n * i + j] - (0..j).map(|k| l[n * i + k] * l[n * j + k]).sum::<f64>();
            if i > j {
                l[n * i + j] = v / l[n * j + j];
            } else if v <= 0.0 {
                return None;
            } else {
                l[n * i + i] = v.sqrt();
                sum += v.ln();
            }
        }
    }
    Some(sum)
}
/// 2^59 on the diagonal and x beside it, with the least eigenvalue 2^59 - 2 x cos(pi / (n + 1)).
fn band(n: usize, x: i64) -> Vec<i64> {
    (0..n * n).map(|p| [1 << 59, x, 0][(p / n).abs_diff(p % n).min(2)]).collect()
}

fn the_factor_meets_floats_and_refuses_just_past_the_edge() {
    let n = 40;
    let edge = 2f64.powi(58) / (std::f64::consts::PI / (n as f64 + 1.0)).cos();
    let a = band(n, (edge * 0.999) as i64);
    let found: f64 = factor(&a, n).unwrap().iter().map(|&d| 2.0 * (d as f64).ln()).sum();
    let want = ln_det(&a.iter().map(|&x| x as f64).collect::<Vec<_>>(), n).unwrap();
    assert!((found - want).abs() < 1e-4);
    assert!(factor(&band(n, (edge * 0.99999) as i64), n).is_some());
    assert!(factor(&band(n, (edge * 1.00001) as i64), n).is_none());
}

fn a_long_row_is_refused_before_its_norm_overflows() {
    // Nine pivots of 2^20, and a last row whose first entries in the factor are 2^30 or 2^28.
    for (x, fine) in [(1 << 50, false), (1 << 48, true)] {
        let entry = |p: usize| [[0, 1 << 40], [x, 1 << 60]][p / 90][usize::from(p / 10 == p % 10)];
        assert_eq!(factor(&(0..100).map(entry).collect::<Vec<i64>>(), 10).is_some(), fine);
    }
}

fn entries_at_the_ends_of_the_range_are_refused_with_no_overflow() {
    let top = 1i64 << 60;
    assert!(factor(&[top, 0, 0, top], 2).is_some());
    assert!(factor(&[top, 0, top, top], 2).is_none());
    assert!(factor(&[1 << 40, 0, -top, top], 2).is_none());
    assert!(factor(&[(1 << 40) - 1], 1).is_none() && factor(&[-2 * top], 1).is_none());
    // A refused row ends the work, whatever the rows below it hold.
    assert!(factor(&[(1 << 40) - 1, 0, 0, top], 2).is_none());
    assert!(factor(&[top, 0, 0, top, top, 0, 0, 0, top], 3).is_none());
}

pub const ALL: &[(&str, fn())] = &[
    (
        "the_factor_meets_floats_and_refuses_just_past_the_edge",
        the_factor_meets_floats_and_refuses_just_past_the_edge,
    ),
    ("a_long_row_is_refused_before_its_norm_overflows", a_long_row_is_refused_before_its_norm_overflows),
    (
        "entries_at_the_ends_of_the_range_are_refused_with_no_overflow",
        entries_at_the_ends_of_the_range_are_refused_with_no_overflow,
    ),
];
