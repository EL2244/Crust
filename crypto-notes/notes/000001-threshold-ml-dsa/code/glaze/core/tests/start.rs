//! The starts of Newton's steps.
#[path = "common/reals.rs"]
mod reals;

use glaze::key::{start_reciprocal, start_root};
use glaze::ring::{N, Wide};

/// The largest distance from 1 of the values of x times those of a^(1 / power).
fn off_one(a: &Wide, x: &Wide, power: f64) -> f64 {
    let (v, w) = (reals::values(&reals::floats(a, 96)).0, reals::values(&reals::floats(x, 96)));
    (0..N).map(|k| (v[k].powf(1.0 / power) * w.0[k] - 1.0).abs() + w.1[k].abs()).fold(0.0, f64::max)
}

/// The starts have the 21 bits that the proofs ask, and two more, on values from 2^-11 (for the root 2^-19) to 2.5
/// at the roots: spread over the range, at its ends, and with one root at the low end.
#[test]
fn starts_have_21_bits() {
    let mut draw = glaze::draw::Draw::new("glaze/test", &[b"starts"]);
    for kind in 0..80 {
        let (root, high) = (kind >= 40, 2.5f64);
        let low = 2f64.powi(if root { -19 } else { -11 });
        let mut v = [0f64; N];
        for k in 0..N / 2 {
            let u = draw.below(1 << 30) as f64 / (1u64 << 30) as f64;
            let ends = |first: bool| if first { low } else { high };
            v[k] = [low + u * (high - low), low * (high / low).powf(u), ends(u < 0.5), ends(k == kind)]
                [kind % 4];
            v[N - 1 - k] = v[k];
        }
        let mut a = reals::fixed(&reals::from_real_values(&v), 96);
        // A part that is not self-adjoint moves only the imaginary parts of the values.
        (a[3], a[N - 3], a[N / 2]) = (a[3] + (1 << 80), a[N - 3] + (1 << 80), 1 << 80);
        let (mut x, power) = if root { (start_root(&a), 2.0) } else { (start_reciprocal(&a), 1.0) };
        assert!(off_one(&a, &x, power) < 2f64.powi(-23));
        // Control: a start that is off by 2^-20 fails.
        x = x.map(|c| c + (c >> 20));
        assert!(off_one(&a, &x, power) > 2f64.powi(-21));
    }
}

/// Values above 4 count as 4, values below 2^-20 give zero, and no input overflows.
#[test]
fn starts_return_on_all_inputs() {
    let constant = |x: i128| core::array::from_fn(|i| if i == 0 { x } else { 0 });
    let near =
        |a: Wide, bits: u32| (a[0] - (1 << bits)).abs() < 1 << (bits - 40) && a[1].abs() < 1 << (bits - 40);
    for (x, root, reciprocal) in [(1 << 76, 106, 116), (1 << 98, 95, 94), (i128::MAX, 95, 94)] {
        assert!(near(start_root(&constant(x)), root) && near(start_reciprocal(&constant(x)), reciprocal));
    }
    // The value at the first root is near 6.
    let mut high = constant(1 << 98);
    (high[1], high[N - 1]) = (1 << 96, -1 << 96);
    assert!((reals::values(&reals::floats(&start_root(&high), 96)).0[0] - 0.5).abs() < 1e-9);
    for x in [i128::MIN, 0, (1 << 76) - 1] {
        assert!(start_root(&constant(x)) == [0; N] && start_reciprocal(&constant(x)) == [0; N]);
    }
    for signs in [0, 1, 2, 3, 5] {
        let a =
            core::array::from_fn(|i| if (i * signs) % 7 < 4 && i < N / 2 { i128::MAX } else { i128::MIN });
        for x in [start_root(&a), start_reciprocal(&a)] {
            assert!(x.iter().all(|c| c.abs() <= 1 << 117));
        }
    }
}
