//! Elements of R[X]/(X^256 + 1) at the roots in floating point, for tests that measure.
#![allow(dead_code)]
use core::f64::consts::PI;

const N: usize = 256;

fn angle(k: usize, i: usize) -> f64 {
    PI * ((2 * k + 1) * i % (2 * N)) as f64 / N as f64
}

/// Values at the roots exp(i pi (2k + 1) / 256), k = 0..255: the real and imaginary parts.
pub fn values(a: &[f64; N]) -> ([f64; N], [f64; N]) {
    let part = |f: fn(f64) -> f64| core::array::from_fn(|k| (0..N).map(|i| a[i] * f(angle(k, i))).sum());
    (part(f64::cos), part(f64::sin))
}

/// The coefficients of the self-adjoint element whose value at root k is v[k] (real values, v[k] = v[255 - k]).
pub fn from_real_values(v: &[f64; N]) -> [f64; N] {
    core::array::from_fn(|i| (0..N).map(|k| v[k] * angle(k, i).cos()).sum::<f64>() / N as f64)
}

/// Coefficients with this many bits after the point, as floats.
pub fn floats(a: &[i128; N], bits: i32) -> [f64; N] {
    a.map(|x| x as f64 / 2f64.powi(bits))
}

/// The inverse of floats.
pub fn fixed(a: &[f64; N], bits: i32) -> [i128; N] {
    a.map(|x| (x * 2f64.powi(bits)) as i128)
}
