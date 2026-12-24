//! The NTT mod P: a polynomial of Z[X]/(X^256 + 1) as its values at psi^(2k + 1) for k from 0 to 255, its slots.
//! Products of polynomials are products of slots, and slot k of the conjugate a* is slot 255 - k of a. The maps act on
//! shares, so they branch on no value.
#[cfg(not(lean))]
use std::sync::LazyLock;

use crate::field::Fp;

/// The number of coefficients, and of slots.
pub const N: usize = 256;
/// psi = 7^((P - 1)/512), a root of unity of order 512.
pub const PSI: u64 = 11_602_859_195_429;

/// The powers that the maps take. The twist by psi^i turns the negacyclic transform into a cyclic one on psi^2.
pub struct Roots {
    twist: [Fp; N],
    /// psi^-i/256, which undoes the twist and the factor of the inverse.
    untwist: [Fp; N],
    /// psi^(2j) and psi^(-2j) for j below 128.
    omega: [Fp; N / 2],
    omega_inverse: [Fp; N / 2],
}

/// first, first x, first x^2 and so on.
fn powers<const C: usize>(x: Fp, first: Fp) -> [Fp; C] {
    let mut out = [first; C];
    for i in 1..C {
        out[i] = out[i - 1] * x;
    }
    out
}

fn roots() -> Roots {
    let psi = Fp::from_i64(PSI as i64);
    let omega = psi * psi;
    Roots {
        twist: powers(psi, Fp::ONE),
        untwist: powers(psi.inv(), Fp::from_i64(N as i64).inv()),
        omega: powers(omega, Fp::ONE),
        omega_inverse: powers(omega.inv(), Fp::ONE),
    }
}

/// The powers, formed at their first use.
#[cfg(not(lean))]
pub static ROOTS: LazyLock<Roots> = LazyLock::new(roots);

/// The eight bits of i in the other order.
fn reversed(i: usize) -> usize {
    let j = (i & 0x0f) << 4 | i >> 4;
    let j = (j & 0x33) << 2 | j >> 2 & 0x33;
    (j & 0x55) << 1 | j >> 1 & 0x55
}

/// Values i and reversed(i) change places.
fn permute(x: &mut [Fp]) {
    for i in 0..N {
        let j = reversed(i);
        if i < j {
            x.swap(i, j);
        }
    }
}

/// Joins two transforms of order len into one of order 2 len.
fn butterflies(x: &mut [Fp], start: usize, len: usize, step: usize, roots: &[Fp; N / 2]) {
    for j in 0..len {
        let (a, t) = (x[start + j], x[start + len + j] * roots[j * step]);
        x[start + j] = a + t;
        x[start + len + j] = a - t;
    }
}

fn layer(x: &mut [Fp], len: usize, roots: &[Fp; N / 2]) {
    let step = N / (2 * len);
    for block in 0..step {
        butterflies(x, 2 * len * block, len, step, roots);
    }
}

/// The cyclic transform of order 256, in place: value k becomes the sum over i of x_i root^(ik).
fn cyclic(x: &mut [Fp], roots: &[Fp; N / 2]) {
    permute(x);
    let mut len = 1;
    while len < N {
        layer(x, len, roots);
        len *= 2;
    }
}

fn scale(x: &mut [Fp], by: &[Fp; N]) {
    for i in 0..N {
        x[i] = x[i] * by[i];
    }
}

/// The slots of one polynomial, in place.
pub fn forward(a: &mut [Fp]) {
    assert!(a.len() == N, "a polynomial has 256 coefficients");
    let roots = table!(ROOTS, roots);
    scale(a, &roots.twist);
    cyclic(a, &roots.omega);
}

/// The coefficients of one polynomial from its slots, in place.
pub fn inverse(a: &mut [Fp]) {
    assert!(a.len() == N, "a polynomial has 256 slots");
    let roots = table!(ROOTS, roots);
    cyclic(a, &roots.omega_inverse);
    scale(a, &roots.untwist);
}

/// The slots of each polynomial of a vector.
pub fn forward_each(x: &mut [Fp]) {
    for b in 0..x.len() / N {
        forward(&mut x[N * b..N * (b + 1)]);
    }
}

/// The coefficients of each polynomial of a vector.
pub fn inverse_each(x: &mut [Fp]) {
    for b in 0..x.len() / N {
        inverse(&mut x[N * b..N * (b + 1)]);
    }
}

/// The conjugate a*(X) = a(X^-1), on coefficients.
#[cfg(any(test, feature = "testing"))]
pub fn conj<T: Copy + core::ops::Neg<Output = T>>(a: &[T]) -> Vec<T> {
    (0..N).map(|i| if i == 0 { a[0] } else { -a[N - i] }).collect()
}

#[cfg(test)]
pub(crate) mod tests;
