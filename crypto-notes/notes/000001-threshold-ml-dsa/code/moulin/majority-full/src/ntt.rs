//! Number-theoretic transform modulo P on Z\[X\]/(X^256 + 1). A polynomial is listed by its values at the roots
//! psi^(2k + 1) for k = 0 to 255, in the natural order of k, so that products of polynomials become products
//! value by value. The transforms act on public values and on a party's shares alike, and branch on no value.
//! Value k of the conjugate a* is value 255 - k of a.
use crate::field::Fp;

/// The number of coefficients of a polynomial, which is also the number of its NTT values.
pub const N: usize = 256;
/// psi = 7^((P - 1)/512), a root of unity of order 512 modulo P.
pub const PSI: u64 = 11_602_859_195_429;

/// The powers that the transforms use. The twist by psi^i turns the negacyclic transform into a cyclic one of
/// order 256, whose root is omega = psi^2.
pub struct Roots {
    twist: [Fp; N],
    /// psi^-i/256, which undoes the twist and the factor 256 of the cyclic inverse.
    untwist: [Fp; N],
    /// omega^j and omega^-j for j < 128.
    omega: [Fp; N / 2],
    inverse: [Fp; N / 2],
}

/// Returns first, first x, first x^2 and so on.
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
        inverse: powers(omega.inv(), Fp::ONE),
    }
}

pub static ROOTS: std::sync::LazyLock<Roots> = std::sync::LazyLock::new(roots);

/// The eight low bits of i in reverse order, for i below 256.
fn reversed(i: usize) -> usize {
    let j = (i & 0x0f) << 4 | i >> 4;
    let j = (j & 0x33) << 2 | j >> 2 & 0x33;
    (j & 0x55) << 1 | j >> 1 & 0x55
}

/// Swaps value i and value reversed(i), the bit-reversal permutation that precedes the butterflies.
fn permute(x: &mut [Fp]) {
    for i in 0..N {
        let j = reversed(i);
        if i < j {
            x.swap(i, j);
        }
    }
}

/// Joins the two transforms of order len that begin at start into one of order 2 len.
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

/// The cyclic transform of order 256 on the root whose powers are given, in place and in natural order: value
/// k becomes the sum over i of x_i root^(ik).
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

/// Replaces the coefficients of one polynomial by its NTT values, in place.
pub fn forward(a: &mut [Fp]) {
    assert!(a.len() == N, "a polynomial has 256 coefficients");
    let roots = table!(ROOTS, roots);
    scale(a, &roots.twist);
    cyclic(a, &roots.omega);
}

/// Replaces the NTT values of one polynomial by its coefficients, in place.
pub fn inverse(a: &mut [Fp]) {
    assert!(a.len() == N, "a polynomial has 256 slots");
    let roots = table!(ROOTS, roots);
    cyclic(a, &roots.inverse);
    scale(a, &roots.untwist);
}

/// Applies `forward` to each polynomial of a vector.
pub fn forward_each(x: &mut [Fp]) {
    for b in 0..x.len() / N {
        forward(&mut x[N * b..N * (b + 1)]);
    }
}

/// Applies `inverse` to each polynomial of a vector.
pub fn inverse_each(x: &mut [Fp]) {
    for b in 0..x.len() / N {
        inverse(&mut x[N * b..N * (b + 1)]);
    }
}
