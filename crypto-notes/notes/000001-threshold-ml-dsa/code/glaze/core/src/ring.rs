//! Arithmetic in R = R[X]/(X^256 + 1) for the latent and the nonce: real elements in fixed point (64 bits after the
//! point), integer elements, products, the adjoint and Newton's steps.
use crate::fixed;

/// Degree of the ring.
pub const N: usize = 256;
/// A real element, coefficients in fixed point.
pub type Real = [i128; N];
/// An integer element.
pub type Int = [i64; N];

/// The product of an integer element and a real one, exact in fixed point while the sums stay below 2^127.
pub fn mul_int(x: &Int, h: &Real) -> Real {
    let mut out = [0i128; N];
    for i in 0..N {
        let xi = x[i] as i128;
        for j in 0..N {
            let p = fixed::times(xi, h[j]);
            if i + j < N {
                out[i + j] += p;
            } else {
                out[i + j - N] -= p;
            }
        }
    }
    out
}

/// The product of two integer elements, exact.
pub fn mul_ints(a: &Int, b: &Int) -> [i128; N] {
    let mut out = [0i128; N];
    for i in 0..N {
        let ai = a[i] as i128;
        for j in 0..N {
            if i + j < N {
                out[i + j] += ai * b[j] as i128;
            } else {
                out[i + j - N] -= ai * b[j] as i128;
            }
        }
    }
    out
}

/// Bits after the point of a wide element.
pub const WIDE: u32 = 96;
/// A real element with 96 bits after the point, for coefficients below 2^31: the key's kappa^-1 and phi.
pub type Wide = [i128; N];

/// The product of two wide elements, each term rounded at 2^-96.
pub fn mul_wide(a: &Wide, b: &Wide) -> Wide {
    let mut out = [0i128; N];
    for i in 0..N {
        for j in 0..N {
            let p = fixed::mul_shift(a[i], b[j], WIDE);
            if i + j < N {
                out[i + j] += p;
            } else {
                out[i + j - N] -= p;
            }
        }
    }
    out
}

/// One of Newton's steps towards a^-1 on wide elements: x (2 - a x).
pub fn inverse_step_wide(a: &Wide, x: &Wide) -> Wide {
    let mut d = mul_wide(a, x);
    for v in d.iter_mut() {
        *v = -*v;
    }
    d[0] += 2i128 << WIDE;
    mul_wide(x, &d)
}

/// One of Newton's steps towards b^-1/2 on wide elements: r (3 - b r^2) / 2.
pub fn inverse_sqrt_step_wide(b: &Wide, r: &Wide) -> Wide {
    let mut d = mul_wide(b, &mul_wide(r, r));
    for v in d.iter_mut() {
        *v = -*v;
    }
    d[0] += 3i128 << WIDE;
    let mut out = mul_wide(r, &d);
    for v in out.iter_mut() {
        *v >>= 1;
    }
    out
}

/// The product of a sparse integer element c (few nonzero coefficients, such as a challenge) and an integer element,
/// exact.
pub fn mul_sparse(c: &Int, x: &Int) -> [i64; N] {
    let mut out = [0i64; N];
    for j in 0..N {
        let cj = c[j];
        if cj == 0 {
            continue;
        }
        for i in 0..N - j {
            out[i + j] += cj * x[i];
        }
        for i in N - j..N {
            out[i + j - N] -= cj * x[i];
        }
    }
    out
}

/// The adjoint a*(X) = a(X^-1): coefficient 0 stays and coefficient i becomes -a_(256 - i).
pub fn adjoint_int(a: &Int) -> Int {
    let mut out = [0i64; N];
    out[0] = a[0];
    for i in 1..N {
        out[i] = -a[N - i];
    }
    out
}

/// a - b.
pub fn sub(a: &Real, b: &Real) -> Real {
    let mut out = [0i128; N];
    for i in 0..N {
        out[i] = a[i] - b[i];
    }
    out
}
