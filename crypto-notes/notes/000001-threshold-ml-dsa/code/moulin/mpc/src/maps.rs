//! The public linear maps that a program applies to shared vectors, each with its transpose for the final check.
use moulin_core::dist::TOP_BITS;
use moulin_core::field::{Fp, P};
use moulin_core::hadamard::{ORDER, PAL, PALEY, SYLVESTER, sylvester};
use moulin_core::ntt::{N, forward, inverse};
use moulin_core::secret::Secret;

/// The sets of the seven top bits of a mask, each written as a number.
pub const SETS: usize = 1 << TOP_BITS;

/// A linear map mod P that acts in place on whole blocks of a vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Map {
    /// From the coefficients of each polynomial to its values at the roots of X^256 + 1.
    Ntt,
    /// From these values back to the coefficients.
    InverseNtt,
    /// The Hadamard matrix of order 11,264 that mixes the entries of a block of nonces.
    Hadamard,
    /// From the products of all sets of seven bits to the indicators [the bits read j].
    OneHot,
}

impl Map {
    /// Applies the map in place.
    pub fn apply(self, x: &mut [Fp]) {
        match self {
            Self::Ntt => transform(x, true),
            Self::InverseNtt => transform(x, false),
            Self::Hadamard => hadamard(x, false),
            Self::OneHot => one_hot(x),
        }
    }

    /// With V the matrix of the transform and R the reversal of the slots, V^T = 256 V^-1 R, since the roots come in
    /// inverse pairs.
    pub fn transpose(self, x: &mut [Fp]) {
        match self {
            Self::Ntt => {
                reverse_and_scale(x, Fp::from_i64(N as i64));
                transform(x, false);
            }
            Self::InverseNtt => {
                transform(x, true);
                reverse_and_scale(x, Fp::from_i64(N as i64).inv());
            }
            Self::Hadamard => hadamard(x, true),
            Self::OneHot => one_hot_transposed(x),
        }
    }
}

fn transform(x: &mut [Fp], to_slots: bool) {
    for b in 0..x.len() / N {
        if to_slots {
            forward(&mut x[N * b..N * b + N]);
        } else {
            inverse(&mut x[N * b..N * b + N]);
        }
    }
}

fn reverse_and_scale(x: &mut [Fp], scale: Fp) {
    for b in 0..x.len() / N {
        for k in 0..N / 2 {
            let (low, high) = (x[N * b + k], x[N * b + N - 1 - k]);
            x[N * b + k] = high * scale;
            x[N * b + N - 1 - k] = low * scale;
        }
    }
}

/// A multiple of P that lifts every mixed entry above 0 and keeps it below 2^60.
const LIFT: i64 = (P << 15) as i64;

/// Adds sign times run b of x to run a of out.
fn add_run(out: &mut [i64], a: usize, sign: i64, x: &[i64], b: usize) {
    let (sums, run) = (&mut out[SYLVESTER * a..SYLVESTER * (a + 1)], &x[SYLVESTER * b..SYLVESTER * (b + 1)]);
    for i in 0..SYLVESTER {
        sums[i] = sums[i].wrapping_add(sign.wrapping_mul(run[i]));
    }
}

/// The Kronecker product of Paley's matrix of order 44, or its transpose, with Sylvester's of order 256, which is
/// symmetric. It works on centred integers, whose sums of 11,264 terms stay below 2^57.
fn hadamard(x: &mut [Fp], transposed: bool) {
    assert!(x.len() == ORDER, "a block has 11,264 entries");
    let (mut held, mut out) = (Secret::new(vec![0i64; ORDER]), Secret::new(vec![0i64; ORDER]));
    for i in 0..ORDER {
        held[i] = x[i].centred();
    }
    sylvester(&mut held);
    for a in 0..PALEY {
        for b in 0..PALEY {
            add_run(&mut out, a, if transposed { PAL[b][a] } else { PAL[a][b] }, &held, b);
        }
    }
    for i in 0..ORDER {
        x[i] = Fp::reduce(out[i].wrapping_add(LIFT) as u64);
    }
}

/// [the bits read j] is the sum over the sets S that hold j of (-1)^(|S| - |j|) times the product of S.
fn one_hot(x: &mut [Fp]) {
    assert!(x.len() == SETS, "one value for each set of seven bits");
    for i in 0..TOP_BITS {
        let bit = 1 << i;
        for set in 0..SETS {
            if set & bit == 0 {
                x[set] = x[set] - x[set | bit];
            }
        }
    }
}

fn one_hot_transposed(x: &mut [Fp]) {
    assert!(x.len() == SETS, "one value for each set of seven bits");
    for i in 0..TOP_BITS {
        let bit = 1 << i;
        for set in 0..SETS {
            if set & bit == 0 {
                x[set | bit] = x[set | bit] - x[set];
            }
        }
    }
}

#[cfg(test)]
mod tests;
