//! The cyclic NTT mod P for lengths that are powers of two, up to 2^17. The forward map leaves its values in an order of
//! its own, which products of slots do not read and the backward map undoes.
use moulin_core::field::{Fp, P};

/// The largest length, since 2^17 is the power of two in P - 1.
pub const LONGEST: usize = 1 << 17;

/// The roots for one length. At every layer block i splits X^(2m) - s^2 into X^m - s and X^m + s, for s the i-th root.
pub struct Transform {
    roots: Vec<Fp>,
    inverses: Vec<Fp>,
}

/// The roots of the blocks, from a number that is no square. Roots m to 2m - 1 are roots 0 to m - 1 times a root of
/// unity of order 4m.
fn table(no_square: Fp, count: usize) -> Vec<Fp> {
    let mut out = Vec::with_capacity(count);
    out.push(Fp::ONE);
    let mut m = 1;
    while m < count {
        let step = no_square.pow((P - 1) / (4 * m as u64));
        for i in 0..m {
            let root = out[i] * step;
            out.push(root);
        }
        m *= 2;
    }
    out
}

fn split(x: &mut [Fp], m: usize, root: Fp) {
    for j in 0..m {
        let (a, t) = (x[j], root * x[m + j]);
        x[j] = a + t;
        x[m + j] = a - t;
    }
}

fn join(x: &mut [Fp], m: usize, inverse: Fp) {
    for j in 0..m {
        let (a, b) = (x[j], x[m + j]);
        x[j] = a + b;
        x[m + j] = inverse * (a - b);
    }
}

impl Transform {
    /// The tables for a length that is a power of two, from 2 to 2^17.
    pub fn new(length: usize) -> Self {
        assert!(length >= 2 && length <= LONGEST && length & (length - 1) == 0, "P - 1 holds the length");
        let seven = Fp::reduce(7);
        Self { roots: table(seven, length / 2), inverses: table(seven.inv(), length / 2) }
    }

    /// The length.
    pub fn length(&self) -> usize {
        2 * self.roots.len()
    }

    /// From coefficients to slots, in place.
    pub fn forward(&self, x: &mut [Fp]) {
        assert!(x.len() == self.length(), "the vector has the length of the transform");
        let (mut m, mut blocks) = (x.len() / 2, 1);
        while m > 0 {
            for i in 0..blocks {
                split(&mut x[2 * m * i..2 * m * (i + 1)], m, self.roots[i]);
            }
            m /= 2;
            blocks *= 2;
        }
    }

    /// From slots to the coefficients times the length, in place.
    pub fn backward(&self, x: &mut [Fp]) {
        assert!(x.len() == self.length(), "the vector has the length of the transform");
        let (mut m, mut blocks) = (1, x.len() / 2);
        while blocks > 0 {
            for i in 0..blocks {
                join(&mut x[2 * m * i..2 * m * (i + 1)], m, self.inverses[i]);
            }
            m *= 2;
            blocks /= 2;
        }
    }
}

#[cfg(test)]
mod tests;
