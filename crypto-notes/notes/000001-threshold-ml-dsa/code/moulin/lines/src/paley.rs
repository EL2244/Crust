//! Paley's first matrix U of order H, for a prime H - 1 that is 3 mod 4. U = I + S, where S has 1 in row 0, -1 in column 0
//! and chi(j - i) elsewhere, for the quadratic character chi mod H - 1. S is skew and U U^T = H I.
//!
//! The product with the character is a cyclic correlation of prime length, and P - 1 has no such factor. So input and
//! output are cut into pieces of c values. Each pair of pieces meets a window of 2c - 1 values of the character, which
//! depends only on the distance of the pieces, and a transform of length 2c multiplies them. (These pieces and windows
//! are not those of the coin and of the rejection test.)
use moulin_core::field::Fp;
use moulin_core::secret::Secret;

use crate::transform::Transform;

/// The length of a piece.
pub const PIECE: usize = 1 << 15;

/// The quadratic character modulo an odd prime, by value.
pub fn character(prime: usize) -> Vec<i8> {
    let mut chi = vec![-1; prime];
    chi[0] = 0;
    for i in 1..prime / 2 + 1 {
        chi[(i as u64 * i as u64 % prime as u64) as usize] = 1;
    }
    chi
}

/// Entry (i, j) of U, for tests.
#[cfg(any(test, feature = "testing"))]
pub fn entry(chi: &[i8], i: usize, j: usize) -> i8 {
    if i == j || i == 0 {
        1
    } else if j == 0 {
        -1
    } else {
        chi[(chi.len() + j - i) % chi.len()]
    }
}

/// The public tables of U, about 22 MB at the orders in use. They depend on the order alone.
pub struct Paley {
    order: usize,
    pieces: usize,
    transform: Transform,
    /// Slot after slot, the transforms of the 2m - 1 windows over the length of the transform. Output piece t meets
    /// input piece s in window m - 1 - t + s.
    windows: Vec<Fp>,
}

impl Paley {
    /// The tables for this order, which must be a prime plus one.
    pub fn new(order: usize) -> Self {
        Self::with_piece(order, PIECE)
    }

    /// The same with pieces of another length, a power of two.
    pub fn with_piece(order: usize, piece: usize) -> Self {
        assert!(order >= 4 && order % 4 == 0, "the order is a multiple of 4");
        let (prime, transform) = (order - 1, Transform::new(2 * piece));
        let (chi, pieces) = (character(prime), (prime + piece - 1) / piece);
        let (count, scale) = (2 * pieces - 1, Fp::reduce(2 * piece as u64).inv());
        // Value u of window e is chi at c - 1 - u + (e - m + 1) c, here lifted by a multiple of the prime.
        let lift = (pieces * piece / prime + 1) * prime - pieces * piece + 2 * piece - 1;
        let (mut windows, mut window) = (vec![Fp::ZERO; 2 * piece * count], vec![Fp::ZERO; 2 * piece]);
        for e in 0..count {
            for u in 0..2 * piece {
                window[u] = Fp::from_i64(chi[(lift + e * piece - u) % prime] as i64);
            }
            transform.forward(&mut window);
            for u in 0..2 * piece {
                windows[count * u + e] = scale * window[u];
            }
        }
        Self { order, pieces, transform, windows }
    }

    /// Multiplies the transforms of all input pieces by the windows, slot by slot and in place.
    fn meet(&self, slots: &mut [Fp]) {
        let (m, length) = (self.pieces, self.transform.length());
        let mut column = Secret::new(vec![Fp::ZERO; m]);
        for u in 0..length {
            for s in 0..m {
                column[s] = slots[length * s + u];
            }
            let at = (2 * m - 1) * u + m - 1;
            for t in 0..m {
                slots[length * t + u] = Fp::dot(&self.windows[at - t..at - t + m], &column);
            }
        }
    }

    /// The sums over j of chi(j - i) x_j. Sum i lies in stretch i div c of 2c values, at place c - 1 + i mod c.
    fn correlate(&self, x: &[Fp]) -> Secret<Vec<Fp>> {
        let length = self.transform.length();
        let piece = length / 2;
        let mut slots = Secret::new(vec![Fp::ZERO; length * self.pieces]);
        for j in 0..x.len() {
            slots[length * (j / piece) + j % piece] = x[j];
        }
        for s in 0..self.pieces {
            self.transform.forward(&mut slots[length * s..length * (s + 1)]);
        }
        self.meet(&mut slots);
        for t in 0..self.pieces {
            self.transform.backward(&mut slots[length * t..length * (t + 1)]);
        }
        slots
    }

    /// S x.
    fn skew(&self, x: &[Fp]) -> Secret<Vec<Fp>> {
        assert!(x.len() == self.order, "the vector has the order of the matrix");
        let (sums, piece) = (self.correlate(&x[1..]), self.transform.length() / 2);
        let mut out = Secret::new(vec![Fp::ZERO; self.order]);
        for i in 0..self.order - 1 {
            out[0] = out[0] + x[i + 1];
            out[i + 1] = sums[2 * piece * (i / piece) + piece - 1 + i % piece] - x[0];
        }
        out
    }

    /// U x.
    pub fn apply(&self, x: &[Fp]) -> Secret<Vec<Fp>> {
        ct::wiped!(131_072, {
            let mut out = self.skew(x);
            for i in 0..self.order {
                out[i] = x[i] + out[i];
            }
            out
        })
    }

    /// U^T x, for tests.
    #[cfg(any(test, feature = "testing"))]
    pub fn apply_transposed(&self, x: &[Fp]) -> Secret<Vec<Fp>> {
        let mut out = self.skew(x);
        for i in 0..self.order {
            out[i] = x[i] - out[i];
        }
        out
    }
}

#[cfg(test)]
mod tests;
