//! The field GF(2^k) of the shares. Its elements are only ever public here, so nothing in this file
//! is constant-time; secrets meet them as matrices over F2.

use tf_core::BitMatrix;

/// Irreducible polynomials of degree 2 to 6.
const MODULI: [usize; 5] = [0b111, 0b1011, 0b1_0011, 0b10_0101, 0b100_0011];

/// An element is a number whose bit `i` is the coefficient of `x^i`.
#[derive(Clone, Copy)]
pub struct SmallField {
    /// `k`.
    pub bits: usize,
}

impl SmallField {
    pub fn elements(self) -> std::ops::Range<usize> {
        0..1 << self.bits
    }

    pub fn mul(self, a: usize, b: usize) -> usize {
        let times_x = |value: usize| (value << 1) ^ (MODULI[self.bits - 2] * (value >> (self.bits - 1)));
        (0..self.bits).rev().fold(0, |sum, i| times_x(sum) ^ (a * (b >> i & 1)))
    }

    /// `a, a^2, a^4, ...`, ending with the square root of `a`.
    fn conjugates(self, a: usize) -> impl Iterator<Item = usize> {
        std::iter::successors(Some(a), move |&power| Some(self.mul(power, power))).take(self.bits)
    }

    pub fn divide(self, a: usize, b: usize) -> usize {
        self.conjugates(b).skip(1).fold(a, |product, power| self.mul(product, power))
    }

    pub fn square_root(self, a: usize) -> usize {
        self.conjugates(a).last().expect("there is at least one conjugate")
    }

    pub fn trace(self, a: usize) -> usize {
        self.conjugates(a).fold(0, |sum, power| sum ^ power)
    }

    /// The value at `at` of the lowest-degree polynomial that is 1 at `node` and 0 at the other `nodes`.
    pub fn lagrange(self, nodes: impl Iterator<Item = usize>, node: usize, at: usize) -> usize {
        let step = |(top, bottom), other| (self.mul(top, at ^ other), self.mul(bottom, node ^ other));
        let (top, bottom) = nodes.filter(|&other| other != node).fold((1, 1), step);
        self.divide(top, bottom)
    }

    /// Extends `start` to a basis in which the trace of a product is the inner product of the
    /// coordinates. Every binary field has such a basis.
    pub fn self_dual_basis(self, start: &[usize]) -> Option<Vec<usize>> {
        if start.len() == self.bits {
            return Some(start.to_vec());
        }
        self.elements()
            .filter(|&new| {
                self.trace(new) == 1 && start.iter().all(|&old| self.trace(self.mul(new, old)) == 0)
            })
            .find_map(|new| self.self_dual_basis(&[start, &[new]].concat()))
    }

    /// The matrix over F2 of a map between vectors of elements. `block(output, input)` is the linear
    /// function by which one element contributes to another.
    pub fn matrix<F: Fn(usize) -> usize>(
        self,
        outputs: usize,
        inputs: usize,
        block: impl Fn(usize, usize) -> F,
    ) -> BitMatrix {
        let k = self.bits;
        let blocks = (0..outputs * inputs).map(|at| block(at / inputs, at % inputs));
        let images: Vec<_> = blocks.flat_map(|block| (0..k).map(move |bit| block(1 << bit))).collect();
        BitMatrix::from_fn(k * outputs, k * inputs, |row, lane| {
            images[row / k * k * inputs + lane] >> (row % k) & 1 == 1
        })
    }
}
