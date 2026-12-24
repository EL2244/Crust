//! Residues modulo q, and their check ring F = F_q[X] / (X^11 - 2).
use crate::Set;
use crate::hash;
use mldsa::Q;
use mldsa::keccak::Stream;
use mldsa::ring;
use zeroize::Zeroize;

/// x^e, for a public exponent.
pub fn power(x: u32, e: u32) -> u32 {
    let (mut out, mut base) = (1, x);
    for i in 0..32 - e.leading_zeros() {
        if (e >> i) & 1 == 1 {
            out = ring::mul(out, base);
        }
        base = ring::mul(base, base);
    }
    out
}

/// 1 / x, and 0 for 0.
pub fn inverse(x: u32) -> u32 {
    power(x, Q - 2)
}

/// phi_U(j) modulo q, with zeros on the set and the value 1 at slot s, the point -s. Holder j has the point j + 1.
pub fn phi_at(set: Set, j: usize, s: usize) -> u32 {
    let (mut above, mut below) = (1, 1);
    for u in 0..32 {
        if (set >> u) & 1 == 1 {
            above = ring::mul(above, ring::sub(u + 1, j as u32 + 1));
            below = ring::mul(below, u + 1 + s as u32);
        }
    }
    ring::mul(above, inverse(below))
}

/// L_j modulo q, over the panel.
pub fn lagrange(panel: Set, j: usize) -> u32 {
    lagrange_at(panel, j, 0)
}

/// The same in interpolation at slot s.
pub fn lagrange_at(panel: Set, j: usize, s: usize) -> u32 {
    inverse(phi_at(panel & !(1 << j), j, s))
}

/// The degree of F.
pub const DEGREE: usize = 11;
/// 2^((q - 1) / 11). Raising to the power q multiplies coefficient i by its i-th power.
#[cfg(test)]
const ZETA: u32 = 4690951;

/// An element of F, by its coefficients under q, lowest first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct F(pub [u32; DEGREE]);

impl zeroize::DefaultIsZeroes for F {}

/// A sum of products of residues for each coefficient, before its reduction. The twelfth word means nothing.
#[derive(Clone, Copy, Default)]
pub struct Sum(pub [u64; 12]);

/// The numbers 2 b_1, ..., 2 b_10, b_0, ..., b_10 for an element b. X^i b has the eleven of them from place 10 - i on.
#[derive(Clone, Copy, Default)]
pub struct Wrapped([u64; 24]);

impl zeroize::DefaultIsZeroes for Sum {}
impl zeroize::DefaultIsZeroes for Wrapped {}

/// x mod q, for any word. The constant is 2^41 mod q.
#[inline(always)]
pub fn reduce_word(x: u64) -> u32 {
    ring::reduce((x >> 41).wrapping_mul(1834752).wrapping_add(x & ((1 << 41) - 1)))
}

impl Sum {
    /// Adds the sum of a[i] times the residue b[i]. An empty sum holds 2^18 such terms.
    #[inline(always)]
    pub fn add_scaled(&mut self, a: &[F], b: &[u32]) {
        for i in 0..a.len() {
            for k in 0..DEGREE {
                self.0[k] = self.0[k].wrapping_add((a[i].0[k] as u64).wrapping_mul(b[i] as u64));
            }
        }
    }

    /// Adds a X^i b, which is one product under 2^47 for each coefficient.
    #[inline(always)]
    fn add_shifted(&mut self, a: u32, i: usize, b: &Wrapped) {
        let b = &b.0[DEGREE - 1 - i..2 * DEGREE - i];
        for k in 0..12 {
            self.0[k] = self.0[k].wrapping_add((a as u64).wrapping_mul(b[k] as u32 as u64));
        }
    }

    /// Adds the sum of a[m] X^i b[m].
    #[inline(never)]
    pub fn add_column(&mut self, a: &[u32; 8], i: usize, b: &[Wrapped; 8]) {
        self.add_shifted(a[0], i, &b[0]);
        self.add_shifted(a[1], i, &b[1]);
        self.add_shifted(a[2], i, &b[2]);
        self.add_shifted(a[3], i, &b[3]);
        self.add_shifted(a[4], i, &b[4]);
        self.add_shifted(a[5], i, &b[5]);
        self.add_shifted(a[6], i, &b[6]);
        self.add_shifted(a[7], i, &b[7]);
    }

    /// Adds a b. The terms are written out, so that the compiler works on the twelve words side by side.
    #[inline(always)]
    pub fn add_product(&mut self, a: &F, b: &Wrapped) {
        self.add_shifted(a.0[0], 0, b);
        self.add_shifted(a.0[1], 1, b);
        self.add_shifted(a.0[2], 2, b);
        self.add_shifted(a.0[3], 3, b);
        self.add_shifted(a.0[4], 4, b);
        self.add_shifted(a.0[5], 5, b);
        self.add_shifted(a.0[6], 6, b);
        self.add_shifted(a.0[7], 7, b);
        self.add_shifted(a.0[8], 8, b);
        self.add_shifted(a.0[9], 9, b);
        self.add_shifted(a.0[10], 10, b);
    }

    /// The element.
    #[inline(always)]
    pub fn reduce(&self) -> F {
        let mut out = [0; DEGREE];
        for k in 0..DEGREE {
            out[k] = reduce_word(self.0[k]);
        }
        F(out)
    }
}

impl F {
    /// The product with X.
    #[cfg(test)]
    pub fn shifted(&self) -> F {
        let mut out = F::ZERO;
        out.0[0] = ring::add(self.0[DEGREE - 1], self.0[DEGREE - 1]);
        out.0[1..].copy_from_slice(&self.0[..DEGREE - 1]);
        out
    }

    /// The form that products read.
    #[inline(always)]
    pub fn wrapped(&self) -> Wrapped {
        let mut out = Wrapped::default();
        for i in 0..DEGREE - 1 {
            out.0[i] = (self.0[i + 1] as u64) << 1;
        }
        for i in 0..DEGREE {
            out.0[DEGREE - 1 + i] = self.0[i] as u64;
        }
        out
    }

    /// The inner product of two vectors of one length. A run adds 16 times 11 products under 2^47.
    pub fn dot(a: &[F], b: &[F]) -> F {
        let (mut out, mut right, mut sum) = (F::ZERO, [Wrapped::default(); 16], Sum::default());
        for run in 0..a.len().div_ceil(16) {
            let here = if a.len() - 16 * run < 16 { a.len() - 16 * run } else { 16 };
            for i in 0..here {
                right[i] = b[16 * run + i].wrapped();
            }
            for i in 0..here {
                sum.add_product(&a[16 * run + i], &right[i]);
            }
            if run % 256 == 255 {
                out = out.plus(&sum.reduce());
                sum = Sum::default();
            }
        }
        right[..if a.len() < 16 { a.len() } else { 16 }].zeroize();
        out.plus(&sum.reduce())
    }

    /// Zero.
    pub const ZERO: F = F([0; DEGREE]);

    /// A residue as an element. The node m is the residue m.
    pub fn embed(a: u32) -> F {
        let mut out = F::ZERO;
        out.0[0] = a;
        out
    }

    /// The sum.
    #[inline(always)]
    pub fn plus(&self, b: &F) -> F {
        let mut out = [0; DEGREE];
        for i in 0..DEGREE {
            out[i] = ring::add(self.0[i], b.0[i]);
        }
        F(out)
    }

    /// The difference.
    #[inline(always)]
    pub fn minus(&self, b: &F) -> F {
        let mut out = [0; DEGREE];
        for i in 0..DEGREE {
            out[i] = ring::sub(self.0[i], b.0[i]);
        }
        F(out)
    }

    /// The product with a residue.
    pub fn scale(&self, a: u32) -> F {
        let mut out = [0; DEGREE];
        for i in 0..DEGREE {
            out[i] = ring::mul(self.0[i], a);
        }
        F(out)
    }

    /// The product.
    pub fn times(&self, b: &F) -> F {
        let mut sum = Sum::default();
        sum.add_product(self, &b.wrapped());
        sum.reduce()
    }

    /// The inverse, and 0 for 0: the other ten conjugates over the norm.
    #[cfg(test)]
    pub fn inverse(&self) -> F {
        let mut rest = F::embed(1);
        for j in 1..DEGREE {
            let (step, mut factor, mut conjugate) = (power(ZETA, j as u32), 1, F::ZERO);
            for i in 0..DEGREE {
                conjugate.0[i] = ring::mul(self.0[i], factor);
                factor = ring::mul(factor, step);
            }
            rest = rest.times(&conjugate);
        }
        rest.scale(inverse(self.times(&rest).0[0]))
    }

    /// Eleven values by BelowQ.
    pub fn draw(s: &mut Stream) -> F {
        let mut out = F::ZERO;
        hash::residues(s, &mut out.0);
        out
    }

    /// Whether a public element is one of the nodes 0 to 14.
    pub fn is_node(&self) -> bool {
        self.0[0] < 15 && *self == F::embed(self.0[0])
    }

    /// The weights of the nodes 0 to n - 1 at a public element.
    pub fn basis(n: usize, at: &F) -> Vec<F> {
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let (mut above, mut below) = (F::embed(1), 1);
            for m in 0..n {
                if m != i {
                    above = above.times(&at.minus(&F::embed(m as u32)));
                    below = ring::mul(below, ring::sub(i as u32, m as u32));
                }
            }
            out.push(above.scale(inverse(below)));
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn plain(a: &F, b: &F) -> F {
        let mut out = F::ZERO;
        for i in 0..DEGREE {
            for j in 0..DEGREE {
                let p = ring::mul(ring::mul(a.0[i], b.0[j]), if i + j < DEGREE { 1 } else { 2 });
                out.0[(i + j) % DEGREE] = ring::add(out.0[(i + j) % DEGREE], p);
            }
        }
        out
    }

    /// 11 divides q - 1 and 2 is no 11th power, so X^11 - 2 is irreducible.
    #[test]
    fn the_modulus_is_irreducible() {
        assert!((Q - 1).is_multiple_of(11) && power(2, (Q - 1) / 11) == ZETA && ZETA != 1);
    }

    #[test]
    fn products_match_the_plain_rule() {
        let mut s = hash::oracle("seed-engine/test", &[]);
        let mut a = vec![F::ZERO, F::embed(1), F([Q - 1; DEGREE])];
        a.extend((0..30).map(|_| F::draw(&mut s)));
        let (b, mut x) = (a.iter().rev().copied().collect::<Vec<F>>(), F::ZERO);
        x.0[1] = 1;
        for n in 0..a.len() {
            assert!(b.iter().all(|b| a[n].times(b) == plain(&a[n], b)));
            assert_eq!(a[n].shifted(), plain(&a[n], &x));
            assert!(n == 0 || a[n].times(&a[n].inverse()) == F::embed(1));
            assert_eq!(F::dot(&a[..n], &b[..n]), (0..n).fold(F::ZERO, |s, i| s.plus(&plain(&a[i], &b[i]))));
        }
        let most = vec![a[2]; 10000];
        assert_eq!(F::dot(&most, &most), plain(&a[2], &a[2]).scale(10000));
        for x in [0, Q as u64, u64::MAX, u64::MAX - Q as u64, 1 << 41, (1 << 41) - 1] {
            assert_eq!(reduce_word(x) as u64, x % Q as u64);
        }
    }

    #[test]
    fn weights_interpolate() {
        let at = F::draw(&mut hash::oracle("seed-engine/test", &[]));
        for n in [2, 8, 15] {
            let nodes: Vec<F> = (0..n as u32).map(F::embed).collect();
            assert_eq!(F::dot(&F::basis(n, &at), &nodes), at);
        }
        assert!(F::embed(14).is_node() && !F::embed(15).is_node() && !at.is_node());
        let panel = 0b1011010;
        let at_zero = |p: &dyn Fn(u32) -> u32| {
            [1, 3, 4, 6].iter().fold(0, |s, &j| ring::add(s, ring::mul(lagrange(panel, j), p(j as u32 + 1))))
        };
        assert_eq!((at_zero(&|_| 1), at_zero(&|x| 7 + x * x * x)), (1, 7));
        assert_eq!((phi_at(0b110, 1, 0), phi_at(0b110, 2, 0), phi_at(0b10, 3, 0)), (0, 0, Q - 1));
    }
}
