//! The fields F and F' over the primes q and p (flat 2), and the helpers on their points.
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub};

/// The modulus of ML-DSA.
pub const Q: u64 = 8_380_417;
/// The modulus of the digest.
pub const P: u64 = (1 << 41) - 1_318_911;

/// a b modulo m.
pub fn mul_mod(a: u64, b: u64, m: u64) -> u64 {
    (u128::from(a) * u128::from(b) % u128::from(m)) as u64
}

/// a^e modulo m.
pub fn pow_mod(a: u64, e: u64, m: u64) -> u64 {
    let step = |r, i: u32| {
        let square = mul_mod(r, r, m);
        if (e >> i) & 1 == 1 { mul_mod(square, a, m) } else { square }
    };
    (0..64 - e.leading_zeros()).rev().fold(1, step)
}

/// What the steps need of F and F'.
pub trait Field:
    Copy
    + PartialEq
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Neg<Output = Self>
    + AddAssign
    + MulAssign
    + core::iter::Sum
    + core::iter::Product
{
    /// The degree over the prime field.
    const DEGREE: usize;
    /// The prime.
    const MODULUS: u64;
    /// The element 0.
    const ZERO: Self;
    /// The element 1.
    const ONE: Self;
    /// The element with these coordinates, each read modulo the prime. Missing ones are zero.
    fn new(coordinates: &[u64]) -> Self;
    /// The coordinates as least residues.
    fn coordinates(&self) -> &[u64];
    /// The element times an integer.
    fn scale(self, s: u64) -> Self;
    /// The e-th power.
    fn pow(self, e: u64) -> Self {
        let step = |r: Self, i: u32| if (e >> i) & 1 == 1 { r * r * self } else { r * r };
        (0..64 - e.leading_zeros()).rev().fold(Self::ONE, step)
    }
    /// X^k.
    fn x(k: usize) -> Self {
        Self::new(&[0, 1]).pow(k as u64)
    }
}

/// An element of F_M[X]/(X^D - R).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Residues<const D: usize, const M: u64, const R: u64>([u64; D]);
/// F of the whole forms at category 1.
pub type F6 = Residues<6, Q, 7>;
/// F at category 3 and in the registered form.
pub type F9 = Residues<9, Q, 2>;
/// F' of the whole forms at category 1.
pub type G4 = Residues<4, P, 3>;
/// F' at category 3 and in the registered form.
pub type G5 = Residues<5, P, 2>;

impl<const D: usize, const M: u64, const R: u64> Field for Residues<D, M, R> {
    const DEGREE: usize = D;
    const MODULUS: u64 = M;
    const ZERO: Self = Residues([0; D]);
    const ONE: Self = {
        let mut one = [0; D];
        one[0] = 1;
        Residues(one)
    };
    fn new(coordinates: &[u64]) -> Self {
        Residues(core::array::from_fn(|i| coordinates.get(i).map_or(0, |c| c % M)))
    }
    fn coordinates(&self) -> &[u64] {
        &self.0
    }
    fn scale(self, s: u64) -> Self {
        Residues(self.0.map(|c| mul_mod(c, s, M)))
    }
}
impl<const D: usize, const M: u64, const R: u64> Add for Residues<D, M, R> {
    type Output = Self;
    fn add(self, o: Self) -> Self {
        Residues(core::array::from_fn(|i| (self.0[i] + o.0[i]) % M))
    }
}
impl<const D: usize, const M: u64, const R: u64> Sub for Residues<D, M, R> {
    type Output = Self;
    fn sub(self, o: Self) -> Self {
        Residues(core::array::from_fn(|i| (self.0[i] + M - o.0[i]) % M))
    }
}
impl<const D: usize, const M: u64, const R: u64> Neg for Residues<D, M, R> {
    type Output = Self;
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}
impl<const D: usize, const M: u64, const R: u64> Mul for Residues<D, M, R> {
    type Output = Self;
    fn mul(self, o: Self) -> Self {
        let mut t = [0u128; 18];
        for i in 0..D {
            for j in 0..D {
                t[i + j] += u128::from(self.0[i]) * u128::from(o.0[j]);
            }
        }
        Residues(core::array::from_fn(|i| ((t[i] + u128::from(R) * t[i + D]) % u128::from(M)) as u64))
    }
}
impl<const D: usize, const M: u64, const R: u64> AddAssign for Residues<D, M, R> {
    fn add_assign(&mut self, o: Self) {
        *self = *self + o;
    }
}
impl<const D: usize, const M: u64, const R: u64> MulAssign for Residues<D, M, R> {
    fn mul_assign(&mut self, o: Self) {
        *self = *self * o;
    }
}
impl<const D: usize, const M: u64, const R: u64> core::iter::Sum for Residues<D, M, R> {
    fn sum<I: Iterator<Item = Self>>(terms: I) -> Self {
        terms.fold(Self::ZERO, |a, b| a + b)
    }
}
impl<const D: usize, const M: u64, const R: u64> core::iter::Product for Residues<D, M, R> {
    fn product<I: Iterator<Item = Self>>(factors: I) -> Self {
        factors.fold(Self::ONE, |a, b| a * b)
    }
}

/// eq(u, v) = prod (1 - u - v + 2 u v).
pub fn eq<F: Field>(u: &[F], v: &[F]) -> F {
    debug_assert_eq!(u.len(), v.len());
    u.iter().zip(v).map(|(&a, &b)| F::ONE - a - b + (a * b).scale(2)).product()
}

/// eq(a, j) for an integer j below 2^|a|.
pub fn eq_at<F: Field>(a: &[F], j: usize) -> F {
    debug_assert_eq!(j >> a.len(), 0);
    (0..a.len()).map(|i| if (j >> i) & 1 == 1 { a[i] } else { F::ONE - a[i] }).product()
}

/// eq(a, j) for all j below 2^|a|.
pub fn eq_table<F: Field>(a: &[F]) -> Vec<F> {
    let mut table = vec![F::ONE];
    for &x in a {
        for j in 0..table.len() {
            let high = table[j] * x;
            table[j] = table[j] - high;
            table.push(high);
        }
    }
    table
}

/// f~(p).
pub fn extend<F: Field>(f: &[F], p: &[F]) -> F {
    f.iter().zip(eq_table(p)).map(|(&a, b)| a * b).sum()
}

/// prod_b (1 - y_b + y_b x^(2^b)): the extension at y of the table of powers of x.
pub fn power_weight<F: Field>(y: &[F], mut x: F) -> F {
    let mut weight = F::ONE;
    for &b in y {
        weight *= F::ONE - b + b * x;
        x *= x;
    }
    weight
}

/// sum_t w[t] a[t], for weights in the field and up to 2^20 residues.
pub fn dot<F: Field>(w: &[F], a: &[u64]) -> F {
    let mut sums = [0u128; 9];
    for (weight, &residue) in w.iter().zip(a) {
        for (sum, &c) in sums.iter_mut().zip(weight.coordinates()) {
            *sum += u128::from(c) * u128::from(residue);
        }
    }
    F::new(&sums.map(|s| (s % u128::from(F::MODULUS)) as u64))
}
