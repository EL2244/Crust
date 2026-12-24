//! The sums on tree 0's leaves and points and the table of Om, one value at a time.
use super::DIGEST_COLUMNS;
use super::Leaf;
use super::RING_COLUMNS;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::primes::total;
use crate::weights::plain::transform_table;
use alloc::vec::Vec;

/// The table of Om, whose entry i is Om(i).
pub struct Transform(Vec<F>);
impl Transform {
    /// The table for the points rho and xu.
    pub fn new(rho: &[F; 8], xu: &[F; 8]) -> Self {
        Self(transform_table(rho, xu))
    }
    /// Om*, the sum of the table.
    pub fn total(&self) -> F {
        total(&self.0)
    }
    /// The extension of the table at a point of eight coordinates.
    pub fn at(&self, point: &[F]) -> F {
        let (weights, mut sum) = (fq::eq_table(point), F::ZERO);
        for i in 0..self.0.len() {
            sum = sum + weights[i] * self.0[i]
        }
        sum
    }
}
/// The sum over c of `fw[c] leaf[c]`.
fn ring_leaf(leaf: &Leaf, weights: &[F]) -> F {
    let mut sum = F::ZERO;
    for c in 0..RING_COLUMNS {
        sum = sum + weights[c].scale(leaf.ring[c])
    }
    sum
}
/// The sum over c of `fw[c] leaf[c]` for each opened leaf. `weights` is fw.
pub fn ring_leaves(leaves: &[Leaf], weights: &[F]) -> Vec<F> {
    let mut out = Vec::new();
    for i in 0..leaves.len() {
        out.push(ring_leaf(&leaves[i], weights))
    }
    out
}
/// The sum over the 64 columns of `a`, plus X times the sum over those of `b`.
fn digest_leaf(leaf: &Leaf, weights: &[Fp]) -> Fp {
    let (mut first, mut second) = (Fp::ZERO, Fp::ZERO);
    for c in 0..DIGEST_COLUMNS / 2 {
        first = first + weights[c].scale(leaf.digest[c]);
        second = second + weights[c].scale(leaf.digest[DIGEST_COLUMNS / 2 + c])
    }
    first + second.times_x()
}
/// The same over F', with fw' on the columns from 148 on. `weights` is the table of eq(ph', .).
pub fn digest_leaves(leaves: &[Leaf], weights: &[Fp]) -> Vec<Fp> {
    let mut out = Vec::new();
    for i in 0..leaves.len() {
        out.push(digest_leaf(&leaves[i], weights))
    }
    out
}
/// The product over b of 1 - xz_b + xz_b x^(2^b).
fn ring_power(x: u32, point: &[F]) -> F {
    let (mut product, mut square) = (F::ONE, x);
    for b in 0..point.len() {
        product = product * (F::ONE - point[b] + point[b].scale(square));
        square = fq::mulq(square, square)
    }
    product
}
/// That product for each query, with x its point modulo q.
pub fn ring_powers(at: &[u32], point: &[F]) -> Vec<F> {
    let mut out = Vec::new();
    for i in 0..at.len() {
        out.push(ring_power(at[i], point))
    }
    out
}
/// The product over b of 1 - yz_b + yz_b x^(2^b).
fn digest_power(x: u64, point: &[Fp]) -> Fp {
    let (mut product, mut square) = (Fp::ONE, x);
    for b in 0..point.len() {
        product = product * (Fp::ONE - point[b] + point[b].scale(square));
        square = fp::mulp(square, square)
    }
    product
}
/// That product for each query, with x its point modulo p.
pub fn digest_powers(at: &[u64], point: &[Fp]) -> Vec<Fp> {
    let mut out = Vec::new();
    for i in 0..at.len() {
        out.push(digest_power(at[i], point))
    }
    out
}
