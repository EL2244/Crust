//! Claims and weights that the opening of specs/aggregate-inner-proof.md, section 9 takes.
//! A claim states a weighted sum of bits of committed words, as in that section.
//! Group 0 holds the slot oracle `O1`, and group 1 holds oracles `O2` and `O3`.
//! The file also holds small helpers for the provers. The verifier of the opening calls none of them.
pub mod errors;
pub mod params;

use crate::boolean::field::*;
pub use params::*;

/// A weight on columns or on bits of a word, given by a point or as a whole table.
#[derive(Clone, Debug, PartialEq)]
pub enum Weights<V = E> {
    /// The point `p`, which stands for the table of `eq(p, .)`.
    Eq(Vec<V>),
    /// The table itself.
    Table(Vec<V>),
}
impl Weights {
    /// Returns the weight as a full table.
    pub fn table(&self) -> Vec<E> {
        match self {
            Self::Eq(p) => eq_table(p),
            Self::Table(t) => t.clone(),
        }
    }
}
/// A claim that `value` is the sum of `w_col(c) w_bit(b) eq(p_row, k) bit_b(word k of column c)`.
#[derive(Clone, Debug)]
pub struct Claim<V = E> {
    /// The weights on the columns of the oracles.
    pub w_col: Weights<V>,
    /// The weights on the bits of a word.
    pub w_bit: Weights<V>,
    /// The point on the rows.
    pub p_row: Vec<V>,
    /// The claimed value of the sum.
    pub value: V,
}

/// Returns the sum of the products `a[i] b[i]`, over the length of the shorter slice.
pub fn dot(a: &[E], b: &[E]) -> E {
    let mut s = EAcc::default();
    for (x, y) in a.iter().zip(b) {
        s.add_prod(*x, *y);
    }
    s.reduce()
}
/// Returns `z`, `z^2`, `z^4` and so on: `n` successive squares, starting at `z`.
fn ood_factors(z: E, n: usize) -> Vec<E> {
    let mut x = z;
    (0..n)
        .map(|_| {
            let t = x;
            x = x.sqr();
            t
        })
        .collect()
}
/// Returns the out-of-domain point of the Ood term, whose coordinate `b` is `z^(2^(n-1-b))`.
pub fn ood_point(z: E, n: usize) -> Vec<E> {
    let mut x = ood_factors(z, n);
    x.reverse();
    x
}
/// The claims of one group of the opening, with the commitments of its oracles.
#[cfg(feature = "wide")]
pub struct GroupClaims<'a, V, C> {
    /// The commitments of the group's oracles.
    pub coms: Vec<C>,
    /// The claims on the group's oracles.
    pub claims: &'a [Claim<V>],
    /// Whether the weights of the first claim stand for the weights of all claims.
    pub aligned: bool,
    /// The count of top coordinates of `p_row` that all claims share with the first claim.
    pub shared: usize,
}
