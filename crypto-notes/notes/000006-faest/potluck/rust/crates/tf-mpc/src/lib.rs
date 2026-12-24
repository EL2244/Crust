//! The arithmetic black box over F2 that every MPC backend implements.
//!
//! To its caller, a multiparty computation looks like a trusted box. Parties put secret bits in, have
//! the box add and multiply them, and *open* only the results that they all ask for.
//!
//! Circuits and threshold protocols are written once against [`Abb`]. Linear operations are local
//! and live on [`Shared`]; everything that needs a message is a method of the trait.
//!
//! A secret is a matrix of bits whose columns are called *lanes*. Most operations do the same thing
//! in every lane, so a thousand bytes are 8 *rows* by 1000 lanes. A party's share of a secret is one
//! or more matrices of that shape, called *planes*.

pub mod clear;
mod field;
pub mod gadgets;
pub mod sboxes;
mod shared;
#[cfg(feature = "testing")]
pub mod testing;

pub use field::Field;
pub use shared::Shared;
pub use tf_net::{Error, Result};

use tf_core::BitMatrix;
use tf_net::Net;

/// What a backend protects against.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Security {
    /// No checks. A cheating party can steal the key; this exists only to measure what checks cost.
    #[cfg(feature = "unchecked")]
    SemiHonest,
    /// Checks over GF(2^128). The total chance of
    /// unnoticed cheating is larger than 2^-128; each backend's document in `docs/protocols` bounds it.
    Malicious128,
}

/// Lane-wise products of one scalar with a vector, over a field of degree `k`.
#[derive(Clone, Copy)]
pub struct Product<'a> {
    /// The field.
    pub field: Field,
    /// `k` rows; row `i` is the coefficient of `x^i`.
    pub scalar: &'a Shared,
    /// `m * k` rows, for `m` elements. The result has the same shape.
    pub vector: &'a Shared,
}

/// A private input, as every party describes it.
#[derive(Clone, Copy)]
pub struct Input<'a> {
    /// The party that knows the value.
    pub owner: usize,
    /// Rows and lanes.
    pub shape: (usize, usize),
    /// The value at its owner, and `None` elsewhere.
    pub value: Option<&'a BitMatrix>,
}

/// One party's handle on a black box that holds secret bits, secure with abort.
///
/// All parties make the same calls in the same order, with the same public values. The caller must
/// ensure this: if honest parties disagree, a check can reveal secrets as it fails. A maliciously
/// secure backend then guarantees:
///
/// * an honest party's input cannot be altered or copied, and a corrupt party's is fixed before the
///   next opening;
/// * nothing is revealed by an opening until everything before it has been verified;
/// * whether it aborts does not depend on the secrets;
/// * honest parties that receive an opened value receive the right one;
/// * after any error, every later call fails.
///
/// An opening need not wait for every honest party. A cheater may learn the value as soon as one of
/// them calls for it, so whether to open must depend only on values that they all agree on.
pub trait Abb {
    /// The underlying channels. The caller may use them for its own messages before the first call
    /// and right after an opening, so a backend must leave nothing unread at those points.
    ///
    /// A backend must [bind](Net::bind) its own name and all its settings to them, and the caller must
    /// compare the resulting [name](Net::name) with every peer before the first call. Honest parties with
    /// different settings could otherwise use the same randomness for different things, and reveal secrets.
    fn net(&mut self) -> &mut Net;

    /// The largest number of corrupt parties from which the box keeps its secrets.
    fn corruptions(&self) -> usize;

    /// This party's share of the constant 1, one bit per plane.
    fn one(&self) -> &[bool];

    /// Uniform bits that nobody knows.
    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared>;

    /// Takes private inputs, in parallel.
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>>;

    /// Computes products, in parallel.
    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>>;

    /// Verifies everything so far, then reveals `values` to all parties.
    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>>;

    /// Verifies everything so far, then reveals `value` to `receiver` alone.
    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>>;

    /// Reveals `product + mask` to all parties. A backend may do so in the round of the product and
    /// verify it only before the next opening; until then the result may be wrong or differ
    /// between honest parties.
    ///
    /// So the caller must use the result only for constants and coefficients of linear maps inside
    /// the box. And each lane of `mask` must contain a one-time pad from [`random`](Self::random).
    /// `docs/protocols/fewer-rounds.md` says exactly what else may depend on that pad.
    ///
    /// Other lanes may depend on it. So such a backend must keep lanes apart here and in
    /// [`mul`](Self::mul) and [`chi`](Self::chi), even when a cheater has made shares inconsistent.
    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        let masked = self.mul(&[product])?.remove(0) ^ mask;
        Ok(self.open(&[&masked])?.remove(0))
    }

    /// Lane-wise inversion in the AES field, mapping 0 to 0. Row `i` of 8 is bit `i` of the byte.
    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        gadgets::gf256::inverse(self, bytes)
    }

    /// Lane-wise Keccak chi on 5 rows: row `i` becomes `x[i] ^ (!x[i + 1] & x[i + 2])`.
    fn chi(&mut self, rows: &Shared) -> Result<Shared> {
        gadgets::chi::chi(self, rows)
    }

    /// Row-wise products in GF(2^128); both arguments have 128 lanes.
    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        gadgets::gf128::mul(self, x, y)
    }

    /// Adds a public matrix to `target`.
    fn add_public(&self, target: &mut Shared, value: &BitMatrix) {
        target.add_public(self.one(), value);
    }

    /// A sharing of a public matrix.
    fn constant(&self, value: &BitMatrix) -> Shared {
        let mut out = Shared::zero(self.one().len(), value.rows(), value.lanes());
        self.add_public(&mut out, value);
        out
    }
}

/// The padding inside a backend is left alone: a backend holds secrets until it is dropped.
impl tf_core::guard::Spare for dyn Abb {}
