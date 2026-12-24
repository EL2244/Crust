//! The proof slot.
use crate::{chain::*, rules::*};
pub use authority::chain::{CellOpening, Masked, Quorum, Subject};
use base::Dg;
use values::value;

/// What an object is presented as: this fixes the id and the rank that Check demands.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    /// P at rank 0
    Value,
    /// Au at rank 21, or A at rank 0
    Authority,
    /// Au at rank 12, one party's part of a joint transaction
    Part,
    /// the tower's seal
    Seal,
}

pub trait Verifier: Send + Sync {
    /// Check, with the id and rank of the kind.
    fn check(&self, kind: Kind, root: &Dg, object: &[u8]) -> bool;
    /// The one-layer seal's verifier, on the lists of lane 0 and lane 1.
    fn check_lists(&self, _values: &[Dg], _authorities: &[Dg], _seal: &[u8]) -> bool { false }
    /// The slots of the two lanes in the largest format of the one-layer seal.
    fn lanes(&self) -> [usize; 2] { [0; 2] }
    /// The weight of the format that a one-layer seal on lists of these lengths takes.
    fn seal_weight(&self, _values: usize, _authorities: usize) -> u64 { 0 }
}

pub type Proved = Result<Vec<u8>, Vec<E>>;
pub trait Prover: Verifier {
    fn value(&self, w: &value::Witness, hedge: &Dg) -> Proved;
    /// kind is Authority or Part.
    fn authority(&self, s: &Subject, masks: &[Masked], kind: Kind, hedge: &Dg) -> Proved;
    /// Joins parts, each given with its mask, into one authority proof.
    fn join(&self, s: &Subject, parts: &[(u64, Vec<u8>)], hedge: &Dg) -> Proved;
    /// A seal over transactions in the order given; each comes with its value proofs and then its authority proof.
    fn seal(&self, list: &[(Facts, Vec<Vec<u8>>)]) -> Proved;
}

