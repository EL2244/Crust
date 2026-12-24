//! Schemes that can be one half of a [`Pair`](crate::Pair).

use chain_scheme::Backend;
use commonware_consensus::simplex::types::Subject;
use commonware_cryptography::{Digest, PublicKey, certificate::Scheme};
use commonware_utils::N3f1;

/// A certificate scheme over Simplex's subjects, for every digest type.
///
/// Rust cannot state "the subject type is Simplex's for all digests" as a bound, so each scheme
/// says it by one identity function.
pub trait Half: Scheme<Faults = N3f1> {
    /// Returns the subject unchanged.
    fn subject<D: Digest>(subject: Subject<'_, D>) -> Self::Subject<'_, D>;
}

impl<P: PublicKey, B: Backend> Half for chain_scheme::simplex::Scheme<P, B> {
    fn subject<D: Digest>(subject: Subject<'_, D>) -> Subject<'_, D> {
        subject
    }
}
