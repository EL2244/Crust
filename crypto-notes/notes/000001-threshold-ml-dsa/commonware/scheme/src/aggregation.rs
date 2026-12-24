//! The list scheme for the aggregation engine.
//!
//! Commonware's items bind no epoch. Here they bind the term through its domain, since a list is
//! checked against the keys of one committee.

use crate::{Backend, Party, Plain, traits::certificate_traits};
use chain_core::vote;
use commonware_consensus::aggregation::types::Item;
use commonware_cryptography::{Digest, PublicKey};

/// What the signatures on items state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Purpose {
    /// The digest is that of a final header at this height. The caller attests a header only under
    /// the domain that it names, so one engine serves one term.
    Attest,
    /// The digest is a value of the application's own, such as a state root.
    Item,
}

/// Acknowledgements are ML-DSA-65 signatures, and certificates are lists.
#[derive(Clone, Debug)]
pub struct Scheme<P: PublicKey, B: Backend = Plain> {
    party: Party<P, B>,
    purpose: Purpose,
}

impl<P: PublicKey, B: Backend> Scheme<P, B> {
    /// The scheme as seen from `party`.
    pub const fn new(party: Party<P, B>, purpose: Purpose) -> Self {
        Self { party, purpose }
    }

    /// The party.
    pub const fn party(&self) -> &Party<P, B> {
        &self.party
    }

    /// The body under which `item` is signed.
    pub fn body<D: Digest>(&self, item: &Item<D>) -> Vec<u8> {
        match self.purpose {
            Purpose::Attest => vote::attestation(item.height.get(), &item.digest),
            Purpose::Item => vote::item(item.height.get(), &item.digest),
        }
    }
}

certificate_traits!(<'a, D> &'a Item<D>);
