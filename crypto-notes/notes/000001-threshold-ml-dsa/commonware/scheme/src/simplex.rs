//! The list scheme for Simplex.

use crate::{Backend, Party, Plain, traits::certificate_traits};
use chain_core::vote;
use commonware_consensus::simplex::types::{Proposal, Subject};
use commonware_cryptography::{Digest, PublicKey};

/// A proposal in `chain-core`'s form.
pub fn proposal<D: Digest>(proposal: &Proposal<D>) -> vote::Proposal {
    vote::Proposal {
        epoch: proposal.round.epoch().get(),
        view: proposal.round.view().get(),
        parent: proposal.parent.get(),
        payload: proposal.payload.to_vec(),
    }
}

/// A subject in `chain-core`'s form.
pub fn subject<D: Digest>(subject: &Subject<'_, D>) -> vote::Subject {
    match subject {
        Subject::Notarize { proposal: p } => vote::Subject::Notarize(proposal(p)),
        Subject::Nullify { round } => {
            vote::Subject::Nullify { epoch: round.epoch().get(), view: round.view().get() }
        }
        Subject::Finalize { proposal: p } => vote::Subject::Finalize(proposal(p)),
    }
}

/// The body of a vote on `about`.
pub fn body<D: Digest>(about: &Subject<'_, D>) -> Vec<u8> {
    vote::body(&subject(about))
}

/// Votes are ML-DSA-65 signatures, and certificates are lists. One value serves all epochs of a
/// term.
#[derive(Clone, Debug)]
pub struct Scheme<P: PublicKey, B: Backend = Plain> {
    party: Party<P, B>,
}

impl<P: PublicKey, B: Backend> Scheme<P, B> {
    /// The scheme as seen from `party`.
    pub const fn new(party: Party<P, B>) -> Self {
        Self { party }
    }

    /// The party.
    pub const fn party(&self) -> &Party<P, B> {
        &self.party
    }

    fn body<D: Digest>(&self, subject: Subject<'_, D>) -> Vec<u8> {
        body(&subject)
    }
}

certificate_traits!(<'a, D> Subject<'a, D>);
