//! Evidence of a double vote, judged on the list scheme's signatures alone.
//!
//! A list can hold a vote whose side half is false, so a validator must not escape blame by spoiling
//! that half. Commonware's own check of evidence reads both halves of a pair, so an application
//! calls [`evidence`] on what the engine reports, ahead of that check.

use crate::{Half, Pair, pair::main_half};
use chain_scheme::Backend;
use commonware_codec::{DecodeExt, Encode};
use commonware_consensus::simplex::{
    scheme,
    types::{
        Activity, ConflictingFinalize, ConflictingNotarize, Finalize, Notarize, Nullify, NullifyFinalize,
    },
};
use commonware_cryptography::{
    Digest, PublicKey,
    certificate::{Attestation, Scheme},
};
use commonware_parallel::Sequential;
use rand_core::CryptoRng;

/// A scheme whose votes hold a signature that only their signer can make.
pub trait Accountable: Scheme {
    type Core: Scheme;

    /// The scheme of these signatures.
    fn core(&self) -> &Self::Core;

    /// That signature of a vote.
    fn project(vote: &Attestation<Self>) -> Option<Attestation<Self::Core>>;
}

impl<P: PublicKey, B: Backend> Accountable for chain_scheme::simplex::Scheme<P, B> {
    type Core = Self;

    fn core(&self) -> &Self {
        self
    }

    fn project(vote: &Attestation<Self>) -> Option<Attestation<Self>> {
        Some(vote.clone())
    }
}

impl<M: Half + Accountable, S: Half<PublicKey = M::PublicKey>> Accountable for Pair<M, S> {
    type Core = M::Core;

    fn core(&self) -> &M::Core {
        self.main().core()
    }

    fn project(vote: &Attestation<Self>) -> Option<Attestation<M::Core>> {
        M::project(&main_half(vote.signer, vote.signature.get()?))
    }
}

/// The reported fault as evidence under the core scheme, if both core signatures pass.
pub fn evidence<S, D>(
    rng: &mut impl CryptoRng,
    scheme: &S,
    activity: &Activity<S, D>,
) -> Option<Activity<S::Core, D>>
where
    S: Accountable<Core: scheme::Scheme<D>>,
    D: Digest,
{
    let notarize = |vote: Notarize<S, D>| {
        Some(Notarize { attestation: S::project(&vote.attestation)?, proposal: vote.proposal })
    };
    let finalize = |vote: Finalize<S, D>| {
        Some(Finalize { attestation: S::project(&vote.attestation)?, proposal: vote.proposal })
    };
    // The two votes of a fault are private fields, and its encoding is that of the two votes.
    let fault = match activity {
        Activity::ConflictingNotarize(fault) => {
            let (a, b) = DecodeExt::decode(fault.encode()).ok()?;
            Activity::ConflictingNotarize(ConflictingNotarize::new(notarize(a)?, notarize(b)?))
        }
        Activity::ConflictingFinalize(fault) => {
            let (a, b) = DecodeExt::decode(fault.encode()).ok()?;
            Activity::ConflictingFinalize(ConflictingFinalize::new(finalize(a)?, finalize(b)?))
        }
        Activity::NullifyFinalize(fault) => {
            let (a, b): (Nullify<S>, _) = DecodeExt::decode(fault.encode()).ok()?;
            let nullify = Nullify { round: a.round, attestation: S::project(&a.attestation)? };
            Activity::NullifyFinalize(NullifyFinalize::new(nullify, finalize(b)?))
        }
        _ => return None,
    };
    fault.verify(rng, scheme.core(), &Sequential).then_some(fault)
}
