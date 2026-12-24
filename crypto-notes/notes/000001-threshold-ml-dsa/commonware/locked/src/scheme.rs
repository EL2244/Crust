//! The certificate scheme. Outside the terms of a session it is the list scheme. Inside them its check of a batch
//! reports no vote on a proposal as verified: it holds the votes, and hands each certificate that they give to the
//! engine as a message.

use crate::ext::Spread;
use crate::forms::{Certificate, Vote};
use crate::held::Held;
use crate::judge;
use crate::locks::{Locks, Refusal, Unwinds};
use bytes::Bytes;
use chain_core::{committee::MAX_MEMBERS, vote::Proposal};
use chain_scheme::{Backend, Party, Plain, simplex};
use commonware_codec::Encode;
use commonware_consensus::simplex::types::Subject;
use commonware_cryptography::{
    Digest, PublicKey,
    certificate::{
        self, AssemblyError, Attestation, Membership, Verification, Verifier, verify_then_assemble,
    },
};
use commonware_parallel::Strategy;
use commonware_utils::{N3f1, Participant, iter::NonEmpty, ordered::Set};
use core::fmt::{Debug, Formatter, Result as FmtResult};
use rand_core::CryptoRng;
use std::sync::{Arc, atomic::Ordering::SeqCst};

/// The scheme of one epoch.
#[derive(Clone)]
pub struct Scheme<P: PublicKey, B: Backend = Plain> {
    party: Party<P, B>,
    pub(crate) locks: Option<Arc<Locks>>,
}

impl<P: PublicKey, B: Backend> Debug for Scheme<P, B> {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "Scheme({:?}, locks: {})", self.party, self.locks.is_some())
    }
}

/// A vote on a proposal in a view that the terms cover.
struct Covered<'a> {
    locks: &'a Arc<Locks>,
    proposal: Proposal,
    message: Vec<u8>,
    head: Bytes,
    finalize: bool,
}

impl<P: PublicKey, B: Backend> Scheme<P, B> {
    /// The scheme as seen from `party`, with the session that the chain has recorded for the epoch.
    ///
    /// # Panics
    ///
    /// Panics if the session is for a committee of another size.
    pub fn new(party: Party<P, B>, locks: Option<Locks>) -> Self {
        let n = party.voters().committee().size();
        assert!(locks.as_ref().is_none_or(|locks| locks.scope.session.setting.n == n), "one committee");
        Self { party, locks: locks.map(Arc::new) }
    }

    fn covered<D: Digest>(&self, subject: &Subject<'_, D>) -> Option<Covered<'_>> {
        let (proposal, finalize) = match subject {
            Subject::Notarize { proposal } => (proposal, false),
            Subject::Finalize { proposal } => (proposal, true),
            Subject::Nullify { .. } => return None,
        };
        let (locks, round) = (self.locks.as_ref()?, proposal.round);
        locks.scope.covers(round.epoch().get(), round.view().get()).then(|| {
            let (head, proposal) = (proposal.encode(), simplex::proposal(proposal));
            Covered { locks, message: locks.scope.message(&proposal), proposal, head, finalize }
        })
    }

    /// The tests that one vote allows: its form, its length and its signature.
    fn test(&self, body: &[u8], covered: Option<&Covered>, vote: &Attestation<Self>) -> Option<Held> {
        let (signer, vote) = (vote.signer.into(), vote.signature.get()?);
        match covered {
            Some(c) => c.locks.scope.test(&self.party, c.finalize, &c.message, signer, body, vote),
            None => judge::plain(&self.party, signer, body, vote),
        }
    }

    /// The vote in the form that chain and notarization call for. A panic sets the mark of a fault in signing.
    fn cast(&self, body: &[u8], c: &Covered, me: Participant) -> Result<Option<(Vote, Held)>, Refusal> {
        let (locks, me, _unwinds) = (c.locks, me.into(), Unwinds(B::faulted()));
        let made = if c.finalize { locks.share(me, &c.proposal)? } else { locks.row(me, &c.proposal)? };
        Ok(locks.scope.cast(&self.party, c.finalize, &c.message, body, made))
    }
}

impl<P: PublicKey, B: Backend> Verifier for Scheme<P, B> {
    type Subject<'a, D: Digest> = Subject<'a, D>;
    type Faults = N3f1;
    type PublicKey = P;
    type Certificate = Certificate;

    fn verify_certificate<R: CryptoRng, D: Digest>(
        &self,
        _: &mut R,
        subject: Subject<'_, D>,
        certificate: &Certificate,
        strategy: &impl Strategy,
    ) -> bool {
        let (body, checks) = (simplex::body(&subject), Spread(&self.party, strategy));
        let Some(c) = self.covered(&subject) else { return judge::listed(&checks, &body, certificate) };
        if c.locks.knows(&c.proposal, c.finalize, certificate) {
            return true;
        }
        let (valid, opened) = c.locks.scope.accepts(&checks, c.finalize, &c.message, &body, certificate);
        if valid {
            c.locks.passed(&self.party, &c.proposal, &c.head, c.finalize, certificate, opened);
        }
        valid
    }

    /// Each vote reaches the scheme as it arrives.
    fn is_batchable() -> bool {
        false
    }

    fn max_certificate_size(participants: u32) -> usize {
        Certificate::max_size(participants)
    }

    fn certificate_codec_config(&self) -> usize {
        self.party.voters().committee().size()
    }

    fn certificate_codec_config_unbounded() -> usize {
        MAX_MEMBERS
    }
}

impl<P: PublicKey, B: Backend> certificate::Scheme for Scheme<P, B> {
    type Signature = Vote;

    fn me(&self) -> Option<Membership> {
        self.party.me()
    }

    fn participants(&self) -> &Set<P> {
        self.party.voters().participants()
    }

    fn sign<D: Digest>(&self, subject: Subject<'_, D>) -> Option<Attestation<Self>> {
        let (signer, body) = (self.party.live()?, simplex::body(&subject));
        if let Some(locks) = &self.locks {
            let round = match &subject {
                Subject::Nullify { round } => *round,
                Subject::Notarize { proposal } | Subject::Finalize { proposal } => proposal.round,
            };
            locks.votes_in(
                round.epoch().get(),
                round.view().get(),
                matches!(subject, Subject::Nullify { .. }),
            );
            let again = locks.clone();
            locks.later(move || again.again::<B>());
        }
        let Some(c) = self.covered(&subject) else {
            return Some(Attestation { signer, signature: judge::sign(&self.party, &body)?.0.into() });
        };
        let cast = self.cast(&body, &c, signer);
        B::faulted().fetch_or(matches!(cast, Err(Refusal::Fault)), SeqCst);
        let (vote, held) = cast.ok()??;
        // A certificate that holds this vote reaches peers through the voter alone, which syncs its journal before
        // it reads its next message.
        let (locks, party) = (c.locks.clone(), self.party.clone());
        let Covered { proposal, head, finalize, .. } = c;
        locks
            .clone()
            .later(move || drop(locks.hold(&party, &proposal, &head, finalize, &[(signer.into(), held)])));
        Some(Attestation { signer, signature: vote.into() })
    }

    /// For a notarize vote with a row this tests form and signature alone. A vote with a share proves nothing alone.
    fn verify_attestation<R: CryptoRng, D: Digest>(
        &self,
        _: &mut R,
        subject: Subject<'_, D>,
        vote: &Attestation<Self>,
        _: &impl Strategy,
    ) -> bool {
        let held = self.test(&simplex::body(&subject), self.covered(&subject).as_ref(), vote);
        matches!(held, Some(Held::Plain(_) | Held::Row(..)))
    }

    fn verify_attestations<R, D, I>(
        &self,
        _: &mut R,
        subject: Subject<'_, D>,
        votes: I,
        strategy: &impl Strategy,
    ) -> Verification<Self>
    where
        R: CryptoRng,
        D: Digest,
        I: IntoIterator<Item = Attestation<Self>>,
        I::IntoIter: Send,
    {
        let (body, covered) = (simplex::body(&subject), self.covered(&subject));
        let (passed, mut invalid) = strategy.map_partition_collect_vec(votes.into_iter(), |vote| {
            let held = self.test(&body, covered.as_ref(), &vote);
            (vote.signer, held.map(|held| (vote, held)))
        });
        let mut verified = Vec::new();
        match covered {
            Some(c) => {
                let held: Vec<_> =
                    passed.into_iter().map(|(vote, held)| (vote.signer.into(), held)).collect();
                let malformed = c.locks.hold(&self.party, &c.proposal, &c.head, c.finalize, &held);
                invalid.extend(malformed.into_iter().map(Participant::from_usize));
            }
            None => verified.extend(passed.into_iter().map(|(vote, _)| vote)),
        }
        invalid.sort();
        invalid.dedup();
        Verification::new(verified, invalid)
    }

    fn optimistic_assemble<'a, R, D, I, J>(
        &self,
        rng: &mut R,
        subject: Subject<'_, D>,
        pending: I,
        verified: J,
        strategy: &impl Strategy,
    ) -> Result<Certificate, Verification<Self>>
    where
        R: CryptoRng,
        D: Digest,
        I: IntoIterator<Item = Attestation<Self>>,
        I::IntoIter: ExactSizeIterator + Send,
        J: IntoIterator<Item = &'a Attestation<Self>>,
        J::IntoIter: Send,
    {
        if self.covered(&subject).is_some() {
            return Err(self.verify_attestations::<_, D, _>(rng, subject, pending, strategy));
        }
        verify_then_assemble::<Self, _, D, _, _>(self, rng, subject, pending, verified, strategy)
    }

    /// Lists alone are assembled here.
    fn assemble<I>(&self, votes: NonEmpty<I>, _: &impl Strategy) -> Result<Certificate, AssemblyError>
    where
        I: Iterator<Item = Attestation<Self>> + Send,
    {
        let signed = votes
            .into_iter()
            .map(|vote| {
                let found = vote.signature.get().and_then(judge::unsigned);
                found.map(|found| (vote.signer, found)).ok_or(AssemblyError::MalformedSignature(vote.signer))
            })
            .collect::<Result<Vec<_>, _>>()?;
        self.party.certificate(signed.into_iter()).map(Certificate::List)
    }

    /// A finalize vote with a share convinces no outsider.
    fn is_attributable() -> bool {
        false
    }
}
