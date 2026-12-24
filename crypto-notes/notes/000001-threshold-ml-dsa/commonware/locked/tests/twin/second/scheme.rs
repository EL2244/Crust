//! The second form of the certificate scheme.

use super::locks::{Held, Locks};
use crate::forms::{Certificate, PLAIN, SALTED, SIGNED, Vote};
use crate::twin::planted;
use bytes::Bytes;
use chain_core::{SIGNATURE, committee::MAX_MEMBERS, list, vote::Proposal};
use chain_scheme::{Backend, List, Party, Plain, Signature, simplex};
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
use freshet::{Claim, Opened, notarization::statement};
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
    head: Bytes,
    finalize: bool,
}

fn signature(bytes: &[u8]) -> Option<Signature> {
    Signature::new(Bytes::copy_from_slice(bytes))
}

impl<P: PublicKey, B: Backend> Scheme<P, B> {
    /// The scheme as seen from `party`, with the session that the chain has recorded for the epoch.
    ///
    /// # Panics
    ///
    /// Panics if the session is for a committee of another size.
    pub fn new(party: Party<P, B>, locks: Option<Locks>) -> Self {
        let n = party.voters().committee().size();
        assert!(locks.as_ref().is_none_or(|locks| locks.session.setting.n == n), "one committee");
        Self { party, locks: locks.map(Arc::new) }
    }

    fn covered<D: Digest>(&self, subject: &Subject<'_, D>) -> Option<Covered<'_>> {
        let (proposal, finalize) = match subject {
            Subject::Notarize { proposal } => (proposal, false),
            Subject::Finalize { proposal } => (proposal, true),
            Subject::Nullify { .. } => return None,
        };
        let (locks, round) = (self.locks.as_ref()?, proposal.round);
        locks.covers(round.epoch().get(), round.view().get()).then(|| Covered {
            locks,
            proposal: simplex::proposal(proposal),
            head: proposal.encode(),
            finalize,
        })
    }

    /// The tests that one vote allows: its form, its length and its signature.
    fn test(&self, body: &[u8], covered: Option<&Covered>, vote: &Attestation<Self>) -> Option<Held> {
        let (signer, vote) = (vote.signer, vote.signature.get()?);
        match (vote.form(), covered) {
            (PLAIN, _) => {
                let bytes = vote.content(SIGNATURE)?;
                self.party.verify(signer, body, &bytes).then_some(Held::Plain(signature(&bytes)?))
            }
            (SALTED, Some(c)) if !c.finalize || planted(20) == 1 => {
                let session = &c.locks.session;
                let bytes = vote.content(SIGNATURE + session.setting.first_len())?;
                let (signed, row) = bytes.split_at(SIGNATURE);
                let body = statement(session.tab(), &row[..32], &c.locks.message(&c.proposal));
                self.party
                    .verify(signer, &body, signed)
                    .then_some(Held::Row(signature(signed)?, row.to_vec()))
            }
            (SIGNED, Some(c))
                if c.finalize && usize::from(signer) < c.locks.session.setting.n - planted(22) =>
            {
                Some(Held::Share(vote.content(c.locks.session.setting.second_len())?))
            }
            _ => None,
        }
    }

    /// The vote in the form that chain and notarization call for. On an error, sign sets the mark of a fault.
    fn cast(&self, body: &[u8], c: &Covered, me: Participant) -> Result<Option<(Vote, Held)>, ()> {
        if c.finalize {
            if let Some(share) = c.locks.share(me.into(), &c.proposal)? {
                return Ok(Some((Vote::new(SIGNED, &[&share]), Held::Share(share))));
            }
        } else if let Some(row) = c.locks.row(me.into(), &c.proposal)? {
            let body = statement(c.locks.session.tab(), &row[..32], &c.locks.message(&c.proposal));
            let signed = self.party.sign(&body).map(|(_, signed)| signed);
            return Ok(signed.map(|s| (Vote::new(SALTED, &[s.as_ref(), &row]), Held::Row(s, row))));
        }
        Ok(self.party.sign(body).map(|(_, s)| (Vote::new(PLAIN, &[s.as_ref()]), Held::Plain(s))))
    }

    /// Step V2 with the checks spread over `strategy`.
    fn opens(
        &self,
        c: &Covered,
        list: &List,
        opened: &[u8],
        strategy: &impl Strategy,
    ) -> Option<(Vec<u8>, Opened)> {
        let session = &c.locks.session;
        let head = [&session.tab()[..], opened].concat();
        let claim = Claim::read(&session.setting, &c.locks.message(&c.proposal), &head).ok()?;
        let n = session.setting.n;
        let signers = list::signers(n, session.setting.t, list.bytes())?;
        let signed = |(j, i): (usize, usize)| {
            let signature = list::signature(n, list.bytes(), j);
            let valid = self.party.verify(Participant::from_usize(i), &claim.statement(i + 1), signature);
            valid.then_some(()).ok_or(())
        };
        strategy.try_map_collect_vec(signers.into_iter().enumerate(), signed).ok()?;
        Some((head, claim.accept()))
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
        let covered = self.covered(&subject);
        if covered.as_ref().is_some_and(|c| c.locks.knows(&c.proposal, c.finalize, certificate)) {
            return true;
        }
        let mut opened = None;
        let valid = match (certificate, &covered) {
            (Certificate::List(list), _) => {
                self.party.check_certificate(&simplex::body(&subject), list, strategy)
            }
            (Certificate::Salted(list, bytes), Some(c)) if !c.finalize => {
                opened = self.opens(c, list, bytes, strategy);
                opened.is_some()
            }
            (Certificate::Signed(bytes), Some(c)) if c.finalize || planted(21) == 1 => {
                c.locks.session.carded.verify(&c.locks.message(&c.proposal), bytes)
            }
            _ => false,
        };
        if let Some(c) = covered.filter(|_| valid) {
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
            locks.later(move || again.again());
        }
        let Some(c) = self.covered(&subject) else {
            let (_, signed) = self.party.sign(&body)?;
            return Some(Attestation { signer, signature: Vote::new(PLAIN, &[signed.as_ref()]).into() });
        };
        let Ok(cast) = self.cast(&body, &c, signer) else {
            B::faulted().store(true, SeqCst);
            return None;
        };
        let (vote, held) = cast?;
        // A certificate that holds this vote reaches peers through the voter alone, which syncs its journal before
        // it reads its next message.
        let (locks, party) = (c.locks.clone(), self.party.clone());
        let Covered { proposal, head, finalize, .. } = c;
        locks
            .clone()
            .later(move || drop(locks.hold(&party, &proposal, &head, finalize, vec![(signer, held)])));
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
                let held = passed.into_iter().map(|(vote, held)| (vote.signer, held)).collect();
                invalid.extend(c.locks.hold(&self.party, &c.proposal, &c.head, c.finalize, held));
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
        let mut entries = Vec::new();
        for vote in votes {
            let plain = vote.signature.get().filter(|cast| cast.form() == PLAIN);
            let content = plain.and_then(|cast| cast.content(SIGNATURE));
            let Some(found) = content.and_then(|bytes| signature(&bytes)) else {
                return Err(AssemblyError::MalformedSignature(vote.signer));
            };
            entries.push((vote.signer, found));
        }
        Ok(Certificate::List(self.party.certificate(entries.into_iter())?))
    }

    /// A finalize vote with a share convinces no outsider.
    fn is_attributable() -> bool {
        false
    }
}
