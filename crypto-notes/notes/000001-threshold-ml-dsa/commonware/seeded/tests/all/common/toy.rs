//! A toy side half. One key, which each party holds, gives a value for each round and a pad for each member. A vote
//! carries the value under the pad of its signer, and a certificate the value. It signs no block and hides nothing.

use super::Id;
use bytes::BufMut;
use chain_seeded::Half;
use commonware_codec::{Buf, Encode, Error, FixedSize, Read, ReadExt, Write};
use commonware_consensus::{simplex::types::Subject, types::Round};
use commonware_cryptography::{
    Digest, Hasher, Sha256,
    certificate::{self, AssemblyError, Attestation, Membership, Scheme, Verification, Verifier},
};
use commonware_parallel::Strategy;
use commonware_utils::{
    N3f1, Participant,
    iter::NonEmpty,
    ordered::{Quorum, Set},
    sync::Mutex,
};
use rand_core::CryptoRng;
use std::{collections::BTreeMap, sync::Arc};

/// 32 bytes, of which not all are 255.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Mark([u8; 32]);

impl Write for Mark {
    fn write(&self, buf: &mut impl BufMut) {
        self.0.write(buf);
    }
}

impl Read for Mark {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let bytes = <[u8; 32]>::read(buf)?;
        if bytes == [255; 32] { Err(Error::Invalid("Mark", "all bits set")) } else { Ok(Self(bytes)) }
    }
}

impl FixedSize for Mark {
    const SIZE: usize = 32;
}

/// The toy half of a validator or an observer. It remembers each value that has passed, and counts its votes.
#[derive(Clone, Debug)]
pub struct Toy {
    participants: Set<Id>,
    key: [u8; 32],
    me: Option<Membership>,
    passed: Arc<Mutex<BTreeMap<Round, Mark>>>,
    signed: Arc<Mutex<usize>>,
}

impl Toy {
    pub fn new(participants: Set<Id>, key: [u8; 32], me: Option<Membership>) -> Self {
        Self { participants, key, me, passed: Arc::default(), signed: Arc::default() }
    }

    pub fn signed(&self) -> usize {
        *self.signed.lock()
    }

    fn value(&self, round: Round) -> Mark {
        Mark(Sha256::hash(&[&self.key, b"value", &round.encode()]).0)
    }

    /// Puts the pad of a member on, or takes it off.
    fn padded(&self, who: Participant, mark: Mark) -> Mark {
        let pad = Sha256::hash(&[&self.key, b"pad", &who.get().to_be_bytes()]).0;
        Mark(std::array::from_fn(|i| mark.0[i] ^ pad[i]))
    }
}

const fn round_of<D: Digest>(subject: &Subject<'_, D>) -> Round {
    match subject {
        Subject::Nullify { round } => *round,
        Subject::Notarize { proposal } | Subject::Finalize { proposal } => proposal.round,
    }
}

impl Half for Toy {
    fn subject<D: Digest>(subject: Subject<'_, D>) -> Subject<'_, D> {
        subject
    }
}

impl Verifier for Toy {
    type Subject<'a, D: Digest> = Subject<'a, D>;
    type Faults = N3f1;
    type PublicKey = Id;
    type Certificate = Mark;

    fn verify_certificate<R, D: Digest>(
        &self,
        _: &mut R,
        subject: Subject<D>,
        certificate: &Mark,
        _: &impl Strategy,
    ) -> bool {
        let round = round_of(&subject);
        let passes = *certificate == self.value(round);
        if passes {
            self.passed.lock().insert(round, *certificate);
        }
        passes
    }

    fn is_batchable() -> bool {
        true
    }

    fn max_certificate_size(_: u32) -> usize {
        Mark::SIZE
    }

    fn certificate_codec_config(&self) {}

    fn certificate_codec_config_unbounded() {}
}

impl Scheme for Toy {
    type Signature = Mark;

    fn me(&self) -> Option<Membership> {
        self.me
    }

    fn participants(&self) -> &Set<Id> {
        &self.participants
    }

    fn sign<D: Digest>(&self, subject: Subject<D>) -> Option<Attestation<Self>> {
        let Some(Membership::Signer(signer)) = self.me else { return None };
        *self.signed.lock() += 1;
        Some(Attestation { signer, signature: self.padded(signer, self.value(round_of(&subject))).into() })
    }

    fn verify_attestation<R, D: Digest>(
        &self,
        _: &mut R,
        subject: Subject<D>,
        vote: &Attestation<Self>,
        _: &impl Strategy,
    ) -> bool {
        let wanted = self.padded(vote.signer, self.value(round_of(&subject)));
        (vote.signer.get() as usize) < self.participants.len() && vote.signature.get() == Some(&wanted)
    }

    /// The second certificate of a round takes the value of the first, and reads no vote.
    fn optimistic_assemble<'a, R, D, I, J>(
        &self,
        rng: &mut R,
        subject: Subject<'_, D>,
        pending: I,
        verified: J,
        strategy: &impl Strategy,
    ) -> Result<Mark, Verification<Self>>
    where
        R: CryptoRng,
        D: Digest,
        I: IntoIterator<Item = Attestation<Self>>,
        I::IntoIter: ExactSizeIterator + Send,
        J: IntoIterator<Item = &'a Attestation<Self>>,
        J::IntoIter: Send,
    {
        let known = self.passed.lock().get(&round_of(&subject)).copied();
        match known {
            Some(value) => Ok(value),
            None => certificate::optimistic_assemble::<Self, _, D, _, _>(
                self, rng, subject, pending, verified, strategy,
            ),
        }
    }

    /// The value in the votes of the lowest quorum of signers, if they agree.
    fn assemble<I>(&self, votes: NonEmpty<I>, _: &impl Strategy) -> Result<Mark, AssemblyError>
    where
        I: Iterator<Item = Attestation<Self>> + Send,
    {
        let mut values = BTreeMap::new();
        for vote in votes {
            let mark = vote.signature.get().ok_or(AssemblyError::MalformedSignature(vote.signer))?;
            values.insert(vote.signer, self.padded(vote.signer, *mark));
        }
        let quorum = self.participants.quorum::<N3f1>() as usize;
        let lowest: Vec<_> = values.into_values().take(quorum).collect();
        let agree = lowest.len() == quorum && lowest.iter().all(|value| *value == lowest[0]);
        if agree { Ok(lowest[0]) } else { Err(AssemblyError::RecoveryFailed) }
    }

    fn is_attributable() -> bool {
        false
    }
}
