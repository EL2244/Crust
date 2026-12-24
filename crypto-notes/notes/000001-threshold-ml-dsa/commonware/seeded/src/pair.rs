//! The product of two certificate schemes over one committee.
//!
//! A vote passes if both of its signatures pass, and a certificate if both of its certificates
//! pass. So whatever passes under the pair passes under the main half, and finality needs no
//! property of the side half. Neither signature covers the other.

use crate::{
    Half,
    rules::{self, Role, Verdicts},
};
use bytes::BufMut;
use commonware_codec::{Buf, EncodeSize, Error, FixedSize, Read, ReadExt, Write, types::lazy::Lazy};
use commonware_consensus::simplex::types::Subject;
use commonware_cryptography::{
    Digest,
    certificate::{AssemblyError, Attestation, Membership, Scheme, Verification, Verifier},
};
use commonware_parallel::Strategy;
use commonware_utils::{N3f1, Participant, iter::NonEmpty, ordered::Set};
use rand::rngs::StdRng;
use rand_core::{CryptoRng, SeedableRng};
use std::hash::{Hash, Hasher};

/// Two schemes over the same ordered committee.
#[derive(Clone, Debug)]
pub struct Pair<M, S> {
    main: M,
    side: S,
    keeps_role: bool,
}

impl<M: Half, S: Half<PublicKey = M::PublicKey>> Pair<M, S> {
    /// Joins two schemes of one validator or observer.
    ///
    /// Returns `None` if they order different committees or place the validator differently.
    /// Each half must know its committee.
    pub fn new(main: M, side: S) -> Option<Self> {
        if main.participants() != side.participants() || !rules::one_place(role(&main), role(&side)) {
            return None;
        }
        Some(Self { main, side, keeps_role: false })
    }

    /// Joins two schemes with no test of their committees, for a side half that knows none.
    ///
    /// The result checks certificates alone and must not be given votes. On a vote such a half
    /// may panic.
    pub const fn for_certificates(main: M, side: S) -> Self {
        Self { main, side, keeps_role: false }
    }

    /// For a validator that restarts inside an epoch in which it has voted, with the key of one half
    /// gone: it keeps the role of a signer and signs nothing.
    pub const fn keeping_role(mut self) -> Self {
        self.keeps_role = true;
        self
    }

    /// The half on which finality and evidence rest.
    pub const fn main(&self) -> &M {
        &self.main
    }

    /// The other half.
    pub const fn side(&self) -> &S {
        &self.side
    }
}

/// One signature of each scheme: the side half first, then the main half.
///
/// Each half decodes only when it is read.
#[derive(Debug)]
pub struct Signature<M: Scheme, S: Scheme> {
    pub side: Lazy<S::Signature>,
    pub main: Lazy<M::Signature>,
}

impl<M: Scheme, S: Scheme> Clone for Signature<M, S> {
    fn clone(&self) -> Self {
        Self { side: self.side.clone(), main: self.main.clone() }
    }
}

impl<M: Scheme, S: Scheme> PartialEq for Signature<M, S> {
    fn eq(&self, other: &Self) -> bool {
        self.side == other.side && self.main == other.main
    }
}

impl<M: Scheme, S: Scheme> Eq for Signature<M, S> {}

impl<M: Scheme, S: Scheme> Hash for Signature<M, S> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.side.hash(state);
        self.main.hash(state);
    }
}

impl<M: Scheme, S: Scheme> Write for Signature<M, S> {
    fn write(&self, buf: &mut impl BufMut) {
        self.side.write(buf);
        self.main.write(buf);
    }
}

impl<M: Scheme, S: Scheme> Read for Signature<M, S> {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let side = Lazy::read(buf)?;
        let main = Lazy::read(buf)?;
        Ok(Self { side, main })
    }
}

impl<M: Scheme, S: Scheme> FixedSize for Signature<M, S> {
    const SIZE: usize = S::Signature::SIZE + M::Signature::SIZE;
}

/// One certificate of each scheme: the side half first, then the main half.
#[derive(Debug)]
pub struct Certificate<M: Scheme, S: Scheme> {
    pub side: S::Certificate,
    pub main: M::Certificate,
}

impl<M: Scheme, S: Scheme> Clone for Certificate<M, S> {
    fn clone(&self) -> Self {
        Self { side: self.side.clone(), main: self.main.clone() }
    }
}

impl<M: Scheme, S: Scheme> PartialEq for Certificate<M, S> {
    fn eq(&self, other: &Self) -> bool {
        self.side == other.side && self.main == other.main
    }
}

impl<M: Scheme, S: Scheme> Eq for Certificate<M, S> {}

impl<M: Scheme, S: Scheme> Hash for Certificate<M, S> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.side.hash(state);
        self.main.hash(state);
    }
}

impl<M: Scheme, S: Scheme> Write for Certificate<M, S> {
    fn write(&self, buf: &mut impl BufMut) {
        self.side.write(buf);
        self.main.write(buf);
    }
}

impl<M: Scheme, S: Scheme> EncodeSize for Certificate<M, S> {
    fn encode_size(&self) -> usize {
        self.side.encode_size() + self.main.encode_size()
    }
}

impl<M: Scheme, S: Scheme> Read for Certificate<M, S> {
    type Cfg = (<M::Certificate as Read>::Cfg, <S::Certificate as Read>::Cfg);

    fn read_cfg(buf: &mut impl Buf, (main, side): &Self::Cfg) -> Result<Self, Error> {
        let side = S::Certificate::read_cfg(buf, side)?;
        let main = M::Certificate::read_cfg(buf, main)?;
        Ok(Self { side, main })
    }
}

/// The main half of a vote.
pub fn main_half<M: Scheme, S: Scheme>(signer: Participant, signature: &Signature<M, S>) -> Attestation<M> {
    Attestation { signer, signature: signature.main.clone() }
}

/// The side half of a vote.
pub fn side_half<M: Scheme, S: Scheme>(signer: Participant, signature: &Signature<M, S>) -> Attestation<S> {
    Attestation { signer, signature: signature.side.clone() }
}

/// Splits votes into their halves, and names the signers whose vote does not split.
#[allow(clippy::type_complexity)]
fn split<'a, M, S>(
    votes: impl IntoIterator<Item = &'a Attestation<Pair<M, S>>>,
) -> (Vec<Attestation<M>>, Vec<Attestation<S>>, Vec<Participant>)
where
    M: Half,
    S: Half<PublicKey = M::PublicKey>,
{
    let (mut main, mut side, mut malformed) = (Vec::new(), Vec::new(), Vec::new());
    for vote in votes {
        match vote.signature.get() {
            Some(signature) => {
                main.push(main_half(vote.signer, signature));
                side.push(side_half(vote.signer, signature));
            }
            None => malformed.push(vote.signer),
        }
    }
    (main, side, malformed)
}

fn role(scheme: &impl Scheme) -> Option<Role> {
    scheme.me().map(|me| match me {
        Membership::Signer(index) => Role::Signer(index.get()),
        Membership::Member(index) => Role::Member(index.get()),
    })
}

fn indexes(who: impl IntoIterator<Item = Participant>) -> Vec<u32> {
    who.into_iter().map(|who| who.get()).collect()
}

fn verdicts<S: Scheme>(result: Verification<S>) -> Verdicts {
    let passed = indexes(result.verified.iter().map(|vote| vote.signer));
    Verdicts { passed, failed: indexes(result.invalid) }
}

/// The verdicts on whole votes from those on their halves.
fn merge<S: Scheme>(
    votes: Vec<Attestation<S>>,
    main: &Verdicts,
    side: &Verdicts,
    malformed: Vec<Participant>,
) -> Verification<S> {
    let signers = indexes(votes.iter().map(|vote| vote.signer));
    let (accepted, named) = rules::judge(&signers, main, side, &indexes(malformed));
    let verified = votes.into_iter().zip(accepted).filter_map(|(vote, ok)| ok.then_some(vote)).collect();
    Verification::new(verified, named.into_iter().map(Participant::new).collect())
}

impl<M: Half, S: Half<PublicKey = M::PublicKey>> Half for Pair<M, S> {
    fn subject<D: Digest>(subject: Subject<'_, D>) -> Subject<'_, D> {
        subject
    }
}

impl<M: Half, S: Half<PublicKey = M::PublicKey>> Verifier for Pair<M, S> {
    type Subject<'a, D: Digest> = Subject<'a, D>;
    type Faults = N3f1;
    type PublicKey = M::PublicKey;
    type Certificate = Certificate<M, S>;

    fn verify_certificate<R: CryptoRng, D: Digest>(
        &self,
        rng: &mut R,
        subject: Subject<'_, D>,
        certificate: &Self::Certificate,
        strategy: &impl Strategy,
    ) -> bool {
        let mut side_rng = StdRng::from_rng(&mut *rng);
        let mut main_rng = StdRng::from_rng(rng);
        let (main, side) = strategy.join(
            || {
                self.main.verify_certificate::<_, D>(
                    &mut main_rng,
                    M::subject(subject),
                    &certificate.main,
                    strategy,
                )
            },
            || {
                self.side.verify_certificate::<_, D>(
                    &mut side_rng,
                    S::subject(subject),
                    &certificate.side,
                    strategy,
                )
            },
        );
        main && side
    }

    fn verify_certificates<'a, R, D, I>(
        &self,
        rng: &mut R,
        certificates: NonEmpty<I>,
        strategy: &impl Strategy,
    ) -> bool
    where
        R: CryptoRng,
        D: Digest,
        I: Iterator<Item = (Subject<'a, D>, &'a Self::Certificate)>,
    {
        let (first, rest) = certificates.into_parts();
        let rest: Vec<_> = rest.collect();
        let main = NonEmpty::new(
            (M::subject(first.0), &first.1.main),
            rest.iter().map(|(s, c)| (M::subject(*s), &c.main)),
        );
        let side = NonEmpty::new(
            (S::subject(first.0), &first.1.side),
            rest.iter().map(|(s, c)| (S::subject(*s), &c.side)),
        );
        self.main.verify_certificates::<_, D, _>(rng, main, strategy)
            && self.side.verify_certificates::<_, D, _>(rng, side, strategy)
    }

    fn is_batchable() -> bool {
        M::is_batchable() || S::is_batchable()
    }

    fn max_certificate_size(participants: u32) -> usize {
        M::max_certificate_size(participants) + S::max_certificate_size(participants)
    }

    fn certificate_codec_config(&self) -> <Self::Certificate as Read>::Cfg {
        (self.main.certificate_codec_config(), self.side.certificate_codec_config())
    }

    fn certificate_codec_config_unbounded() -> <Self::Certificate as Read>::Cfg {
        (M::certificate_codec_config_unbounded(), S::certificate_codec_config_unbounded())
    }
}

impl<M: Half, S: Half<PublicKey = M::PublicKey>> Scheme for Pair<M, S> {
    type Signature = Signature<M, S>;

    /// A validator signs only if it can sign both halves.
    fn me(&self) -> Option<Membership> {
        rules::role(role(&self.main), role(&self.side), self.keeps_role).map(|role| match role {
            Role::Signer(index) => Membership::Signer(Participant::new(index)),
            Role::Member(index) => Membership::Member(Participant::new(index)),
        })
    }

    fn participants(&self) -> &Set<Self::PublicKey> {
        self.main.participants()
    }

    fn sign<D: Digest>(&self, subject: Subject<'_, D>) -> Option<Attestation<Self>> {
        let side = self.side.sign::<D>(S::subject(subject))?;
        let main = self.main.sign::<D>(M::subject(subject))?;
        Some(Attestation {
            signer: main.signer,
            signature: Signature { side: side.signature, main: main.signature }.into(),
        })
    }

    fn verify_attestation<R: CryptoRng, D: Digest>(
        &self,
        rng: &mut R,
        subject: Subject<'_, D>,
        vote: &Attestation<Self>,
        strategy: &impl Strategy,
    ) -> bool {
        let Some(signature) = vote.signature.get() else {
            return false;
        };
        let main = main_half(vote.signer, signature);
        let side = side_half(vote.signer, signature);
        self.main.verify_attestation::<_, D>(rng, M::subject(subject), &main, strategy)
            && self.side.verify_attestation::<_, D>(rng, S::subject(subject), &side, strategy)
    }

    fn verify_attestations<R, D, I>(
        &self,
        rng: &mut R,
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
        let votes: Vec<_> = votes.into_iter().collect();
        let (main, side, malformed) = split(&votes);
        let mut side_rng = StdRng::from_rng(&mut *rng);
        let mut main_rng = StdRng::from_rng(rng);
        let (main, side) = strategy.join(
            || self.main.verify_attestations::<_, D, _>(&mut main_rng, M::subject(subject), main, strategy),
            || self.side.verify_attestations::<_, D, _>(&mut side_rng, S::subject(subject), side, strategy),
        );
        merge(votes, &verdicts(main), &verdicts(side), malformed)
    }

    /// Each half assembles in its own best way. If either fails, every pending vote gets a
    /// verdict on both halves, since the caller assembles accepted votes with no further check.
    fn optimistic_assemble<'a, R, D, I, J>(
        &self,
        rng: &mut R,
        subject: Subject<'_, D>,
        pending: I,
        verified: J,
        strategy: &impl Strategy,
    ) -> Result<Self::Certificate, Verification<Self>>
    where
        R: CryptoRng,
        D: Digest,
        I: IntoIterator<Item = Attestation<Self>>,
        I::IntoIter: ExactSizeIterator + Send,
        J: IntoIterator<Item = &'a Attestation<Self>>,
        J::IntoIter: Send,
    {
        let pending: Vec<_> = pending.into_iter().collect();
        let (main_pending, side_pending, malformed) = split(&pending);
        let (main_verified, side_verified, _) = split(verified);
        let mut side_rng = StdRng::from_rng(&mut *rng);
        let mut main_rng = StdRng::from_rng(&mut *rng);
        let (main, side) = strategy.join(
            || {
                self.main.optimistic_assemble::<_, D, _, _>(
                    &mut main_rng,
                    M::subject(subject),
                    main_pending.clone(),
                    &main_verified,
                    strategy,
                )
            },
            || {
                self.side.optimistic_assemble::<_, D, _, _>(
                    &mut side_rng,
                    S::subject(subject),
                    side_pending.clone(),
                    &side_verified,
                    strategy,
                )
            },
        );
        let (main, side) = match (main, side) {
            (Ok(main), Ok(side)) => return Ok(Certificate { side, main }),
            (main, side) => (main.err(), side.err()),
        };
        let main = main.unwrap_or_else(|| {
            self.main.verify_attestations::<_, D, _>(rng, M::subject(subject), main_pending, strategy)
        });
        let side = side.unwrap_or_else(|| {
            self.side.verify_attestations::<_, D, _>(rng, S::subject(subject), side_pending, strategy)
        });
        Err(merge(pending, &verdicts(main), &verdicts(side), malformed))
    }

    fn assemble<I>(
        &self,
        votes: NonEmpty<I>,
        strategy: &impl Strategy,
    ) -> Result<Self::Certificate, AssemblyError>
    where
        I: Iterator<Item = Attestation<Self>> + Send,
    {
        let votes: Vec<_> = votes.into_iter().collect();
        let (main, side, malformed) = split(&votes);
        if let Some(signer) = malformed.first() {
            return Err(AssemblyError::MalformedSignature(*signer));
        }
        let main = NonEmpty::try_new(main.into_iter()).ok_or(AssemblyError::RecoveryFailed)?;
        let side = NonEmpty::try_new(side.into_iter()).ok_or(AssemblyError::RecoveryFailed)?;
        Ok(Certificate {
            main: self.main.assemble(main, strategy)?,
            side: self.side.assemble(side, strategy)?,
        })
    }

    /// A vote that passes holds a signature of the attributable half, which nobody else can make.
    /// A vote that fails can still be evidence: see [`evidence`](crate::evidence).
    fn is_attributable() -> bool {
        M::is_attributable() || S::is_attributable()
    }
}
