//! A certificate scheme that charges its work to the simulated clock, and the measurement of that work.
use crate::{cpu, lattice};
use bytes::Bytes;
use commonware_codec::{Decode, DecodeExt, Encode, Read, ReadExt};
use commonware_consensus::{
    simplex::{
        elector::{self, Input, Terms},
        scheme,
        types::{Proposal, Subject},
    },
    types::{Epoch, Round, View},
};
use commonware_cryptography::{
    ChaCha20Poly1305, Cipher, Digest, Hasher,
    certificate::{AssemblyError, Attestation, Membership, Scheme, Subject as _, Verification, Verifier},
};
use commonware_math::algebra::Random;
use commonware_parallel::{Sequential, Strategy};
use commonware_utils::{
    Participant,
    iter::NonEmpty,
    non_empty,
    ordered::Set,
    sync::{Mutex, MutexGuard},
};
use rand::{SeedableRng, rngs::StdRng};
use rand_core::CryptoRng;
use std::{
    cmp::Ordering,
    collections::{BTreeSet, HashMap},
    fmt::Debug,
    future::Future,
    marker::PhantomData,
    sync::Arc,
};

/// The costs of a scheme's calls for one size of committee, in nanoseconds.
///
/// They leave out the time inside ML-DSA, which is charged call by call, since a list scheme skips the
/// signatures that it has checked before.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Costs {
    /// Signing a vote.
    pub sign: f64,
    /// Checking one vote by the call for a single vote.
    pub single: f64,
    /// Checking votes in a batch: a fixed part, and a part for each vote.
    pub votes: [f64; 2],
    /// Forming a certificate from a quorum: a fixed part, and a part for each vote not yet checked. The
    /// first pair is for the first certificate of a view, and the second for a later one.
    pub form: [[f64; 2]; 2],
    /// Assembling a quorum of checked votes.
    pub assemble: f64,
    /// Checking the first certificate of a view, and a later one.
    pub certificate: [f64; 2],
}

/// Times a call on fresh inputs, and gives the median of the time outside ML-DSA. What the call gives back is
/// dropped after the clock has stopped, since the engine keeps it.
fn time<I, O>(mut input: impl FnMut(u64) -> I, mut call: impl FnMut(I) -> O) -> f64 {
    let (mut samples, begin) = (Vec::new(), cpu::thread_time());
    while samples.len() < 5 || (samples.len() < 41 && cpu::thread_time() - begin < 300_000_000) {
        let input = input(samples.len() as u64);
        let (inside, start) = (lattice::spent(), cpu::thread_time());
        let kept = call(input);
        samples.push((cpu::thread_time() - start).saturating_sub(lattice::spent() - inside) as f64);
        drop(kept);
    }
    samples.sort_by(f64::total_cmp);
    samples[samples.len() / 2]
}

/// A quorum of votes as the last of `schemes` holds it: those of others as bytes, and last its own as a value.
fn held<D: Digest, S: scheme::Scheme<D>>(
    schemes: &[S],
    subject: Subject<'_, D>,
    seed: u64,
) -> Vec<Attestation<S>> {
    let (me, others) = schemes.split_last().expect("a committee");
    let sign = |scheme: &S| scheme.sign::<D>(subject).expect("a signer");
    // A drawn quorum, since the first places make the recovery of a threshold signature cheap.
    let more = others.len() - others.len() / 3;
    let drawn = rand::seq::index::sample(&mut StdRng::seed_from_u64(seed), others.len(), more);
    let came = drawn.into_iter().map(|i| Attestation::decode(sign(&others[i]).encode()).expect("a vote"));
    came.chain([sign(me)]).collect()
}

impl Costs {
    /// Measures the calls of a scheme on this machine. As in the engine, a timed call decodes certificates
    /// and the signatures of unchecked votes, while a checked vote keeps what was decoded before. The
    /// validator's own vote counts as checked.
    pub fn measure<H: Hasher, S: scheme::Scheme<H::Digest>>(schemes: &[S]) -> Self {
        // The votes of others in a quorum.
        let more = schemes.len() - 1 - (schemes.len() - 1) / 3;
        let (mut rng, me) = (StdRng::seed_from_u64(0), &schemes[schemes.len() - 1]);
        let mut views = 0;
        let mut fresh = || {
            views += 1;
            let round = Round::new(Epoch::zero(), View::new(views));
            Proposal::new(round, View::new(views - 1), H::hash(&[&views.to_be_bytes()]))
        };
        // A later certificate is a finalization, formed or checked after the notarization of its view.
        fn about<D: Digest>(proposal: &Proposal<D>, later: bool) -> Subject<'_, D> {
            if later { Subject::Finalize { proposal } } else { Subject::Notarize { proposal } }
        }
        let cast = |proposal: &Proposal<H::Digest>, later: bool| {
            held(schemes, about(proposal, later), proposal.round.view().get())
        };
        let votes = |proposal: &Proposal<H::Digest>| cast(proposal, false);
        let first = |proposal: &Proposal<H::Digest>| {
            let (mut rng, subject) = (StdRng::seed_from_u64(0), about(proposal, false));
            let formed = me.optimistic_assemble::<_, H::Digest, _, _>(
                &mut rng,
                subject,
                votes(proposal),
                [],
                &Sequential,
            );
            assert!(formed.is_ok());
        };
        let sign = time(|_| fresh(), |proposal| me.sign::<H::Digest>(about(&proposal, false)));
        let one = |_| {
            let proposal = fresh();
            (votes(&proposal).swap_remove(0), proposal)
        };
        let single = time(one, |(vote, proposal)| {
            assert!(me.verify_attestation::<_, H::Digest>(
                &mut rng,
                about(&proposal, false),
                &vote,
                &Sequential
            ));
            vote
        });
        let mut check = |count: usize| {
            let input = |_| {
                let proposal = fresh();
                let mut votes = votes(&proposal);
                votes.truncate(count);
                (votes, proposal)
            };
            time(input, |(votes, proposal)| {
                let subject = Subject::Notarize { proposal: &proposal };
                let checked =
                    me.verify_attestations::<_, H::Digest, _>(&mut rng, subject, votes, &Sequential);
                assert!(checked.invalid.is_empty());
                checked
            })
        };
        let line = |one: f64, all: f64| {
            let each = ((all - one) / (more - 1) as f64).max(0.0);
            [(one - each).max(0.0), each]
        };
        let checks = line(check(1), check(more));
        let mut form = |pending: usize, later: bool| {
            let input = |_| {
                let proposal = fresh();
                if later {
                    first(&proposal);
                }
                let (mut votes, mut rng) = (cast(&proposal, later), StdRng::seed_from_u64(0));
                let own = votes.split_off(more);
                let (checked, subject) = (votes.split_off(pending), about(&proposal, later));
                let checked =
                    me.verify_attestations::<_, H::Digest, _>(&mut rng, subject, checked, &Sequential);
                (votes, [checked.verified, own].concat(), proposal)
            };
            time(input, |(votes, checked, proposal)| {
                let subject = about(&proposal, later);
                let formed = me.optimistic_assemble::<_, H::Digest, _, _>(
                    &mut rng,
                    subject,
                    votes,
                    &checked,
                    &Sequential,
                );
                assert!(formed.is_ok());
                (formed, checked)
            })
        };
        let form = [false, true].map(|later| line(form(1, later), form(more, later)));
        let decoded = |_| {
            let votes = votes(&fresh());
            assert!(votes.iter().all(|vote| vote.signature.get().is_some()));
            votes
        };
        let assemble = time(decoded, |votes| {
            me.assemble(non_empty![@votes.into_iter()], &Sequential).expect("a quorum")
        });
        let certificate = [false, true].map(|later| {
            let formed = |_| {
                let proposal = fresh();
                if later {
                    first(&proposal);
                }
                let votes = non_empty![@cast(&proposal, later).into_iter()];
                (schemes[0].assemble(votes, &Sequential).expect("a quorum").encode(), proposal)
            };
            time(formed, |(bytes, proposal)| {
                let found = S::Certificate::decode_cfg(bytes, &me.certificate_codec_config()).expect("bytes");
                assert!(me.verify_certificate::<_, H::Digest>(
                    &mut rng,
                    about(&proposal, later),
                    &found,
                    &Sequential
                ));
                found
            })
        });
        Self { sign, single, votes: checks, form, assemble, certificate }
    }
}

/// What the validators of a run have signed and formed, by subject. Where work is charged by a table,
/// a vote that its signer is known to have made needs no check, and a unique certificate is formed once.
#[derive(Debug)]
pub struct Shared<S: Scheme> {
    unique: bool,
    votes: HashMap<(String, Participant), (Bytes, Attestation<S>)>,
    certificates: HashMap<String, S::Certificate>,
}

/// A scheme whose calls cost simulated time.
#[derive(Clone, Debug)]
pub struct Charged<S: Scheme> {
    inner: S,
    costs: Arc<Costs>,
    /// The newest views of which the validator holds a certificate.
    certified: Arc<Mutex<BTreeSet<Round>>>,
    shared: Option<Arc<Mutex<Shared<S>>>>,
    /// Time added to each signature in every mode, for the control that a benchmark must notice.
    slow: u64,
}

impl<S: Scheme> Charged<S> {
    /// Wraps the schemes of a committee at no charge.
    pub fn apart(schemes: Vec<S>) -> Vec<Self> {
        let wrap =
            |inner| Self { inner, costs: Arc::default(), certified: Arc::default(), shared: None, slow: 0 };
        schemes.into_iter().map(wrap).collect()
    }

    /// The same, with shared results. Signatures must be unique for a signer and a subject, and so must
    /// certificates if the flag is set.
    pub fn sharing(schemes: Vec<S>, unique: bool) -> Vec<Self> {
        let (votes, certificates) = (HashMap::new(), HashMap::new());
        let shared = Some(Arc::new(Mutex::new(Shared { unique, votes, certificates })));
        Self::apart(schemes).into_iter().map(|one| Self { shared: shared.clone(), ..one }).collect()
    }

    /// Sets the costs, and the nanoseconds added to each signature.
    pub fn at(self, costs: Arc<Costs>, slow: u64) -> Self {
        Self { costs, slow, ..self }
    }

    /// The shared record and the name of the subject in it, if results may be shared.
    fn shared(&self, subject: &impl Debug) -> Option<(MutexGuard<'_, Shared<S>>, String)> {
        cpu::table()?;
        Some((self.shared.as_ref()?.lock(), format!("{subject:?}")))
    }

    /// The votes as their signers made them, if all are known.
    fn known(shared: &Shared<S>, about: &str, votes: &[Attestation<S>]) -> Option<Vec<Attestation<S>>> {
        let find = |vote: &Attestation<S>| {
            let (bytes, known) = shared.votes.get(&(about.to_string(), vote.signer))?;
            (*bytes == vote.encode()).then(|| known.clone())
        };
        votes.iter().map(find).collect()
    }

    /// Notes that the view of this message of Simplex has a certificate, and tells whether it had one before.
    fn later(&self, mut message: Bytes) -> usize {
        let Ok(round) = Round::read(&mut message) else { return 0 };
        let mut certified = self.certified.lock();
        if certified.len() == 64 {
            certified.pop_first();
        }
        usize::from(!certified.insert(round))
    }
}

fn cast<A: Scheme, B: Scheme<Signature = A::Signature>>(vote: Attestation<A>) -> Attestation<B> {
    Attestation { signer: vote.signer, signature: vote.signature }
}

fn cast_all<A: Scheme, B: Scheme<Signature = A::Signature>>(result: Verification<A>) -> Verification<B> {
    Verification::new(result.verified.into_iter().map(cast).collect(), result.invalid)
}

impl<S: Scheme> Verifier for Charged<S> {
    type Subject<'a, D: Digest> = S::Subject<'a, D>;
    type Faults = S::Faults;
    type PublicKey = S::PublicKey;
    type Certificate = S::Certificate;

    fn verify_certificate<R: CryptoRng, D: Digest>(
        &self,
        rng: &mut R,
        subject: Self::Subject<'_, D>,
        certificate: &Self::Certificate,
        strategy: &impl Strategy,
    ) -> bool {
        cpu::charge_time(self.costs.certificate[self.later(subject.message())] as u64);
        let same = |(shared, about): (MutexGuard<Shared<S>>, _)| {
            shared.certificates.get(&about) == Some(certificate)
        };
        let known = self.shared(&subject).is_some_and(same);
        let valid = known || self.inner.verify_certificate(rng, subject, certificate, strategy);
        cpu::fence();
        valid
    }

    fn verify_certificates<'a, R, D, I>(
        &self,
        rng: &mut R,
        all: NonEmpty<I>,
        strategy: &impl Strategy,
    ) -> bool
    where
        R: CryptoRng,
        D: Digest,
        I: Iterator<Item = (Self::Subject<'a, D>, &'a Self::Certificate)>,
    {
        // The table has no line for a batch, so each certificate is charged in full.
        let all = all.into_iter().inspect(|_| cpu::charge_time(self.costs.certificate[0] as u64));
        self.inner.verify_certificates(rng, non_empty![@all], strategy)
    }

    fn is_batchable() -> bool {
        S::is_batchable()
    }

    fn max_certificate_size(participants: u32) -> usize {
        S::max_certificate_size(participants)
    }

    fn certificate_codec_config(&self) -> <Self::Certificate as Read>::Cfg {
        self.inner.certificate_codec_config()
    }

    fn certificate_codec_config_unbounded() -> <Self::Certificate as Read>::Cfg {
        S::certificate_codec_config_unbounded()
    }
}

impl<S: Scheme> Scheme for Charged<S> {
    type Signature = S::Signature;

    fn me(&self) -> Option<Membership> {
        self.inner.me()
    }

    fn participants(&self) -> &Set<Self::PublicKey> {
        self.inner.participants()
    }

    fn sign<D: Digest>(&self, subject: Self::Subject<'_, D>) -> Option<Attestation<Self>> {
        cpu::charge_time(self.costs.sign as u64);
        cpu::burn(self.slow);
        let vote = self.inner.sign(subject.clone())?;
        if let Some((mut shared, about)) = self.shared(&subject) {
            if shared.votes.len() == 20_000 {
                shared.votes.clear();
                shared.certificates.clear();
            }
            shared.votes.insert((about, vote.signer), (vote.encode(), vote.clone()));
        }
        Some(cast(vote))
    }

    fn verify_attestation<R: CryptoRng, D: Digest>(
        &self,
        rng: &mut R,
        subject: Self::Subject<'_, D>,
        vote: &Attestation<Self>,
        strategy: &impl Strategy,
    ) -> bool {
        cpu::charge_time(self.costs.single as u64);
        // The engine keeps the vote, and a copy of one that is not yet decoded would decode apart.
        if cpu::table().is_none() {
            vote.signature.get();
        }
        let vote = [cast(vote.clone())];
        let known = self.shared(&subject).and_then(|(shared, about)| Self::known(&shared, &about, &vote));
        known.is_some() || self.inner.verify_attestation(rng, subject, &vote[0], strategy)
    }

    fn verify_attestations<R, D, I>(
        &self,
        rng: &mut R,
        subject: Self::Subject<'_, D>,
        votes: I,
        strategy: &impl Strategy,
    ) -> Verification<Self>
    where
        R: CryptoRng,
        D: Digest,
        I: IntoIterator<Item = Attestation<Self>>,
        I::IntoIter: Send,
    {
        let votes: Vec<Attestation<S>> = votes.into_iter().map(cast).collect();
        cpu::charge_time((self.costs.votes[0] + self.costs.votes[1] * votes.len() as f64) as u64);
        cast_all(self.inner.verify_attestations(rng, subject, votes, strategy))
    }

    fn optimistic_assemble<'a, R, D, I, J>(
        &self,
        rng: &mut R,
        subject: Self::Subject<'_, D>,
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
        let pending: Vec<Attestation<S>> = pending.into_iter().map(cast).collect();
        let verified: Vec<Attestation<S>> = verified.into_iter().cloned().map(cast).collect();
        let (count, [fixed, each]) = (pending.len() as f64, self.costs.form[self.later(subject.message())]);
        cpu::charge_time((fixed + each * count) as u64);
        if let Some((mut shared, about)) = self.shared(&subject)
            && let Some(known) = Self::known(&shared, &about, &pending)
        {
            if let Some(found) = shared.certificates.get(&about).filter(|_| shared.unique) {
                return Ok(found.clone());
            }
            if let Some(votes) = NonEmpty::try_new(known.into_iter().chain(verified.iter().cloned()))
                && let Ok(formed) = self.inner.assemble(votes, strategy)
            {
                shared.certificates.insert(about, formed.clone());
                return Ok(formed);
            }
        }
        let result = self.inner.optimistic_assemble(rng, subject, pending, &verified, strategy);
        if result.is_err() {
            // A failed attempt falls back to checks of the votes, here charged one at a time.
            cpu::charge_time(((self.costs.votes[0] + self.costs.votes[1]) * count) as u64);
        }
        result.map_err(cast_all)
    }

    fn assemble<I>(
        &self,
        votes: NonEmpty<I>,
        strategy: &impl Strategy,
    ) -> Result<Self::Certificate, AssemblyError>
    where
        I: Iterator<Item = Attestation<Self>> + Send,
    {
        cpu::charge_time(self.costs.assemble as u64);
        self.inner.assemble(non_empty![@votes.into_iter().map(cast)], strategy)
    }

    fn is_attributable() -> bool {
        S::is_attributable()
    }
}

/// The elector of the scheme inside.
#[derive(Clone)]
pub struct Elect<L, S>(pub L, pub PhantomData<fn() -> S>);

impl<S: Scheme, L: elector::Config<S>> elector::Config<Charged<S>> for Elect<L, S> {
    type Elector = Elect<L::Elector, S>;

    fn build(self, participants: &Set<S::PublicKey>) -> Self::Elector {
        Elect(self.0.build(participants), PhantomData)
    }
}

impl<S: Scheme, E: elector::Elector<S>> elector::Elector<Charged<S>> for Elect<E, S> {
    type Mode = E::Mode;

    fn terms(&self) -> Terms {
        self.0.terms()
    }

    fn elect(&self, round: Round, input: Input<'_, Charged<S>, Self>) -> Participant {
        self.0.elect(round, input)
    }
}

/// A hash function that charges its bytes as work of the given kind.
#[derive(Default)]
pub struct Metered<H, const KIND: usize>(H);

impl<H: Hasher, const KIND: usize> Hasher for Metered<H, KIND> {
    type Digest = H::Digest;

    fn hash(parts: &[&[u8]]) -> H::Digest {
        cpu::charge(KIND, parts.iter().map(|part| part.len()).sum());
        H::hash(parts)
    }

    fn hash_pair(left: &[&[u8]], right: &[&[u8]], _: &impl Strategy) -> (H::Digest, H::Digest) {
        (Self::hash(left), Self::hash(right))
    }

    fn update(&mut self, bytes: &[u8]) -> &mut Self {
        cpu::charge(KIND, bytes.len());
        self.0.update(bytes);
        self
    }

    fn finalize(self) -> (Self, H::Digest) {
        let (inner, digest) = self.0.finalize();
        (Self(inner), digest)
    }
}

/// The cipher of Commonware's links. Where work is charged by a table, it leaves the bytes as they are.
pub struct Sealed(ChaCha20Poly1305);

impl Random for Sealed {
    fn random(rng: impl CryptoRng) -> Self {
        Self(ChaCha20Poly1305::random(rng))
    }
}

impl Cipher for Sealed {
    type Tag = <ChaCha20Poly1305 as Cipher>::Tag;

    fn seal(self, aad: &[u8], data: &mut [u8]) -> Option<(Self, Self::Tag)> {
        match cpu::table() {
            Some(_) => Some((self, Self::Tag::decode(Bytes::from_static(&[0; 16])).ok()?)),
            None => self.0.seal(aad, data).map(|(cipher, tag)| (Self(cipher), tag)),
        }
    }

    fn open(self, aad: &[u8], data: &mut [u8], tag: &Self::Tag) -> Option<Self> {
        if cpu::table().is_some() { Some(self) } else { self.0.open(aad, data, tag).map(Self) }
    }
}

/// Runs each job on the calling thread, and gives its result after the job's time has passed.
#[derive(Clone, Debug)]
pub struct Inline;

impl Strategy for Inline {
    fn spawn<F, T>(&self, len: usize, f: F) -> impl Future<Output = T> + Send + 'static
    where
        F: FnOnce(Self) -> T + Send + 'static,
        T: Send + 'static,
    {
        let job = Sequential.spawn(len, move |_| f(Inline));
        async move {
            cpu::pay().await;
            job.await
        }
    }

    fn run<R, SEQ, PAR>(&self, len: usize, serial: SEQ, parallel: PAR) -> R
    where
        R: Send,
        SEQ: FnOnce() -> R + Send,
        PAR: FnOnce() -> R + Send,
    {
        Sequential.run(len, serial, parallel)
    }

    fn try_run<R, E, SEQ, PAR>(&self, len: usize, serial: SEQ, parallel: PAR) -> Result<R, E>
    where
        R: Send,
        E: Send,
        SEQ: FnOnce() -> Result<R, E> + Send,
        PAR: FnOnce() -> Result<R, E> + Send,
    {
        Sequential.try_run(len, serial, parallel)
    }

    fn fold_init<I, INIT, T, R, ID, F, RD>(&self, iter: I, init: INIT, identity: ID, fold: F, reduce: RD) -> R
    where
        I: IntoIterator<IntoIter: Send, Item: Send> + Send,
        INIT: Fn() -> T + Send + Sync,
        T: Send,
        R: Send,
        ID: Fn() -> R + Send + Sync,
        F: Fn(R, &mut T, I::Item) -> R + Send + Sync,
        RD: Fn(R, R) -> R + Send + Sync,
    {
        Sequential.fold_init(iter, init, identity, fold, reduce)
    }

    fn try_fold<I, R, E, ID, F, RD>(&self, iter: I, identity: ID, fold: F, reduce: RD) -> Result<R, E>
    where
        I: IntoIterator<IntoIter: Send, Item: Send> + Send,
        R: Send,
        E: Send,
        ID: Fn() -> R + Send + Sync,
        F: Fn(R, I::Item) -> Result<R, E> + Send + Sync,
        RD: Fn(R, R) -> R + Send + Sync,
    {
        Sequential.try_fold(iter, identity, fold, reduce)
    }

    fn join<A, B, RA, RB>(&self, a: A, b: B) -> (RA, RB)
    where
        A: FnOnce() -> RA + Send,
        B: FnOnce() -> RB + Send,
        RA: Send,
        RB: Send,
    {
        Sequential.join(a, b)
    }

    fn sort_by<T, C>(&self, items: &mut [T], compare: C)
    where
        T: Send,
        C: Fn(&T, &T) -> Ordering + Send + Sync,
    {
        Sequential.sort_by(items, compare);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::forms::{Form, MlDsaLists};
    use chain_scheme::Digest48;
    use commonware_codec::EncodeSize;

    /// A value whose drop takes 2 ms.
    struct Slow;

    impl Drop for Slow {
        fn drop(&mut self) {
            let start = cpu::thread_time();
            while cpu::thread_time() - start < 2_000_000 {}
        }
    }

    #[test]
    fn what_a_call_gives_back_is_not_timed() {
        assert!(time(|_| Slow, |kept| kept) < 1e6);
        assert!(time(|_| Slow, drop) > 2e6);
    }

    #[test]
    fn a_validator_holds_its_own_vote_as_a_value() {
        for (n, quorum) in [(4, 3), (10, 7), (50, 34)] {
            let schemes: Vec<_> =
                MlDsaLists::committee(n, 0).into_iter().map(|member| member.scheme).collect();
            let proposal = Proposal::new(Round::zero(), View::zero(), Digest48::EMPTY);
            let votes = held(&schemes, Subject::Notarize { proposal: &proposal }, 1);
            // A signature that is still bytes has no inline size.
            let values = votes.iter().filter(|vote| vote.signature.encode_inline_size() > 0);
            let signers: BTreeSet<_> = votes.iter().map(|vote| vote.signer.get()).collect();
            assert_eq!(values.map(|vote| vote.signer.get()).collect::<Vec<_>>(), [n - 1]);
            assert_eq!((signers.len(), votes[quorum - 1].signer.get()), (quorum, n - 1));
        }
    }
}
