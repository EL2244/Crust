//! The pair as a certificate scheme: sizes, verdicts and evidence.

use crate::common::{toy::Toy, *};
use chain_seeded::{
    Half, Pair,
    evidence::{Accountable, evidence},
    pair,
};
use commonware_codec::{Decode, DecodeExt, Encode, EncodeSize, FixedSize};
use commonware_consensus::{
    Viewable,
    simplex::{
        mocks::conflicter,
        types::{
            Activity, ConflictingFinalize, ConflictingNotarize, Finalization, Finalize, Notarize, Nullify,
            NullifyFinalize, Proposal, Subject, Vote as SimplexVote,
        },
    },
    types::View,
};
use commonware_cryptography::{
    Digest as DigestTrait, Hasher, Sha256,
    certificate::{AssemblyError, Attestation, Membership, Scheme, Verification, Verifier},
};
use commonware_p2p::{Receiver as _, Recipients, Sender as _};
use commonware_parallel::{Sequential, Strategy};
use commonware_runtime::{Runner, Spawner, Supervisor as _, deterministic};
use commonware_utils::{N3f1, Participant, iter::NonEmpty, non_empty, ordered::Set, test_rng};

pub fn proposal(view: u64, tag: u8) -> Proposal<Digest> {
    Proposal::new(round(view), View::new(view - 1), Sha256::hash(&[&[tag]]))
}

pub fn finalization<S>(signers: &[S], proposal: &Proposal<Digest>) -> Finalization<S, Digest>
where
    S: commonware_consensus::simplex::scheme::Scheme<Digest>,
{
    let votes: Vec<_> = signers.iter().map(|s| Finalize::sign(s, proposal.clone()).unwrap()).collect();
    Finalization::from_finalizes(&signers[0], non_empty![@votes.iter()], &Sequential).unwrap()
}

#[test]
fn sizes_are_the_sums_of_the_halves() {
    assert_eq!(<Marked as Scheme>::Signature::SIZE, 3309 + 32);
    assert_eq!(<Doubled as Scheme>::Signature::SIZE, 2 * 3309);
    let keys = Keys::new(&mut test_rng(), 25);
    let about = proposal(3, 0);
    let list = finalization(&(0..17).map(|i| keys.lists(i)).collect::<Vec<_>>(), &about);
    let marked = finalization(&(0..17).map(|i| keys.marked(i)).collect::<Vec<_>>(), &about);
    let doubled = finalization(&(0..17).map(|i| keys.doubled(i)).collect::<Vec<_>>(), &about);
    let size = list.certificate.encode().len();
    assert_eq!(marked.certificate.encode().len(), size + 32);
    assert_eq!(marked.certificate.encode_size(), size + 32);
    assert_eq!(doubled.certificate.encode().len(), 2 * size);
    assert_eq!(Marked::max_certificate_size(25), Lists::max_certificate_size(25) + 32);
    // The list inside is the list that the votes form alone.
    assert_eq!(marked.certificate.main, list.certificate);
    let config = keys.marked_observer().certificate_codec_config();
    let again = pair::Certificate::decode_cfg(marked.certificate.encode(), &config).unwrap();
    assert_eq!(again, marked.certificate);
}

#[test]
fn halves_must_agree_on_the_committee_and_the_place() {
    let mut rng = test_rng();
    let (keys, other) = (Keys::new(&mut rng, 4), Keys::new(&mut rng, 4));
    assert!(Pair::new(keys.lists(0), keys.toy(0)).is_some());
    assert!(Pair::new(keys.lists(0), keys.toy(1)).is_none());
    assert!(Pair::new(keys.lists(0), other.toy(0)).is_none());
    let member = Pair::new(keys.lists(2), keys.toy_member(2)).unwrap();
    assert_eq!(member.me(), Some(Membership::Member(Participant::new(2))));
    assert_eq!(keys.doubled(2).me(), Some(Membership::Signer(Participant::new(2))));
}

type Vote = Attestation<Marked>;

fn votes(keys: &Keys, about: &Proposal<Digest>) -> Vec<Vote> {
    let subject = Subject::Notarize { proposal: about };
    (0..keys.ids.len()).map(|i| keys.marked(i).sign(subject).unwrap()).collect()
}

/// The vote with one half taken from another vote.
fn with_half_of(vote: &Vote, other: &Vote, side: bool) -> Vote {
    let (mut signature, other) = (vote.signature.get().unwrap().clone(), other.signature.get().unwrap());
    if side {
        signature.side = other.side.clone();
    } else {
        signature.main = other.main.clone();
    }
    Attestation { signer: vote.signer, signature: signature.into() }
}

#[test]
fn a_false_half_names_its_signer_and_the_rest_assemble() {
    let mut rng = test_rng();
    let keys = Keys::new(&mut rng, 4);
    let about = proposal(5, 0);
    let subject = Subject::Notarize { proposal: &about };
    let good = votes(&keys, &about);
    let elsewhere = votes(&keys, &proposal(6, 0));
    for side in [true, false] {
        let mut mixed = good.clone();
        mixed[1] = with_half_of(&good[1], &elsewhere[1], side);
        let observer = keys.marked_observer();
        assert!(!observer.verify_attestation(&mut rng, subject, &mixed[1], &Sequential));
        assert!(observer.verify_attestation(&mut rng, subject, &good[1], &Sequential));

        let batch = observer.verify_attestations(&mut rng, subject, mixed.clone(), &Sequential);
        assert_eq!(batch.invalid, vec![Participant::new(1)]);
        assert_eq!(batch.verified.len(), 3);

        let observer = keys.marked_observer();
        let Err(verdicts) = observer.optimistic_assemble(&mut rng, subject, mixed, [], &Sequential) else {
            panic!("a false half among the lowest signers stops the first attempt");
        };
        assert_eq!(verdicts.invalid, vec![Participant::new(1)]);
        let certificate = observer.assemble(non_empty![@verdicts.verified], &Sequential).unwrap();
        assert!(keys.marked_observer().verify_certificate(&mut rng, subject, &certificate, &Sequential));
    }
    let observer = keys.marked_observer();
    assert!(observer.optimistic_assemble(&mut rng, subject, good, [], &Sequential).is_ok());
}

/// A half that does not decode hides no false half beside it, whichever half is the main one.
#[test]
fn a_half_that_does_not_decode_names_its_signer() {
    fn check<M: Half<PublicKey = Id>, S: Half<PublicKey = Id>>(
        scheme: impl Fn(usize) -> Pair<M, S>,
        half: std::ops::Range<usize>,
    ) {
        let (about, elsewhere) = (proposal(5, 0), proposal(6, 0));
        let subject = Subject::Notarize { proposal: &about };
        let vote =
            |i: usize, on| scheme(i).sign(Subject::Notarize { proposal: on }).unwrap().encode().to_vec();
        let mut votes: Vec<_> = (0..4).map(|i| vote(i, &about)).collect();
        votes[0][half.clone()].fill(0xff);
        votes[1][half.clone()].copy_from_slice(&vote(1, &elsewhere)[half]);
        let votes: Vec<_> =
            votes.into_iter().map(|v| Attestation::decode(bytes::Bytes::from(v)).unwrap()).collect();
        let refused = scheme(3).optimistic_assemble(&mut test_rng(), subject, votes, [], &Sequential);
        let verdicts = refused.err().unwrap();
        assert!(verdicts.invalid.contains(&Participant::new(0)));
        assert!(verdicts.verified.iter().all(|vote| vote.signer.get() > 1));
    }
    let keys = Keys::new(&mut test_rng(), 4);
    check(|i| keys.marked(i), 1..33);
    check(|i| Pair::new(keys.toy(i), keys.lists(i)).unwrap(), 3310..3342);
}

#[test]
fn a_remembered_side_half_makes_no_certificate_without_a_quorum_of_votes() {
    let mut rng = test_rng();
    let keys = Keys::new(&mut rng, 4);
    let (first, second) = (proposal(5, 0), proposal(5, 1));
    let observer = keys.marked_observer();
    let subject = Subject::Notarize { proposal: &first };
    let formed = observer.optimistic_assemble(&mut rng, subject, votes(&keys, &first), [], &Sequential);
    let formed = formed.ok().unwrap();

    let subject = Subject::Notarize { proposal: &second };
    let mut few = votes(&keys, &second);
    let all = few.clone();
    few.truncate(2);
    assert!(observer.optimistic_assemble(&mut rng, subject, few, [], &Sequential).is_err());
    let again = observer.optimistic_assemble(&mut rng, subject, all, [], &Sequential).ok().unwrap();
    assert_eq!(again.side, formed.side);

    // A false side half fails whether the true one is remembered or not.
    let elsewhere = proposal(6, 0);
    let mut false_side = again.clone();
    false_side.side =
        finalization(&(0..3).map(|i| keys.marked(i)).collect::<Vec<_>>(), &elsewhere).certificate.side;
    for checker in [observer, keys.marked_observer()] {
        assert!(!checker.verify_certificate(&mut rng, subject, &false_side, &Sequential));
        assert!(checker.verify_certificate(&mut rng, subject, &again, &Sequential));
    }
}

#[test]
fn batches_of_certificates_fail_on_either_half() {
    let mut rng = test_rng();
    let keys = Keys::new(&mut rng, 4);
    let signers: Vec<_> = (0..3).map(|i| keys.marked(i)).collect();
    let (a, b) = (proposal(5, 0), proposal(6, 0));
    let (first, second) = (finalization(&signers, &a).certificate, finalization(&signers, &b).certificate);
    let (about_a, about_b) = (Subject::Finalize { proposal: &a }, Subject::Finalize { proposal: &b });
    let wrong_side = pair::Certificate { side: first.side, main: second.main.clone() };
    let wrong_main = pair::Certificate { side: second.side, main: first.main.clone() };
    let observer = keys.marked_observer();
    for (candidate, passes) in [(&second, true), (&wrong_side, false), (&wrong_main, false)] {
        let batch = non_empty![(about_a, &first), (about_b, candidate)];
        assert_eq!(observer.verify_certificates(&mut rng, batch, &Sequential), passes);
    }
}

fn altered_bytes_fail<S>(keys: &Keys, scheme: fn(&Keys, usize) -> S)
where
    S: commonware_consensus::simplex::scheme::Scheme<Digest>,
{
    let mut rng = test_rng();
    let signers: Vec<_> = (0..3).map(|i| scheme(keys, i)).collect();
    let about = proposal(5, 0);
    let subject = Subject::Finalize { proposal: &about };
    let (checker, config) = (scheme(keys, 3), signers[0].certificate_codec_config());
    let vote = signers[1].sign::<Digest>(subject).unwrap().encode().to_vec();
    let certificate = finalization(&signers, &about).certificate.encode().to_vec();
    let mut vote_passes = |bytes: Vec<u8>| {
        Attestation::<S>::decode(bytes::Bytes::from(bytes))
            .is_ok_and(|v| checker.verify_attestation::<_, Digest>(&mut rng, subject, &v, &Sequential))
    };
    let mut rng = test_rng();
    let mut certificate_passes = |bytes: Vec<u8>| {
        S::Certificate::decode_cfg(bytes::Bytes::from(bytes), &config)
            .is_ok_and(|c| checker.verify_certificate::<_, Digest>(&mut rng, subject, &c, &Sequential))
    };
    let places = |len: usize| (0..120.min(len)).chain((120..len).step_by(97)).chain([len - 1]);
    let flipped = |bytes: &[u8], at: usize, bit: u8| {
        let mut bytes = bytes.to_vec();
        bytes[at] ^= bit;
        bytes
    };
    for bit in [0x01, 0x20, 0x80] {
        assert!(places(vote.len()).all(|at| !vote_passes(flipped(&vote, at, bit))));
        assert!(places(certificate.len()).all(|at| !certificate_passes(flipped(&certificate, at, bit))));
    }
    assert!(places(vote.len()).all(|at| !vote_passes(vote[..at].to_vec())));
    assert!(places(certificate.len()).all(|at| !certificate_passes(certificate[..at].to_vec())));
    assert!(vote_passes(vote) && certificate_passes(certificate));
}

#[test]
fn altered_and_cut_messages_fail() {
    let keys = Keys::new(&mut test_rng(), 4);
    altered_bytes_fail(&keys, Keys::marked);
    altered_bytes_fail(&keys, Keys::doubled);
}

/// Validator 0 runs no engine. It sends one nullify vote in each view that it sees, with the side half of
/// another key or with its own. Returns whether it is blocked.
fn blocked_for_its_side_half(stray: bool) -> bool {
    deterministic::Runner::timed(LIMIT).start(|mut context| async move {
        let keys = Keys::new(&mut context, 4);
        let side = if stray { Toy::new(keys.set(), [0; 32], keys.toy(0).me()) } else { keys.toy(0) };
        let scheme = Pair::new(keys.lists(0), side).unwrap();
        let oracle = network_for::<Marked>(&context, &keys.ids).await;
        let (mut sender, mut receiver) = channel(&oracle, &keys.ids[0], 0).await;
        context.child("voter").spawn(move |_| async move {
            let mut last = View::zero();
            while let Ok((_, bytes)) = receiver.recv().await {
                let view = SimplexVote::<Marked, Digest>::decode(bytes).unwrap().view().next();
                if view > last {
                    last = view;
                    let vote = Nullify::sign::<Digest>(&scheme, round(view.get())).unwrap();
                    sender.send(Recipients::All, SimplexVote::<_, Digest>::Nullify(vote).encode(), true);
                }
            }
        });
        let relay = relay();
        let mut reporters = Vec::new();
        for i in 1..4 {
            reporters.push(
                validator(&context, &oracle, &relay, &keys.ids[i], keys.marked(i), InTurn::default()).await,
            );
        }
        assert!(reaches(&context, &reporters[0], 30, 200).await);
        let blocked = oracle.blocked().await.unwrap();
        assert!(blocked.iter().all(|(_, peer)| *peer == keys.ids[0]));
        !blocked.is_empty()
    })
}

#[test]
fn a_validator_with_the_side_half_of_another_key_is_blocked_and_the_chain_goes_on() {
    assert!(blocked_for_its_side_half(true));
    assert!(!blocked_for_its_side_half(false));
}

#[test]
fn two_votes_of_one_signer_do_not_lend_each_other_a_half() {
    let keys = Keys::new(&mut test_rng(), 4);
    let scheme = Pair::new(keys.lists(1), keys.lists(1)).unwrap();
    let half =
        |view| keys.lists(1).sign(Subject::Nullify::<Digest> { round: round(view) }).unwrap().signature;
    let vote = |side, main| {
        let signature = pair::Signature { side: half(side), main: half(main) }.into();
        Attestation { signer: Participant::new(1), signature }
    };
    let subject = Subject::Nullify::<Digest> { round: round(5) };
    let accepted =
        |votes| scheme.verify_attestations(&mut test_rng(), subject, votes, &Sequential).verified.len();
    assert_eq!(accepted(vec![vote(5, 5)]), 1);
    assert_eq!(accepted(vec![vote(5, 6), vote(6, 5)]), 0);
}

/// A half that signs and gives no verdict on any vote.
#[derive(Clone, Debug)]
struct Undecided(Lists);

impl Half for Undecided {
    fn subject<D: DigestTrait>(subject: Subject<'_, D>) -> Subject<'_, D> {
        subject
    }
}

impl Verifier for Undecided {
    type Subject<'a, D: DigestTrait> = Subject<'a, D>;
    type Faults = N3f1;
    type PublicKey = Id;
    type Certificate = u8;

    fn verify_certificate<R, D: DigestTrait>(
        &self,
        _: &mut R,
        _: Subject<D>,
        _: &u8,
        _: &impl Strategy,
    ) -> bool {
        false
    }

    fn is_batchable() -> bool {
        false
    }

    fn max_certificate_size(_: u32) -> usize {
        1
    }

    fn certificate_codec_config(&self) {}

    fn certificate_codec_config_unbounded() {}
}

impl Scheme for Undecided {
    type Signature = u8;

    fn me(&self) -> Option<Membership> {
        self.0.me()
    }

    fn participants(&self) -> &Set<Id> {
        self.0.participants()
    }

    fn sign<D: DigestTrait>(&self, _: Subject<D>) -> Option<Attestation<Self>> {
        Some(Attestation { signer: self.me()?.index(), signature: 0.into() })
    }

    fn verify_attestation<R, D>(
        &self,
        _: &mut R,
        _: Subject<D>,
        _: &Attestation<Self>,
        _: &impl Strategy,
    ) -> bool
    where
        D: DigestTrait,
    {
        false
    }

    fn verify_attestations<R, D, I>(
        &self,
        _: &mut R,
        _: Subject<D>,
        _: I,
        _: &impl Strategy,
    ) -> Verification<Self>
    where
        D: DigestTrait,
    {
        Verification::new(vec![], vec![])
    }

    fn optimistic_assemble<'a, R, D: DigestTrait, I, J>(
        &self,
        _: &mut R,
        _: Subject<D>,
        _: I,
        _: J,
        _: &impl Strategy,
    ) -> Result<u8, Verification<Self>>
    where
        J: IntoIterator<Item = &'a Attestation<Self>>,
    {
        Err(Verification::new(vec![], vec![]))
    }

    fn assemble<I: Iterator>(&self, _: NonEmpty<I>, _: &impl Strategy) -> Result<u8, AssemblyError> {
        Err(AssemblyError::RecoveryFailed)
    }

    fn is_attributable() -> bool {
        false
    }
}

#[test]
fn a_vote_needs_a_verdict_on_both_halves() {
    fn accepted<M: Half<PublicKey = Id>, S: Half<PublicKey = Id>>(main: M, side: S) -> usize {
        let (scheme, subject) =
            (Pair::new(main, side).unwrap(), Subject::Nullify::<Digest> { round: round(5) });
        let vote = scheme.sign(subject).unwrap();
        scheme.verify_attestations(&mut test_rng(), subject, [vote], &Sequential).verified.len()
    }
    let keys = Keys::new(&mut test_rng(), 4);
    assert_eq!(accepted(keys.lists(1), keys.toy(1)), 1);
    assert_eq!(accepted(keys.lists(1), Undecided(keys.lists(1))), 0);
    assert_eq!(accepted(Undecided(keys.lists(1)), keys.lists(1)), 0);
}

#[test]
fn a_half_that_assembled_still_gives_its_verdicts() {
    let keys = Keys::new(&mut test_rng(), 4);
    let about = proposal(5, 0);
    let (good, elsewhere) = (votes(&keys, &about), votes(&keys, &proposal(6, 0)));
    let subject = Subject::Notarize { proposal: &about };
    for side in [false, true] {
        let mut mixed = good.clone();
        mixed[0] = with_half_of(&good[0], &elsewhere[0], side);
        mixed[3] = with_half_of(&good[3], &elsewhere[3], !side);
        let refused =
            keys.marked_observer().optimistic_assemble(&mut test_rng(), subject, mixed, [], &Sequential);
        assert_eq!(refused.err().unwrap().invalid, vec![Participant::new(0), Participant::new(3)]);
    }
}

fn double_votes<S>(keys: &Keys, scheme: fn(&Keys, usize) -> S, side: usize)
where
    S: Accountable<Core = Lists> + commonware_consensus::simplex::scheme::Scheme<Digest>,
{
    let (signer, checker) = (scheme(keys, 1), scheme(keys, 2));
    let spoiled = |vote: Attestation<S>, from: usize, to: usize| {
        let mut bytes = vote.encode().to_vec();
        bytes[from..to].fill(0);
        Attestation::<S>::decode(bytes::Bytes::from(bytes)).unwrap()
    };
    for (from, to, passes) in [(0, 0, true), (1, 1 + side, true), (1 + side, 9 + side, false)] {
        let (a, mut b) = [0, 1].map(|tag| Notarize::sign(&signer, proposal(5, tag)).unwrap()).into();
        let (c, mut d) = [0, 1].map(|tag| Finalize::sign(&signer, proposal(5, tag)).unwrap()).into();
        let mut skip = Nullify::sign::<Digest>(&signer, round(5)).unwrap();
        b.attestation = spoiled(b.attestation, from, to);
        d.attestation = spoiled(d.attestation, from, to);
        skip.attestation = spoiled(skip.attestation, from, to);
        let faults = [
            Activity::ConflictingNotarize(ConflictingNotarize::new(a.clone(), b)),
            Activity::ConflictingFinalize(ConflictingFinalize::new(c.clone(), d)),
            Activity::NullifyFinalize(NullifyFinalize::new(skip, c)),
        ];
        for fault in faults {
            let shown = evidence(&mut test_rng(), &checker, &fault);
            assert_eq!(shown.is_some(), passes);
            assert!(shown.is_none_or(|e| e.verify(&mut test_rng(), &keys.lists_observer(), &Sequential)));
        }
        assert!(evidence(&mut test_rng(), &checker, &Activity::Notarize(a)).is_none());
    }
}

#[test]
fn a_spoiled_side_half_does_not_spoil_evidence() {
    let keys = Keys::new(&mut test_rng(), 4);
    double_votes(&keys, Keys::marked, 32);
    double_votes(&keys, Keys::doubled, 3309);
    assert!(Marked::is_attributable() && Pair::<Toy, Lists>::is_attributable());
}

#[test]
fn a_live_engine_reports_evidence_against_the_double_voter() {
    deterministic::Runner::timed(LIMIT).start(|mut context| async move {
        let keys = Keys::new(&mut context, 4);
        let oracle = network_for::<Marked>(&context, &keys.ids).await;
        let relay = relay();
        let config = conflicter::Config { scheme: keys.marked(0) };
        conflicter::Conflicter::<_, _, Sha256>::new(context.child("conflicter"), config)
            .start(channel(&oracle, &keys.ids[0], 0).await);
        let mut reporters = Vec::new();
        for i in 1..4 {
            reporters.push(
                validator(&context, &oracle, &relay, &keys.ids[i], keys.marked(i), InTurn::default()).await,
            );
        }
        assert!(reaches(&context, &reporters[0], 20, 120).await);
        let mut seen = 0;
        for reporter in &reporters {
            let faults = reporter.faults.lock().clone();
            assert!(faults.keys().all(|id| *id == keys.ids[0]));
            for fault in faults.values().flat_map(|views| views.values().flatten()) {
                assert!(evidence(&mut context, &keys.marked_observer(), fault).is_some());
                seen += 1;
            }
        }
        assert!(seen > 0);
    });
}

/// Validator 0 is silent, and validator 1 may have lost the key of its side half.
fn finalizes(lost: bool) -> bool {
    deterministic::Runner::timed(LIMIT).start(|mut context| async move {
        let keys = Keys::new(&mut context, 4);
        let oracle = network_for::<Marked>(&context, &keys.ids).await;
        let relay = relay();
        let mut reporters = Vec::new();
        for i in 1..4 {
            let side = if lost && i == 1 { keys.toy_member(i) } else { keys.toy(i) };
            let scheme = Pair::new(keys.lists(i), side).unwrap();
            reporters
                .push(validator(&context, &oracle, &relay, &keys.ids[i], scheme, InTurn::default()).await);
        }
        reaches(&context, &reporters[2], 5, 60).await
    })
}

#[test]
fn a_lost_side_key_is_a_lost_vote() {
    assert!(finalizes(false));
    assert!(!finalizes(true));
}
