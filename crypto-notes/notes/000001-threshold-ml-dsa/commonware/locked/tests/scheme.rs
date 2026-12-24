//! The scheme alone: each refusal beside a twin that passes.

use bytes::Bytes;
use chain_core::{KEY, SIGNATURE, header::Header};
use chain_locked::{
    Certificate, Deliver, Locks, Outbox, Rule, Session, Trim, Vote, client::Keys, locks::members,
    mocks::Dealt,
};
use chain_scheme::{Backend, Digest48, List, Party, Plain, VoteSecret, Voters, mocks::parties};
use commonware_codec::{Decode, FixedSize};
use commonware_consensus::{
    simplex::types::{Proposal, Subject},
    types::{Epoch, Round, View},
};
use commonware_cryptography::{
    certificate::{Attestation, Scheme as _, Verifier},
    ed25519::PublicKey,
};
use commonware_p2p::{Message, Receiver};
use commonware_parallel::Sequential;
use commonware_utils::{Participant, test_rng};
use freshet::{Carded, card::statement, table::Entry};
use futures::FutureExt;
use std::{
    num::NonZeroUsize,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicU64, Ordering::SeqCst},
    },
    time::Duration,
};

type Scheme<B> = chain_locked::Scheme<PublicKey, B>;
type Asked<'a> = Subject<'a, Digest48>;

#[derive(Debug)]
struct Never;

impl Receiver for Never {
    type Error = std::io::Error;
    type PublicKey = PublicKey;

    async fn recv(&mut self) -> Result<Message<PublicKey>, Self::Error> {
        std::future::pending().await
    }

    fn capacity(&self) -> NonZeroUsize {
        NonZeroUsize::MIN
    }
}

/// Blocks whose digest begins with zero are not locked. Views have one second to end.
#[derive(Default)]
struct Chain {
    seconds: AtomicU64,
    calls: AtomicU64,
}

impl Rule for Chain {
    fn locked(&self, payload: &[u8]) -> bool {
        payload[0] != 0
    }

    fn stalled(&self, _: u64) {
        self.calls.fetch_add(1, SeqCst);
    }

    fn now(&self) -> Duration {
        Duration::from_secs(self.seconds.load(SeqCst))
    }

    fn patience(&self) -> Duration {
        Duration::from_secs(1)
    }
}

/// Four validators in epoch 7. View 9 has no nonce. Validator 0 gathers.
struct Four<B: Backend> {
    voters: Voters<PublicKey, B>,
    secrets: Vec<VoteSecret<B>>,
    dealt: Dealt,
    chain: Arc<Chain>,
    schemes: Vec<Scheme<B>>,
    formed: Deliver<Never>,
}

impl<B: Backend> Four<B> {
    fn new() -> Self {
        Self::with(16)
    }

    fn with(views: usize) -> Self {
        let (fixture, secrets) = parties::<B, _>(&mut test_rng(), b"chain", 4);
        let voters = fixture.verifier.voters().clone();
        let dealt = Dealt::new(4, voters.domain(), 7, views, &[1; 32], |place, view| {
            if place == 8 {
                view.entry.clear();
                Entry::put_none(&mut view.entry);
            }
        });
        let (chain, (outbox, inbox)) = (Arc::<Chain>::default(), Outbox::new(false));
        let formed = Deliver::new(Never, fixture.participants[0].clone(), inbox);
        let mut four = Self { voters, secrets, dealt, chain, schemes: Vec::new(), formed };
        for (i, party) in fixture.schemes.into_iter().enumerate() {
            let outbox = if i == 0 { outbox.clone() } else { Outbox::new(false).0 };
            four.schemes.push(four.scheme(party, four.dealt.session(Some(i)), Some(outbox)));
        }
        four
    }

    fn scheme(&self, party: Party<PublicKey, B>, session: Session, outbox: Option<Outbox>) -> Scheme<B> {
        let locks = Locks::new(
            Arc::new(session),
            self.voters.domain(),
            7,
            self.chain.clone(),
            outbox,
            [3; 32].into(),
        );
        Scheme::new(party, Some(locks.unwrap()))
    }

    /// Validator 1 with this session.
    fn second(&self, session: Session) -> Scheme<B> {
        let party =
            Party::signer(self.voters.clone(), &self.voters.participants()[1], self.secrets[1].clone());
        self.scheme(party.unwrap(), session, Some(Outbox::new(false).0))
    }

    fn votes(&self, subject: Asked) -> Vec<Attestation<Scheme<B>>> {
        self.schemes.iter().map(|scheme| scheme.sign(subject).unwrap()).collect()
    }

    /// Gives votes to validator 0. It gives the signers that it would block.
    fn give(&self, subject: Asked, votes: &[Attestation<Scheme<B>>]) -> Vec<Participant> {
        let (rng, votes) = (&mut test_rng(), votes.to_vec());
        let verdict = self.schemes[0].verify_attestations::<_, Digest48, _>(rng, subject, votes, &Sequential);
        assert!(verdict.verified.is_empty());
        verdict.invalid
    }

    fn take(&mut self) -> Option<Certificate> {
        let message = self.formed.recv().now_or_never()?.unwrap().1;
        Some(Certificate::decode_cfg(Bytes::copy_from_slice(&message.as_ref()[1 + 3 + 48..]), &4).unwrap())
    }

    /// The verdict of a node that knows the card alone.
    fn passes(&self, subject: Asked, certificate: &Certificate) -> bool {
        let verifier = self.scheme(Party::verifier(self.voters.clone()), self.dealt.session(None), None);
        verifier.verify_certificate(&mut test_rng(), subject, certificate, &Sequential)
    }

    /// Both certificates of a calm view.
    fn view(&mut self, proposal: &Proposal<Digest48>) -> [Certificate; 2] {
        [Subject::Notarize { proposal }, Subject::Finalize { proposal }].map(|subject| {
            assert!(self.give(subject, &self.votes(subject)[1..3]).is_empty());
            let formed = self.take().unwrap();
            // Until the engine shows it, each vote of the node's own hands it over again.
            let skip = || Subject::Nullify::<Digest48> { round: at(7, 20, 0).round };
            assert!(self.schemes[0].sign(skip()).is_some() && self.take().as_ref() == Some(&formed));
            let passes = |s: &Scheme<B>| s.verify_certificate(&mut test_rng(), subject, &formed, &Sequential);
            assert!(self.schemes.iter().all(passes));
            assert!(self.schemes[0].sign(skip()).is_some() && self.take().is_none());
            formed
        })
    }
}

fn at(epoch: u64, view: u64, block: u8) -> Proposal<Digest48> {
    Proposal::new(Round::new(Epoch::new(epoch), View::new(view)), View::new(view - 1), Digest48([block; 48]))
}

fn form<B: Backend>(vote: &Attestation<Scheme<B>>) -> u8 {
    vote.signature.get().unwrap().form()
}

fn changed<B: Backend>(
    vote: &Attestation<Scheme<B>>,
    form: u8,
    len: usize,
    at: usize,
) -> Attestation<Scheme<B>> {
    let mut content = vote.signature.get().unwrap().content(Vote::SIZE - 1).unwrap();
    content[at] ^= 1;
    Attestation { signer: vote.signer, signature: Vote::new(form, &[&content[..len]]).into() }
}

#[test]
fn certificates_count_on_their_own_subject_and_bytes_alone() {
    let mut four = Four::<Plain>::new();
    let (proposal, other) = (&at(7, 3, 5), &at(7, 3, 6));
    let (notarize, finalize) = (Subject::Notarize { proposal }, Subject::Finalize { proposal });
    let [salted, signed] = four.view(proposal);
    assert!(four.passes(notarize, &salted) && four.passes(finalize, &signed));
    assert!(!four.passes(finalize, &salted) && !four.passes(notarize, &signed));
    assert!(!four.passes(Subject::Notarize { proposal: other }, &salted));
    assert!(!four.passes(Subject::Finalize { proposal: other }, &signed));
    assert!(!four.passes(Subject::Nullify { round: proposal.round }, &signed));
    let flip = |bytes: &Bytes, at: usize| {
        let mut bytes = bytes.to_vec();
        bytes[at] ^= 1;
        Bytes::from(bytes)
    };
    let (Certificate::Salted(list, opened), Certificate::Signed(bytes)) = (&salted, &signed) else {
        panic!()
    };
    let false_list = List::new(flip(list.bytes(), 3 + 2 * SIGNATURE)).unwrap();
    for (subject, certificate) in [
        (notarize, Certificate::Salted(list.clone(), flip(opened, 0))),
        (notarize, Certificate::Salted(false_list, opened.clone())),
        (notarize, Certificate::List(list.clone())),
        (finalize, Certificate::Signed(flip(bytes, 0))),
        (finalize, Certificate::Signed(flip(bytes, 100))),
    ] {
        assert!(!four.passes(subject, &certificate));
        assert!(!four.schemes[0].verify_certificate(&mut test_rng(), subject, &certificate, &Sequential));
    }
}

#[test]
fn votes_take_the_form_that_block_view_epoch_and_notarization_call_for() {
    let mut four = Four::<Plain>::new();
    let forms = |certificates: [Certificate; 2]| certificates.map(|c| matches!(c, Certificate::List(_)));
    assert_eq!(forms(four.view(&at(7, 3, 5))), [false, false]);
    assert_eq!(forms(four.view(&at(7, 4, 0))), [true, true]);
    assert_eq!(forms(four.view(&at(7, 9, 5))), [true, true]);
    for proposal in [&at(6, 5, 5), &at(8, 3, 6), &at(7, 17, 5)] {
        assert_eq!(form(&four.schemes[1].sign(Subject::Notarize { proposal }).unwrap()), 0);
    }
    // A finalize vote on a notarization that this process has not seen is plain.
    assert_eq!(form(&four.schemes[1].sign(Subject::Finalize { proposal: &at(7, 6, 5) }).unwrap()), 0);
    // A table under another digest than the card's gives no rows.
    let other = Dealt::new(4, four.voters.domain(), 7, 16, &[2; 32], |_, _| ());
    let carded = || Carded::read(&four.dealt.setting, &four.dealt.card()).unwrap().0;
    let session = |of: &Dealt, index| {
        let holding = of.holdings[1].clone().into();
        Session::new(of.setting.clone(), carded(), Some(of.table.clone()), Some((index, holding)))
    };
    assert!(session(&four.dealt, 1).holds() && !session(&other, 1).holds());
    // Nor does the holding of another member.
    assert!([0, 2, 3].iter().all(|index| !session(&four.dealt, *index).holds()));
    // Terms that name another epoch or term give no locks.
    let locks = |domain, epoch| {
        Locks::new(
            Arc::new(four.dealt.session(None)),
            domain,
            epoch,
            four.chain.clone(),
            None,
            [0; 32].into(),
        )
    };
    let domain = four.voters.domain();
    assert!(locks(domain, 7).is_some() && locks(domain, 8).is_none() && locks(&[0; 48], 7).is_none());
}

#[test]
fn a_vote_that_fails_on_its_face_names_its_sender() {
    let mut four = Four::<Plain>::new();
    let proposal = &at(7, 3, 5);
    let (notarize, finalize) = (Subject::Notarize { proposal }, Subject::Finalize { proposal });
    let (votes, one) = (four.votes(notarize), vec![Participant::new(1)]);
    let (first, second) = (SIGNATURE + four.dealt.setting.first_len(), four.dealt.setting.second_len());
    for vote in [
        changed(&votes[1], 1, first, 7),
        changed(&votes[1], 1, first, SIGNATURE),
        changed(&votes[1], 1, first + 1, first),
        changed(&votes[1], 0, SIGNATURE, first),
        changed(&votes[1], 2, second, first),
        changed(&votes[1], 3, first, first),
        Attestation { signer: one[0], signature: votes[2].signature.clone() },
    ] {
        assert_eq!(four.give(notarize, &[vote]), one);
    }
    assert_eq!(four.give(finalize, &votes[1..2]), one);
    // A false row blocks nobody, and counts as silence.
    assert!(
        four.give(notarize, &[changed(&votes[1], 1, first, SIGNATURE + 48), votes[2].clone()]).is_empty()
    );
    assert!(four.take().is_none() && four.give(notarize, &votes[3..]).is_empty());
    let salted = four.take().unwrap();
    assert!(four.schemes[1].verify_certificate(&mut test_rng(), notarize, &salted, &Sequential));
    let share = four.schemes[1].sign(finalize).unwrap();
    assert_eq!(four.give(finalize, &[changed(&share, 2, second + 1, second)]), one);
    assert_eq!(four.give(notarize, std::slice::from_ref(&share)), one);
    let alone =
        |subject, vote| four.schemes[0].verify_attestation(&mut test_rng(), subject, vote, &Sequential);
    assert!(alone(notarize, &votes[1]) && !alone(finalize, &share));
    let stranger = Attestation { signer: Participant::new(4), signature: share.signature.clone() };
    assert_eq!(four.give(finalize, &[stranger]), [Participant::new(4)]);
    assert!(four.give(finalize, &[share]).is_empty());
}

#[test]
fn the_holding_of_another_member_gives_no_row_and_no_share() {
    let mut four = Four::<Plain>::new();
    let proposal = &at(7, 3, 5);
    let [salted, _] = four.view(proposal);
    let forms_with = |holding| {
        let scheme = four.second(four.dealt.session(Some(holding)));
        let notarize = Subject::Notarize { proposal };
        assert!(scheme.verify_certificate(&mut test_rng(), notarize, &salted, &Sequential));
        [notarize, Subject::Finalize { proposal }].map(|subject| form(&scheme.sign(subject).unwrap()))
    };
    assert_eq!([forms_with(1), forms_with(2)], [[1, 2], [0, 0]]);
}

#[test]
fn a_plain_finalize_vote_bars_a_share_in_its_view() {
    for early in [false, true] {
        let mut four = Four::<Plain>::new();
        let proposal = &at(7, 3, 5);
        if early {
            assert_eq!(form(&four.schemes[3].sign(Subject::Finalize { proposal }).unwrap()), 0);
        }
        four.view(proposal);
        let last = form(&four.schemes[3].sign(Subject::Finalize { proposal }).unwrap());
        assert_eq!(last, if early { 0 } else { 2 });
    }
}

#[test]
fn votes_on_three_proposals_of_a_view_are_held() {
    for (last, again, forms) in [(7, 7, true), (7, 6, true), (8, 7, false), (8, 5, true)] {
        let mut four = Four::<Plain>::new();
        let give = |four: &Four<Plain>, block, from, to| {
            let subject = Subject::Notarize { proposal: &at(7, 3, block) };
            four.give(subject, &Four::<Plain>::new().votes(subject)[from..to]).is_empty()
        };
        assert!((5..=last).all(|block| give(&four, block, 1, 3)) && four.take().is_none());
        assert!(give(&four, again, 3, 4));
        assert_eq!(four.take().is_some(), forms);
    }
}

#[test]
fn votes_of_32_views_are_held() {
    for (last, forms) in [(34, true), (35, false)] {
        let mut four = Four::<Plain>::with(40);
        let give = |four: &Four<Plain>, view, who: usize| {
            let subject = Subject::Notarize { proposal: &at(7, view, 5) };
            four.give(subject, &[four.schemes[who].sign(subject).unwrap()]).is_empty()
        };
        assert!(give(&four, 3, 2) && (3..=last).all(|view| give(&four, view, 1)) && give(&four, 3, 3));
        assert_eq!(four.take().is_some(), forms);
    }
}

#[test]
fn an_erased_key_sends_no_share() {
    let mut four = Four::<Plain>::new();
    let proposal = &at(7, 3, 5);
    four.view(proposal);
    assert_eq!(form(&four.schemes[1].sign(Subject::Finalize { proposal }).unwrap()), 2);
    four.secrets[1].erase();
    assert!(four.schemes[1].sign(Subject::Finalize { proposal }).is_none());
}

/// A backend with a mark of its own.
#[derive(Clone, Debug)]
struct Apart;

impl Backend for Apart {
    type Secret = <Plain as Backend>::Secret;
    type Public = <Plain as Backend>::Public;

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        Plain::generate(seed)
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        Plain::expand(key)
    }

    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        Plain::sign(secret, message)
    }

    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        Plain::verify(public, message, signature)
    }

    fn faulted() -> &'static AtomicBool {
        static MARK: AtomicBool = AtomicBool::new(false);
        &MARK
    }
}

#[test]
fn a_second_vote_in_a_view_ends_all_signing() {
    for (first, second) in [(5, 6), (0, 5), (5, 0)] {
        Apart::faulted().store(false, SeqCst);
        let four = Four::<Apart>::new();
        let sign = |block| four.schemes[1].sign(Subject::Notarize { proposal: &at(7, 3, block) });
        assert!(sign(first).is_some() && sign(first).is_some() && !Apart::faulted().load(SeqCst));
        assert!(sign(second).is_none() && Apart::faulted().load(SeqCst) && sign(first).is_none());
    }
}

/// Validator 0 votes in views 3 to 8, one in each second if `slow`. It gives the calls to retire.
fn calls(slow: bool, skips: &[u64], open: &[u64]) -> u64 {
    let mut four = Four::<Plain>::new();
    for view in 3..9 {
        four.chain.calls.store(0, SeqCst);
        let proposal = &at(7, view, 5);
        if skips.contains(&view) {
            four.schemes[0].sign(Subject::Nullify::<Digest48> { round: proposal.round });
        } else if open.contains(&view) {
            four.schemes[0].sign(Subject::Notarize { proposal });
        } else {
            four.chain.calls.store(0, SeqCst);
            let formed = Four::<Plain>::new().view(proposal);
            four.schemes[0].sign(Subject::Notarize { proposal });
            let subject = Subject::Finalize { proposal };
            assert!(four.schemes[0].verify_certificate(&mut test_rng(), subject, &formed[1], &Sequential));
        }
        four.chain.seconds.fetch_add(u64::from(slow), SeqCst);
        four.take();
    }
    four.chain.calls.load(SeqCst)
}

#[test]
fn failed_views_are_counted_once_they_have_had_time() {
    assert_eq!([calls(true, &[4], &[]), calls(true, &[4, 6], &[]), calls(false, &[4, 6], &[])], [0, 1, 0]);
    assert_eq!(
        [calls(true, &[], &[4, 6]), calls(true, &[], &[3, 4, 6]), calls(false, &[], &[3, 4, 6])],
        [0, 1, 0]
    );
}

#[test]
fn a_client_takes_no_last_block_no_turn_and_no_other_term() {
    let mut four = Four::<Plain>::new();
    let (committee, domain, table) =
        (four.voters.committee().clone(), *four.voters.domain(), four.dealt.table.clone());
    let members = members(&four.dealt.setting, &committee, &domain).unwrap();
    let body = statement(&members, &table.tab, &table.terms);
    let vouch = |i: usize| {
        Party::signer(four.voters.clone(), &four.voters.participants()[i], four.secrets[i].clone())
    };
    let list = four.voters.assemble(2, (0..2).filter_map(|i| vouch(i)?.sign(&body))).unwrap();
    let keys = Keys::new(&committee, &domain, 7, &[four.dealt.card(), list.to_vec()].concat()).unwrap();
    let good = Header { height: 75, parent: [1; 48], domain, next: [0; 48], body: [2; 48] };
    for (view, header, passes) in [
        (3, good.clone(), true),
        (4, Header { height: 79, ..good.clone() }, false),
        (5, Header { next: [3; 48], ..good.clone() }, false),
        (6, Header { domain: [4; 48], ..good.clone() }, false),
        (7, Header { height: 85, ..good }, false),
    ] {
        let proposal = Proposal { payload: Digest48(header.digest()), ..at(7, view, 0) };
        let [_, Certificate::Signed(bytes)] = four.view(&proposal) else { panic!("a locked block") };
        assert_eq!(keys.is_final(10, &header, view, view - 1, &bytes), passes);
    }
}

/// Gives its messages, newest first.
#[derive(Debug)]
struct Script(PublicKey, Vec<Vec<u8>>);

impl Receiver for Script {
    type Error = std::io::Error;
    type PublicKey = PublicKey;

    async fn recv(&mut self) -> Result<Message<PublicKey>, Self::Error> {
        Ok((self.0.clone(), self.1.pop().unwrap().into()))
    }

    fn capacity(&self) -> NonZeroUsize {
        NonZeroUsize::MIN
    }
}

#[test]
fn a_count_of_zeros_is_bounded_by_the_size_of_a_vote() {
    let count = |zeros: usize| [&[7][..], &(zeros as u16).to_be_bytes()].concat();
    let messages = vec![vec![1], count(Vote::SIZE + 1), count(Vote::SIZE), count(2)];
    let mut trim = Trim(Script(Four::<Plain>::new().voters.participants()[0].clone(), messages));
    let lengths = [0; 4].map(|_| trim.recv().now_or_never().unwrap().unwrap().1.len());
    assert_eq!(lengths, [3, Vote::SIZE + 1, 3, 1]);
}
