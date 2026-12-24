use super::{Draw, Outcome, alt, compare, planted, same};
use crate::{Certificate, Deliver, Locks, Outbox, Rule, Scheme, Session, Vote, held, locks, mocks};
use bytes::Bytes;
use chain_core::{KEY, SIGNATURE, committee::quorum};
use chain_scheme::{Backend, Digest48, Party, Plain, mocks::parties};
use commonware_codec::{Decode, Encode, FixedSize};
use commonware_consensus::simplex::types::{Proposal, Subject};
use commonware_consensus::types::{Epoch, Round, View};
use commonware_cryptography::certificate::{Attestation, Scheme as Votes};
use commonware_cryptography::ed25519::PublicKey;
use commonware_p2p::{Message, Receiver};
use commonware_parallel::Sequential;
use commonware_utils::{Participant, iter::NonEmpty, test_rng};
use freshet::{Carded, table::Entry};
use futures::FutureExt;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::{num::NonZeroUsize, sync::Arc, time::Duration};

/// Each form has its own mark of faults.
#[derive(Clone, Debug)]
struct Marked<const K: usize>;

static MARKS: [AtomicBool; 2] = [AtomicBool::new(false), AtomicBool::new(false)];

impl<const K: usize> Backend for Marked<K> {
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
        &MARKS[K]
    }
}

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

/// Blocks whose digest begins with zero are not locked. Views have two seconds to end.
#[derive(Default)]
struct Chain {
    seconds: AtomicU64,
    calls: AtomicU64,
}

impl Rule for Chain {
    fn locked(&self, payload: &[u8]) -> bool {
        payload[0] != 0
    }

    fn stalled(&self, epoch: u64) {
        self.calls.fetch_add(epoch, SeqCst);
    }

    fn now(&self) -> Duration {
        Duration::from_secs(self.seconds.load(SeqCst))
    }

    fn patience(&self) -> Duration {
        Duration::from_secs(2)
    }
}

/// A kind (skip, notarize or finalize) and a proposal.
type About = (usize, Proposal<Digest48>);
type Cast = (u32, Vote);

fn subject((kind, proposal): &About) -> Subject<'_, Digest48> {
    match kind {
        0 => Subject::Nullify { round: proposal.round },
        1 => Subject::Notarize { proposal },
        _ => Subject::Finalize { proposal },
    }
}

fn at(epoch: u64, view: u64, block: u8) -> Proposal<Digest48> {
    Proposal::new(Round::new(Epoch::new(epoch), View::new(view)), View::new(view - 1), Digest48([block; 48]))
}

/// One node in one form.
struct Side<S> {
    scheme: S,
    formed: Deliver<Never>,
}

trait Form:
    for<'a> Votes<Subject<'a, Digest48> = Subject<'a, Digest48>, Signature = Vote, Certificate = Certificate>
{
}
impl Form for alt::scheme::Scheme<PublicKey, Marked<0>> {}
impl Form for Scheme<PublicKey, Marked<1>> {}

impl<S: Form> Side<S> {
    fn votes(votes: &[Cast]) -> Vec<Attestation<S>> {
        let one =
            |(i, vote): &Cast| Attestation { signer: Participant::new(*i), signature: vote.clone().into() };
        votes.iter().map(one).collect()
    }

    fn shown(votes: Vec<Attestation<S>>) -> Vec<Cast> {
        votes.iter().map(|vote| (vote.signer.get(), vote.signature.get().unwrap().clone())).collect()
    }

    fn sign(&self, about: &About) -> Vec<Cast> {
        Self::shown(self.scheme.sign::<Digest48>(subject(about)).into_iter().collect())
    }

    /// The verdicts on each vote alone and on all, and the list that they make.
    fn take(&self, about: &About, votes: &[Cast]) -> impl PartialEq + std::fmt::Debug + use<S> {
        let (rng, votes) = (&mut test_rng(), Self::votes(votes));
        let alone =
            |vote| self.scheme.verify_attestation::<_, Digest48>(rng, subject(about), vote, &Sequential);
        let alone: Vec<bool> = votes.iter().map(alone).collect();
        let list =
            NonEmpty::try_new(votes.clone().into_iter()).map(|v| self.scheme.assemble(v, &Sequential).ok());
        let all = self.scheme.verify_attestations::<_, Digest48, _>(rng, subject(about), votes, &Sequential);
        (alone, list, Self::shown(all.verified), all.invalid)
    }

    fn check(&self, about: &About, certificate: &Certificate) -> bool {
        self.scheme.verify_certificate::<_, Digest48>(
            &mut test_rng(),
            subject(about),
            certificate,
            &Sequential,
        )
    }

    fn drain(&mut self) -> Vec<Vec<u8>> {
        std::iter::from_fn(|| Some(self.formed.recv().now_or_never()?.unwrap().1.as_ref().to_vec())).collect()
    }
}

type Was = Side<alt::scheme::Scheme<PublicKey, Marked<0>>>;
type Is = Side<Scheme<PublicKey, Marked<1>>>;

type Parties<const K: usize> = Vec<Party<PublicKey, Marked<K>>>;

struct Net<'a> {
    dealt: &'a mocks::Dealt,
    parties: (Parties<0>, Parties<1>),
    chains: [Arc<Chain>; 2],
    nodes: Vec<(Was, Is)>,
    draw: Draw,
    cast: Vec<(About, Cast)>,
    made: Vec<(About, Certificate)>,
    /// Lists, salted notarizations, signed finalizations, faults and strikes.
    met: [usize; 5],
}

impl<'a> Net<'a> {
    fn new(dealt: &'a mocks::Dealt, seed: u64) -> Self {
        let n = dealt.setting.n;
        let was = parties(&mut test_rng(), b"chain", n as u32).0.schemes;
        let parties = (was, parties(&mut test_rng(), b"chain", n as u32).0.schemes);
        let (chains, draw, nodes) = (Default::default(), Draw(seed), Vec::new());
        let mut net = Net { dealt, parties, chains, nodes, draw, cast: vec![], made: vec![], met: [0; 5] };
        net.nodes = (0..n).map(|i| net.node(i, 0)).collect();
        net
    }

    /// Node i as a holder, or with no table, no holding, another's holding, no outbox or one of four faults.
    fn node(&self, i: usize, role: usize) -> (Was, Is) {
        let (dealt, domain) = (self.dealt, self.parties.0[i].voters().domain());
        let carded = || Carded::read(&dealt.setting, &dealt.card()).unwrap().0;
        let table = || (role != 1).then(|| dealt.table.clone());
        let whose = (i + usize::from(role == 3)) % dealt.setting.n;
        let holding = || (role != 2).then(|| dealt.holdings[whose].clone().into());
        let mut a = alt::locks::Session::new(dealt.setting.clone(), carded(), table(), holding());
        // Another's holding loads here at its own place, so that the tests at each vote are still met.
        let mut b = Session::new(dealt.setting.clone(), carded(), table(), Some(whose).zip(holding()));
        assert_eq!(a.holds(), b.holds());
        let faults = (role == 5, role == 6, role == 7, u8::from(role == 8));
        (a.forgets, a.slips, a.missalts, a.garbles) = faults;
        (_, b.faults.slips, b.faults.missalts, b.faults.garbles) = faults;
        let me = self.parties.0[i].voters().participants()[i].clone();
        let ends = || {
            let (outbox, inbox) = Outbox::new(i < 2);
            ((role != 4).then_some(outbox), Deliver::new(Never, me.clone(), inbox))
        };
        let ((out, formed), coins) = (ends(), [i as u8; 32]);
        let locks = alt::locks::Locks::new(a.into(), domain, 7, self.chains[0].clone(), out, coins.into());
        let was = Side { scheme: alt::scheme::Scheme::new(self.parties.0[i].clone(), locks), formed };
        let (out, formed) = ends();
        let mut locks = Locks::new(b.into(), domain, 7, self.chains[1].clone(), out, coins.into());
        locks.iter_mut().for_each(|locks| locks.forgets = faults.0);
        (was, Side { scheme: Scheme::new(self.parties.1[i].clone(), locks), formed })
    }

    /// Compares what node i hands to its engine, the strikes, the calls and the marks.
    fn look(&mut self, i: usize, about: &About) -> Outcome {
        let (was, is) = &mut self.nodes[i];
        let formed = is.drain();
        same("outbox", &was.drain(), &formed)?;
        let strikes = is.scheme.locks.as_ref().unwrap().state.lock().strikes.clone();
        same("strikes", &was.scheme.locks.as_ref().unwrap().state.lock().strikes, &strikes)?;
        same("calls", self.chains[0].calls.load(SeqCst), self.chains[1].calls.load(SeqCst))?;
        let fault = MARKS[1].swap(false, SeqCst);
        same("fault", MARKS[0].swap(false, SeqCst), fault)?;
        self.met[3] += usize::from(fault);
        self.met[4] = self.met[4].max(strikes.iter().sum::<u32>() as usize);
        let head = about.1.encode();
        for message in &formed {
            let message = &message[usize::from(i < 2)..];
            if let Some(rest) = message[1..].strip_prefix(&head[..]) {
                let made = Certificate::decode_cfg(Bytes::copy_from_slice(rest), &128).unwrap();
                self.met[usize::from(rest[0])] += 1;
                self.made.push(((1 + usize::from(message[0] / 2), about.1.clone()), made));
            }
        }
        Ok(())
    }

    fn sign(&mut self, i: usize, about: &About) -> Outcome {
        let vote = self.nodes[i].1.sign(about);
        same("sign", &self.nodes[i].0.sign(about), &vote)?;
        self.cast.extend(vote.into_iter().map(|vote| (about.clone(), vote)));
        self.look(i, about)
    }

    fn give(&mut self, i: usize, about: &About, votes: &[Cast]) -> Outcome {
        let (was, is) = (self.nodes[i].0.take(about, votes), self.nodes[i].1.take(about, votes));
        same("votes", format!("{was:?}"), format!("{is:?}"))?;
        self.look(i, about)
    }

    fn on(&self, about: &About) -> Vec<Cast> {
        self.cast.iter().filter(|(of, _)| of == about).map(|(_, vote)| vote.clone()).collect()
    }

    /// Some of the votes on the subject, with false and misplaced ones among them.
    fn mix(&mut self, about: &About) -> Vec<Cast> {
        let (mut votes, n) = (self.on(about), self.nodes.len());
        let draw = &mut self.draw;
        votes.retain(|_| !draw.one_in(4));
        if draw.one_in(6) && !self.cast.is_empty() {
            let near = self.cast.len() - 1 - draw.below(self.cast.len().min(3 * n));
            votes.push(self.cast[near].1.clone());
        }
        for (signer, vote) in &mut votes {
            let mut content = vote.content(Vote::SIZE - 1).unwrap();
            let end = content.iter().rposition(|byte| *byte != 0).unwrap_or(0);
            match draw.below(48) {
                0 => *signer = draw.below(n + 2) as u32,
                1 => *vote = Vote::new(draw.below(4) as u8, &[&content]),
                2 => content[end.min(SIGNATURE + 60)] = 255,
                3 => content[end + 1 + draw.below(3)] = 1,
                4 => content[draw.below(end + 1)] ^= 1,
                5 => content[end] ^= 2,
                _ => {}
            }
            *vote = Vote::new(vote.form(), &[&content]);
        }
        votes
    }

    fn show(&mut self, i: usize, near: &About) -> Outcome {
        let found: Vec<_> = self.made.iter().filter(|made| made.0.1 == near.1).cloned().collect();
        let Some((mut about, mut made)) = found.last().cloned().filter(|_| !self.draw.one_in(9)) else {
            return Ok(());
        };
        match self.draw.below(12) {
            0 => about.0 = self.draw.below(3),
            1 => about.1.payload.0[0] ^= 1,
            2 => {
                let bytes = Bytes::from(self.draw.spoil(&made.encode()));
                made = Certificate::decode_cfg(bytes, &128).unwrap_or(made);
            }
            3..6 => (about, made) = self.draw.pick(&found),
            _ => {}
        }
        same("certificate", self.nodes[i].0.check(&about, &made), self.nodes[i].1.check(&about, &made))?;
        self.look(i, &about)
    }

    /// All but one vote of a quorum come, then other subjects, then the last vote.
    fn crowd(&mut self, view: u64, before: &[About], between: &[About]) -> Outcome {
        let (about, t) = ((1, at(7, view, 9)), quorum(self.nodes.len()));
        self.nodes[0] = self.node(0, 0);
        (1..=t).try_for_each(|i| self.sign(i, &about))?;
        let votes = self.on(&about);
        before.iter().try_for_each(|other| self.give(0, other, &[]))?;
        self.give(0, &about, &votes[1..])?;
        between.iter().try_for_each(|other| self.give(0, other, &[]))?;
        self.give(0, &about, &votes[..1])
    }

    /// All vote, one node gathers, most see its certificate, and then the same for the second vote.
    fn round(&mut self, i: usize, proposal: &Proposal<Digest48>) -> Outcome {
        for about in [(1, proposal.clone()), (2, proposal.clone())] {
            (0..self.nodes.len()).try_for_each(|j| self.sign(j, &about))?;
            let votes = if self.draw.one_in(2) { self.on(&about) } else { self.mix(&about) };
            self.give(i, &about, &votes)?;
            (0..self.nodes.len()).try_for_each(|j| self.show(j, &about))?;
        }
        Ok(())
    }

    fn run(&mut self, steps: usize, calm: usize) -> Outcome {
        let (n, mut view) = (self.nodes.len(), 1);
        for _ in 0..steps {
            let i = self.draw.below(n);
            let near =
                view + self.draw.pick(&[0, 0, 0, 0, 0, 1]) - u64::from(view > 1 && self.draw.one_in(6));
            let block = if self.draw.one_in(calm) { self.draw.below(5) as u8 } else { (near % 7) as u8 };
            let (epoch, kind) = (7 + u64::from(self.draw.one_in(40)), self.draw.pick(&[0, 1, 1, 2, 2]));
            let about = (kind, at(epoch, near, block));
            match self.draw.below(32) {
                0..9 => self.sign(i, &about)?,
                9 | 10 => (0..n).try_for_each(|i| self.sign(i, &about))?,
                11..19 => {
                    let votes = self.mix(&about);
                    self.give(i, &about, &votes)?;
                }
                19..24 => self.show(i, &about)?,
                24 | 25 => (0..n).try_for_each(|i| self.show(i, &about))?,
                26 => view += 1,
                27 | 28 => {
                    view += 1;
                    self.round(i, &at(7, view, (view % 7) as u8))?;
                }
                29 | 30 => {
                    let now = self.chains[0].seconds.load(SeqCst) + 1;
                    let now = if self.draw.one_in(20) { now / 2 } else { now };
                    self.chains.iter().for_each(|chain| chain.seconds.store(now, SeqCst));
                }
                _ if self.draw.one_in(3) => {
                    let role = self.draw.pick(&[0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8]);
                    self.nodes[i] = self.node(i, role);
                }
                _ => {}
            }
        }
        Ok(())
    }
}

/// The first members lie in each third view, and view 9 has no nonce.
fn deal(n: usize, views: usize) -> mocks::Dealt {
    let domain = chain_core::hash::data(b"chain");
    mocks::Dealt::new(n, &domain, 7, views, &[1; 32], |place, view| {
        let liars = if place % 3 == 1 { (n - 1) / 3 } else { 0 };
        view.records.iter_mut().take(liars).for_each(|record| mocks::lie(record, n));
        if place == 8 {
            view.entry.clear();
            Entry::put_none(&mut view.entry);
        }
    })
}

fn runs(four: &mocks::Dealt, seven: &mocks::Dealt) -> Outcome {
    MARKS.iter().for_each(|mark| mark.store(false, SeqCst));
    let mut net = Net::new(four, 17);
    for (view, count) in [(1, 30), (3, 31), (4, 32)] {
        let later: Vec<_> = (1..=count).map(|k| (1, at(7, view + k, 1))).collect();
        net.crowd(view, &[], &later)?;
    }
    for (view, before, between) in [(6, 0, 3), (7, 1, 2), (10, 2, 0), (12, 2, 1)] {
        let others = |from: u8, count: u8| (0..count).map(|k| (2, at(7, view, from + k))).collect::<Vec<_>>();
        net.crowd(view, &others(20, before), &others(30, between))?;
    }
    let (mut met, mut calls) = ([0; 5], 0);
    for seed in 0..12 {
        let (dealt, steps) = if seed % 2 == 0 { (four, 450) } else { (seven, 170) };
        let mut net = Net::new(dealt, 30 + seed);
        net.run(steps, [4, 9, 40, 99][seed as usize / 3])?;
        (0..5).for_each(|k| met[k] += net.met[k]);
        calls += net.chains[1].calls.load(SeqCst) / 7;
    }
    assert!(met.iter().all(|count| *count > 10) && calls > 10, "{met:?}, {calls}");
    Ok(())
}

fn names_and_order() -> Outcome {
    let mut draw = Draw(21);
    for _ in 0..500 {
        let n = draw.pick(&[0, 1, 4, 7, 128]);
        let strikes: Vec<u32> = (0..n).map(|_| draw.pick(&[0, 0, 1, 2, 255, 256, u32::MAX])).collect();
        let mut order: Vec<usize> = (1..=strikes.len()).collect();
        order.sort_by_key(|i| strikes[i - 1] >> planted(23));
        same("order", order, held::order(&strikes))?;
        let (domain, len) = (draw.array(), draw.below(60));
        let (epoch, view, parent, payload) = (draw.word(), draw.word(), draw.word(), draw.bytes(len));
        let p = chain_core::vote::Proposal { epoch, view, parent, payload };
        same("message", alt::locks::message(&domain, &p), locks::message(&domain, &p))?;
        same("note", alt::locks::note(&domain, epoch), locks::note(&domain, epoch))?;
    }
    Ok(())
}

#[test]
fn votes_and_certificates() {
    compare(&[23], names_and_order);
    let (four, seven) = (deal(4, 40), deal(7, 16));
    compare(&[10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25], || runs(&four, &seven));
}
