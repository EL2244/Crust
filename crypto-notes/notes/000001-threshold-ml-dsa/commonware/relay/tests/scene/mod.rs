//! A committee of unchanged Simplex engines on a simulated network, with or without the relay.

#![allow(dead_code)]

use bytes::Bytes;
use chain_relay::{
    Channels, Counts, Layout, Lists, Monitor, Place, Settings, Whole,
    core::{Action, Relay},
    wire::{self, Kind, Message, Slot},
};
use chain_scheme::{Backend, mocks as fixtures, simplex::Scheme};
use commonware_actor::{Feedback, Unreliable};
use commonware_codec::{DecodeExt, Encode};
use commonware_consensus::{
    Reporter, Viewable,
    simplex::{
        Engine, Floor, ForwardPolicy, SkipBudget, SkipPolicy, config,
        elector::{self, Elector, RoundRobin},
        max_payload_size, mocks,
        types::{Activity, Notarize, Proposal, Vote},
    },
    types::{Epoch, Round, TermLength, View, ViewDelta},
};
use commonware_cryptography::{
    Hasher, Sha256, certificate::mocks::Fixture, ed25519::PublicKey, sha256::Digest,
};
use commonware_macros::select;
use commonware_p2p::{
    CheckedSender, LimitedSender, Receiver, Recipients, Sender, max_message_size,
    simulated::{self, Link, Network, Oracle},
};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Clock, IoBuf, IoBufs, Quota, Runner, Spawner, Supervisor, buffer::paged::CacheRef, deterministic,
};
use commonware_utils::{
    NZDuration, NZU16, NZU32, NZUsize, Probability, channel::mpsc, ordered::Set, sync::Mutex,
};
use std::{
    collections::BTreeMap,
    ops::Range,
    sync::Arc,
    time::{Duration, SystemTime},
};

pub const EPOCH: u64 = 0;
const SIGNATURE: usize = 3309;
const KEY: usize = 1952;
const WHOLE: Whole = Whole { max: 1 << 20 };
/// Messages per second to one peer on each channel but that of certificates.
const RATE: u32 = 1024;

pub fn ms(ms: u64) -> Duration {
    Duration::from_millis(ms)
}

/// A stand-in for ML-DSA-65 with its sizes and no security, so that large committees run fast.
/// As in ML-DSA, a signer can make many valid signatures on one message: only 32 bytes are checked.
#[derive(Clone, Debug)]
pub struct Toy;

impl Backend for Toy {
    type Secret = [u8; 32];
    type Public = [u8; 32];

    fn generate(seed: &[u8; 32]) -> (Self::Secret, [u8; KEY]) {
        let mut public = [0; KEY];
        public[..32].copy_from_slice(seed);
        (*seed, public)
    }

    fn expand(key: &[u8; KEY]) -> Self::Public {
        key[..32].try_into().unwrap()
    }

    fn sign(secret: &Self::Secret, message: &[u8]) -> [u8; SIGNATURE] {
        let mut out = [0; SIGNATURE];
        out[..32].copy_from_slice(&Sha256::hash(&[secret, message]));
        out
    }

    fn verify(public: &Self::Public, message: &[u8], signature: &[u8]) -> bool {
        signature.len() == SIGNATURE && signature[..32] == *Sha256::hash(&[public, message])
    }
}

/// How certificates travel.
#[derive(Clone, Copy, Debug)]
pub enum Form {
    /// As published: each certificate goes whole to each peer.
    Plain,
    /// The relay, which rebuilds lists from votes.
    Relay(Settings),
    /// The relay with no use of votes: each pull moves a whole list.
    Whole(Settings),
}

/// To whom the corrupt validators show their votes. They always show them to each other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Votes {
    All,
    Nobody,
    /// A corrupt leader proposes to f + 1 honest validators, and votes to notarize go to validator 0.
    /// So validator 0 alone can form the notarization of such a view.
    OneHolder,
    /// The same, but all cheaters except the last show these votes to all, so that their false
    /// announcements look as good as the true one.
    OneHolderShown,
    /// All but the honest validators from 1 to this index.
    Starve(usize),
    /// The same in views with a corrupt leader, and to nobody in the others.
    StarveAndRest(usize),
}

/// What the corrupt validators do. They are the last f validators, and never send a true certificate.
#[derive(Clone, Copy, Debug, Default)]
pub struct Lies {
    /// Give each peer another valid signature.
    pub reshape: bool,
    /// As leaders, propose another block to the honest validators with odd indices.
    pub equivocate: bool,
    /// Ask for all of each list that is announced.
    pub draw: bool,
    /// Announce each list that their engines form, and stay silent when asked.
    pub withhold: bool,
    /// Announce a spoiled copy of each list that their engines form, and serve it.
    pub forge: bool,
    /// Announce false lists for the next view, and meet each ask with the announcement again and a refusal.
    pub prime: bool,
    /// Announce lists for views that never come, many at a time.
    pub invent: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum Corrupt {
    None,
    /// They never start.
    Down,
    Acting(Votes, Lies),
}

#[derive(Clone)]
pub struct Scene {
    pub n: usize,
    pub form: Form,
    pub corrupt: Corrupt,
    /// Peers outside the committee, which run an engine with no key. They hear votes if the flag is set.
    pub observers: (usize, bool),
    /// One-way delay in milliseconds from one peer to another.
    pub delay: fn(usize, usize) -> u64,
    pub jitter: u64,
    /// The share of messages that arrive, in percent.
    pub success: u64,
    /// Bits a second that a peer can send, and receive.
    pub uplink: fn(usize) -> u64,
    pub downlink: fn(usize) -> u64,
    /// By default the simulator shares these rates evenly among a peer's links. If this is set, all that an
    /// honest peer sends leaves through one queue in the order of sending, and downlinks have no limit.
    pub one_queue: bool,
    /// Messages per second that a peer may send to another on the certificate channel.
    pub quota: u32,
    /// Each vote of an honest validator is sent once more after this time.
    pub echo: Option<Duration>,
    /// Validators below the index are cut off from all others between the two times.
    pub cut: Option<(usize, Duration, Duration)>,
    /// Validators below the index stop at the first time and start again on their disks at the second.
    pub restart: Option<(usize, Duration, Duration)>,
    /// Leaders follow a shuffled order, and otherwise that of the committee.
    pub shuffled: bool,
    /// Views that one leader leads in a row, and how many of them validators may vote ahead.
    pub term: Option<(u32, u64)>,
    pub leader_timeout: Duration,
    pub certification_timeout: Duration,
    pub retry: Duration,
    /// Bytes, blocks and views cover `warm` to `end`. A relay's counts and store run from its last start.
    pub warm: Duration,
    pub end: Duration,
    /// The figures begin with the first view that no honest peer has reached at `warm`, and end once each
    /// validator has led one view.
    pub one_turn: bool,
    pub seed: u64,
}

impl Scene {
    /// A calm committee on links of 50 ms and 1 Gbit/s.
    pub fn new(n: usize, form: Form) -> Self {
        Self {
            n,
            form,
            corrupt: Corrupt::None,
            observers: (0, true),
            delay: |_, _| 50,
            jitter: 5,
            success: 100,
            uplink: |_| 1_000_000_000,
            downlink: |_| 1_000_000_000,
            one_queue: false,
            quota: 1024,
            echo: None,
            cut: None,
            restart: None,
            shuffled: false,
            term: None,
            leader_timeout: ms(1000),
            certification_timeout: ms(1500),
            retry: ms(1000),
            warm: ms(1000),
            end: ms(6000),
            one_turn: false,
            seed: 1,
        }
    }

    pub fn faults(&self) -> usize {
        (self.n - 1) / 3
    }

    pub fn honest(&self) -> usize {
        match self.corrupt {
            Corrupt::None => self.n,
            _ => self.n - self.faults(),
        }
    }
}

/// What a run showed, for honest peers: validators first, then observers.
#[derive(Clone, Debug)]
pub struct Outcome {
    /// When each peer's engine first held each certificate.
    pub held: Vec<BTreeMap<Slot, Duration>>,
    /// Bytes sent on the channels for votes, certificates and the resolver, after the warm-up.
    pub sent: Vec<[u64; 3]>,
    /// Bytes that honest peers sent to each peer on the certificate channel after the warm-up, lost or not.
    pub received: Vec<u64>,
    pub counts: Vec<Counts>,
    pub stored: usize,
    /// Pairs (blocker, blocked) of committee indices, observers after validators.
    pub blocked: Vec<(usize, usize)>,
    pub validators: usize,
    pub warm: Duration,
    pub end: Duration,
    /// The end of the run.
    pub last: Duration,
}

/// The highest view with a certificate before this time.
fn highest(held: &BTreeMap<Slot, Duration>, before: Duration) -> u64 {
    held.iter().filter(|(_, at)| **at < before).map(|(slot, _)| slot.view).max().unwrap_or(0)
}

impl Outcome {
    fn slots(&self, kind: Kind) -> impl Iterator<Item = (&Slot, &Duration)> {
        let late =
            move |(slot, at): &(&Slot, &Duration)| slot.kind == kind && (self.warm..=self.end).contains(at);
        self.held[self.validators - 1].iter().filter(late)
    }

    /// Blocks that the last honest validator saw finalized after the warm-up.
    pub fn blocks(&self) -> usize {
        self.slots(Kind::Finalize).count()
    }

    pub fn nullified(&self) -> usize {
        self.slots(Kind::Nullify).count()
    }

    /// Views that ended after the warm-up, and at least one.
    pub fn views(&self) -> f64 {
        let held = &self.held[self.validators - 1];
        (highest(held, self.end) - highest(held, self.warm)).max(1) as f64
    }

    pub fn view_ms(&self) -> f64 {
        (self.end - self.warm).as_secs_f64() * 1000.0 / self.views()
    }

    /// How long after `time` the peer first came within one view of the last honest validator.
    pub fn caught_up(&self, peer: usize, time: Duration) -> Option<Duration> {
        let steps = (0..(self.end - time).as_millis() as u64).step_by(10).map(ms);
        let level = |wait: &Duration| {
            self.finalized(peer, time + *wait) + 1 >= self.finalized(self.validators - 1, time + *wait)
        };
        steps.into_iter().find(level)
    }

    /// How long after `time` the last honest validator next saw a finalization.
    pub fn resumed(&self, time: Duration) -> Option<Duration> {
        self.slots(Kind::Finalize).map(|(_, at)| *at).filter(|at| *at >= time).min().map(|at| at - time)
    }

    /// The highest view that `peer` had finalized by `time`.
    pub fn finalized(&self, peer: usize, time: Duration) -> u64 {
        let done = self.held[peer].iter().filter(|(slot, at)| slot.kind == Kind::Finalize && **at <= time);
        done.map(|(slot, _)| slot.view).max().unwrap_or(0)
    }

    /// Bytes a view on a channel: the mean and the most over honest validators.
    pub fn bytes(&self, channel: usize) -> (f64, f64) {
        let sent = self.sent[..self.validators].iter().map(|sent| sent[channel] as f64 / self.views());
        (sent.clone().sum::<f64>() / self.validators as f64, sent.fold(0.0, f64::max))
    }

    /// For each certificate, the time from its first honest holder until all honest validators held it or
    /// a finalization that covers it, in milliseconds and in rising order.
    pub fn spreads(&self) -> Vec<f64> {
        let held = &self.held[..self.validators];
        let mut first: BTreeMap<Slot, Duration> = BTreeMap::new();
        for (slot, at) in held.iter().flatten() {
            first.entry(*slot).and_modify(|old| *old = (*old).min(*at)).or_insert(*at);
        }
        let settled = self.last - Duration::from_secs(2);
        let mut out = Vec::new();
        for (slot, start) in first.iter().filter(|(_, at)| **at >= self.warm && **at <= settled) {
            let reach = |peer: &BTreeMap<Slot, Duration>| {
                let covering = peer.range(slot..).filter(|(other, _)| other.covers(slot));
                covering.map(|(_, at)| *at).min().unwrap_or(self.last)
            };
            let last = held.iter().map(reach).max().unwrap();
            out.push(last.saturating_sub(*start).as_secs_f64() * 1000.0);
        }
        out.sort_by(f64::total_cmp);
        out
    }

    pub fn longest_spread(&self) -> f64 {
        let whole = (self.end - self.warm).as_secs_f64() * 1000.0;
        self.spreads().last().copied().unwrap_or(whole)
    }

    /// Whether an honest peer blocked an honest peer. `n` is the size of the committee.
    pub fn framed(&self, n: usize) -> bool {
        let honest = |peer: usize| peer < self.validators || peer >= n;
        self.blocked.iter().any(|(from, to)| honest(*from) && honest(*to))
    }

    pub fn line(&self) -> String {
        let spreads = self.spreads();
        let sum = |pick: fn(&Counts) -> u64| self.counts.iter().map(pick).sum::<u64>();
        format!(
            "view {:.0} ms, blocks {}, nullified {}, votes {:.0} kB, certificates {:.1} kB (most {:.1}), \
             resolver {:.1} kB, spread {:.0} / {:.0} ms, asked {} filled {} refused {} rebuilt {} pulled {} \
             replayed {}, \
             stored {} kB, blocked {}",
            self.view_ms(),
            self.blocks(),
            self.nullified(),
            self.bytes(0).0 / 1000.0,
            self.bytes(1).0 / 1000.0,
            self.bytes(1).1 / 1000.0,
            self.bytes(2).0 / 1000.0,
            spreads.get(spreads.len() / 2).copied().unwrap_or(f64::NAN),
            self.longest_spread(),
            sum(|counts| counts.asked),
            sum(|counts| counts.filled),
            sum(|counts| counts.refused),
            sum(|counts| counts.rebuilt),
            sum(|counts| counts.pulled),
            sum(|counts| counts.replayed),
            self.stored / 1000,
            self.blocked.len(),
        )
    }
}

type Context = deterministic::Context;
type Raw = simulated::Sender<PublicKey, Context>;

/// Notes when an engine first holds a certificate.
#[derive(Clone)]
struct Log<B: Backend> {
    clock: Arc<Context>,
    start: SystemTime,
    held: Arc<Mutex<BTreeMap<Slot, Duration>>>,
    backend: std::marker::PhantomData<B>,
}

impl<B: Backend> Reporter for Log<B> {
    type Activity = Activity<Scheme<PublicKey, B>, Digest>;

    fn report(&mut self, activity: Self::Activity) -> Feedback {
        let kind = match &activity {
            Activity::Notarization(_) => Kind::Notarize,
            Activity::Nullification(_) => Kind::Nullify,
            Activity::Finalization(_) => Kind::Finalize,
            _ => return Feedback::Ok,
        };
        let now = self.clock.current().duration_since(self.start).unwrap();
        self.held.lock().entry(Slot { view: activity.view().get(), kind }).or_insert(now);
        Feedback::Ok
    }
}

/// What becomes of a message on its way to one peer: nothing, or these bytes.
type Rule = Arc<dyn Fn(usize, &IoBuf) -> Option<IoBuf> + Send + Sync>;

/// A sender that counts bytes and, at a corrupt validator, treats each recipient by a rule.
#[derive(Clone)]
struct Wire {
    inner: Raw,
    peers: Arc<Vec<PublicKey>>,
    /// Validators that never start. Sends to all or some skip them; sends to one and echoed votes do not.
    down: Range<usize>,
    me: usize,
    rule: Option<Rule>,
    queue: Option<mpsc::UnboundedSender<Queued>>,
    echo: Option<mpsc::UnboundedSender<IoBuf>>,
    sent: Arc<Mutex<u64>>,
    /// Bytes sent to each peer. On the certificate channel all honest senders share this count.
    reached: Arc<Mutex<BTreeMap<PublicKey, u64>>>,
}

enum WireChecked<'a> {
    Queued(&'a Wire, Vec<PublicKey>),
    Echoed(&'a mut Wire),
    Plain(<Raw as LimitedSender>::Checked<'a>, &'a Mutex<u64>, &'a Mutex<BTreeMap<PublicKey, u64>>),
    Ruled(&'a mut Wire, Recipients<PublicKey>),
}

impl LimitedSender for Wire {
    type PublicKey = PublicKey;
    type Checked<'a> = WireChecked<'a>;

    fn check(&mut self, recipients: Recipients<PublicKey>) -> Result<WireChecked<'_>, SystemTime> {
        if self.rule.is_some() {
            return Ok(WireChecked::Ruled(self, recipients));
        }
        if self.echo.is_some() {
            return Ok(WireChecked::Echoed(self));
        }
        let up = |peer: &&PublicKey| {
            !self.peers[self.down.clone()].contains(peer) && **peer != self.peers[self.me]
        };
        let recipients = match recipients {
            Recipients::All if !self.down.is_empty() => {
                Recipients::Some(self.peers.iter().filter(up).cloned().collect())
            }
            Recipients::Some(peers) => Recipients::Some(peers.iter().filter(up).cloned().collect()),
            recipients => recipients,
        };
        if self.queue.is_some() {
            let recipients = self.inner.check(recipients)?.recipients();
            return Ok(WireChecked::Queued(self, recipients));
        }
        Ok(WireChecked::Plain(self.inner.check(recipients)?, &self.sent, &self.reached))
    }
}

impl CheckedSender for WireChecked<'_> {
    type PublicKey = PublicKey;

    fn recipients(&self) -> Vec<PublicKey> {
        match self {
            Self::Plain(inner, ..) => inner.recipients(),
            Self::Queued(_, recipients) => recipients.clone(),
            Self::Ruled(..) | Self::Echoed(_) => Vec::new(),
        }
    }

    fn send(self, message: impl Into<IoBufs> + Send, priority: bool) -> Unreliable<Feedback> {
        let message = message.into().coalesce();
        match self {
            Self::Plain(inner, sent, reached) => {
                count(sent, reached, &inner.recipients(), message.len());
                inner.send(message, priority)
            }
            Self::Queued(wire, recipients) => {
                count(&wire.sent, &wire.reached, &recipients, message.len());
                wire.queue.as_ref().unwrap().send((wire.inner.clone(), recipients, message)).unwrap();
                Unreliable::new(Feedback::Ok)
            }
            Self::Echoed(wire) => {
                wire.echo.as_ref().unwrap().send(message.clone()).unwrap();
                wire.inner.send(Recipients::All, message, priority);
                Unreliable::new(Feedback::Ok)
            }
            Self::Ruled(wire, recipients) => {
                for (index, peer) in wire.peers.iter().enumerate() {
                    let named = match &recipients {
                        Recipients::All => true,
                        Recipients::Some(peers) => peers.contains(peer),
                        Recipients::One(one) => one == peer,
                    };
                    if named && let Some(message) = wire.rule.as_ref().unwrap()(index, &message) {
                        wire.inner.send(Recipients::One(peer.clone()), message, priority);
                    }
                }
                Unreliable::new(Feedback::Ok)
            }
        }
    }
}

fn count(sent: &Mutex<u64>, reached: &Mutex<BTreeMap<PublicKey, u64>>, recipients: &[PublicKey], len: usize) {
    *sent.lock() += (recipients.len() * len) as u64;
    for peer in recipients {
        *reached.lock().entry(peer.clone()).or_default() += len as u64;
    }
}

type Queued = (Raw, Vec<PublicKey>, IoBuf);

/// One peer's uplink as a single queue of `rate` bits a second.
async fn uplink(context: Context, rate: u64, mut queue: mpsc::UnboundedReceiver<Queued>) {
    let (mut free, mut turn) = (context.current(), 0);
    while let Some((mut sender, mut recipients, message)) = queue.recv().await {
        turn += 7;
        let first = turn % recipients.len().max(1);
        recipients.rotate_left(first);
        free = free.max(context.current());
        for peer in recipients {
            free += Duration::from_nanos(message.len() as u64 * 8_000_000_000 / rate);
            if free > context.current() + Duration::from_micros(250) {
                context.sleep_until(free).await;
            }
            sender.send(Recipients::One(peer), message.clone(), true);
        }
    }
}

/// Sees each vote of one validator, and turns a vote to notarize into one for another valid block.
type Twin = Arc<dyn Fn(&IoBuf) -> Option<IoBuf> + Send + Sync>;

fn twin<B: Backend>(
    scheme: Scheme<PublicKey, B>,
    payloads: Arc<mocks::relay::Relay<Digest, PublicKey>>,
    me: PublicKey,
) -> Twin {
    let certified = Mutex::new(BTreeMap::new());
    Arc::new(move |vote| match Vote::<Scheme<PublicKey, B>, Digest>::decode(vote.clone()).unwrap() {
        Vote::Notarize(Notarize { proposal, .. }) => {
            let block = (proposal.round, *certified.lock().get(&proposal.parent)?, 7u64).encode();
            let payload = Sha256::hash(&[&block]);
            payloads.broadcast(&me, Recipients::All, (payload, block));
            let proposal = Proposal::new(proposal.round, proposal.parent, payload);
            Some(Vote::Notarize(Notarize::sign(&scheme, proposal).unwrap()).encode().into())
        }
        Vote::Finalize(vote) => {
            certified.lock().insert(vote.view(), vote.proposal.payload);
            None
        }
        Vote::Nullify(_) => None,
    })
}

fn vote_rule(scene: &Scene, leaders: Vec<usize>, me: usize, votes: Votes, lies: Lies, twin: Twin) -> Rule {
    let (n, f, honest) = (scene.n, scene.faults(), scene.honest());
    Arc::new(move |to, vote| {
        let slot = wire::read_subject(vote.as_ref(), 32).unwrap().slot;
        let leader = leaders[(slot.view as usize - 1) % leaders.len()];
        let proposal = slot.kind == Kind::Notarize && leader == me;
        let last = if leader == n - 1 { n - 2 } else { n - 1 };
        let shown = (honest..n).contains(&to)
            || match votes {
                Votes::All => true,
                Votes::Nobody => false,
                Votes::OneHolder => to == 0 || slot.kind == Kind::Finalize || (proposal && to <= f),
                Votes::OneHolderShown if proposal => to <= f,
                Votes::OneHolderShown => {
                    to == 0 || slot.kind == Kind::Finalize || (me != last && leader >= honest)
                }
                Votes::Starve(victims) => !(1..=victims).contains(&to),
                Votes::StarveAndRest(victims) => !(1..=victims).contains(&to) && leader >= honest,
            };
        if !shown || to == me {
            return None;
        }
        let turned = slot.kind == Kind::Finalize || (proposal && to < honest && to % 2 == 1);
        if lies.equivocate
            && turned
            && let Some(other) = twin(vote)
        {
            return Some(other);
        }
        let mut bytes = vote.as_ref().to_vec();
        if lies.reshape {
            *bytes.last_mut().unwrap() = to as u8 + 1;
        }
        Some(bytes.into())
    })
}

/// A corrupt validator's conduct on the certificate channel. `formed` brings the lists of its own engine.
struct Cheater {
    scene: Scene,
    me: usize,
    lies: Lies,
    peers: Arc<Vec<PublicKey>>,
    sender: Raw,
    receiver: simulated::Receiver<PublicKey>,
    formed: mpsc::UnboundedReceiver<IoBuf>,
    primed: BTreeMap<Bytes, Bytes>,
}

impl Cheater {
    async fn run<L: Layout>(mut self, context: Context, layout: L) {
        let (start, n, lies) = (context.current(), self.scene.n, self.lies);
        let settings = Settings { hold: Duration::ZERO, share: None, ..Settings::default() };
        let mut relay =
            Relay::<_, Sha256>::new(settings, layout.clone(), EPOCH, n, Some(self.me as u32), 32, [0; 32]);
        loop {
            select! {
                list = self.formed.recv() => {
                    let now = context.current().duration_since(start).unwrap();
                    let mut list = list.unwrap().as_ref().to_vec();
                    if lies.forge {
                        let first = list.len() - (n - self.scene.faults()) * SIGNATURE;
                        list[first] ^= 1;
                    }
                    if lies.forge || lies.withhold {
                        relay.broadcast(now, list.into());
                    }
                },
                message = self.receiver.recv() => {
                    let now = context.current().duration_since(start).unwrap();
                    let (from, bytes) = message.unwrap();
                    let index = self.peers.iter().position(|peer| *peer == from).unwrap();
                    let bytes = Bytes::from(bytes);
                    match Message::decode(&bytes, 32, 32) {
                        _ if index >= self.scene.honest() => {}
                        Some(Message::Announce { subject, frame, digest }) => {
                            if lies.draw {
                                let parts = layout.shape(n, &frame).unwrap().signers.len();
                                let (salt, held) = (vec![0; wire::SALT].into(), vec![0; parts.div_ceil(8)].into());
                                let ask = Message::Ask { digest, salt, held };
                                self.sender.send(Recipients::One(from), ask.encode(), true);
                            }
                            if lies.prime && index == 0 {
                                self.prime(wire::read_subject(&subject, 32).unwrap().slot.view + 1, &frame);
                            }
                            if lies.invent && index == 0 {
                                self.invent(wire::read_subject(&subject, 32).unwrap().slot.view, frame);
                            }
                        }
                        Some(Message::Ask { digest, .. }) if self.primed.contains_key(&digest) => {
                            let again = self.primed[&digest].clone();
                            self.sender.send(Recipients::One(from.clone()), again, true);
                            self.sender.send(Recipients::One(from), Message::Refuse { digest }.encode(), true);
                        }
                        Some(Message::Ask { .. }) if lies.forge => {
                            relay.receive(now, index as u32, bytes);
                            relay.tick(now);
                        }
                        _ => {}
                    }
                },
            }
            for action in relay.take() {
                match action {
                    Action::Broadcast(bytes) => drop(self.sender.send(Recipients::All, bytes, true)),
                    Action::Send(to, bytes) => {
                        self.sender.send(Recipients::One(self.peers[to as usize].clone()), bytes, true);
                    }
                    _ => {}
                }
            }
        }
    }

    fn prime(&mut self, view: u64, frame: &Bytes) {
        for kind in [Kind::Notarize, Kind::Finalize] {
            let mut subject = vec![kind as u8, EPOCH as u8];
            wire::write_varint(&mut subject, view);
            subject.extend([1; 33]);
            let digest = Bytes::copy_from_slice(&Sha256::hash(&[&subject]));
            let offer =
                Message::Announce { subject: subject.into(), frame: frame.clone(), digest: digest.clone() };
            if self.primed.insert(digest, offer.encode()).is_none() {
                self.sender.send(Recipients::All, offer.encode(), true);
            }
        }
    }

    /// Announces finalizations and nullifications of views far ahead.
    fn invent(&mut self, view: u64, frame: Bytes) {
        for step in 0..20 {
            let mut subject = vec![2 - (step % 2) as u8, EPOCH as u8];
            wire::write_varint(&mut subject, 1_000_000 + 20 * view + step);
            if step % 2 == 0 {
                subject.extend([1; 33]);
            }
            let (subject, frame) = (subject.into(), frame.clone());
            let invented = Message::Announce { subject, frame, digest: vec![7; 32].into() };
            self.sender.send(Recipients::All, invented.encode(), true);
        }
    }
}

async fn link(oracle: &Oracle<PublicKey, Context>, scene: &Scene, peers: &[PublicKey], a: usize, b: usize) {
    let link = Link {
        latency: ms((scene.delay)(a, b)),
        jitter: ms(scene.jitter),
        success_rate: Probability::new(scene.success, 100).unwrap(),
    };
    oracle.add_link(peers[a].clone(), peers[b].clone(), link).await.unwrap();
}

/// What is noted of one peer, over all its starts. The monitor is that of the last start alone.
#[derive(Default)]
struct Books {
    held: Arc<Mutex<BTreeMap<Slot, Duration>>>,
    sent: [Arc<Mutex<u64>>; 3],
    monitor: Mutex<Monitor>,
}

/// What all peers of a scene share.
struct Stage<B: Backend> {
    scene: Scene,
    fixture: Fixture<Scheme<PublicKey, B>>,
    committee: Set<PublicKey>,
    peers: Arc<Vec<PublicKey>>,
    oracle: Oracle<PublicKey, Context>,
    elector: RoundRobin<Sha256>,
    leaders: Vec<usize>,
    start: SystemTime,
    payloads: Arc<mocks::relay::Relay<Digest, PublicKey>>,
    reached: Arc<Mutex<BTreeMap<PublicKey, u64>>>,
    books: Vec<Books>,
}

/// Runs one peer until its task is aborted.
async fn launch<B: Backend>(context: Context, stage: Arc<Stage<B>>, index: usize) {
    let Stage { scene, fixture, committee, peers, oracle, elector, leaders, start, payloads, reached, books } =
        &*stage;
    let (n, books) = (scene.n, &books[index]);
    let me = peers[index].clone();
    let control = oracle.control(me.clone());
    let (up, down) = ((scene.uplink)(index) as usize / 8, (scene.downlink)(index) as usize / 8);
    let mut queue = None;
    if scene.one_queue {
        let (into, out) = mpsc::unbounded_channel();
        context.child("uplink").spawn(move |context| uplink(context, 8 * up as u64, out));
        queue = Some(into);
    } else {
        oracle.limit_bandwidth(me.clone(), Some(up), Some(down)).await.unwrap();
    }
    let acting = match scene.corrupt {
        Corrupt::Acting(votes, lies) if (scene.honest()..n).contains(&index) => Some((votes, lies)),
        _ => None,
    };
    let wire = |inner: Raw, channel: usize, rule: Option<Rule>| Wire {
        inner,
        peers: peers.clone(),
        down: if matches!(scene.corrupt, Corrupt::Down) { scene.honest()..n } else { 0..0 },
        me: index,
        rule,
        queue: queue.clone(),
        echo: None,
        sent: books.sent[channel].clone(),
        reached: if channel == 1 { reached.clone() } else { Arc::default() },
    };
    let deaf = index >= n && !scene.observers.1;
    let open = async |channel: u64, rate: u32| {
        control.register(channel, Quota::per_second(NZU32!(rate))).await.unwrap()
    };
    let (vote_out, vote_in) = open(0, RATE).await;
    let (unused, silence) = open(3, RATE).await;
    let (list_out, list_in) = open(1, scene.quota).await;
    let (fetch_out, fetch_in) = open(2, RATE).await;
    let rule = acting.map(|(votes, lies)| {
        let twin = twin(fixture.schemes[index].clone(), payloads.clone(), me.clone());
        vote_rule(scene, leaders.clone(), index, votes, lies, twin)
    });
    let nothing: Rule = Arc::new(|_, _| None);
    let fetch = (wire(fetch_out, 2, acting.map(|_| nothing.clone())), fetch_in);

    let step = (1.0, 0.0);
    let conduct = mocks::application::Config::<Sha256, _> {
        me: me.clone(),
        relay: payloads.clone(),
        should_certify: mocks::application::Certifier::Always,
        propose_latency: step,
        verify_latency: step,
        certify_latency: step,
    };
    let (blocks, mailbox) = mocks::application::Application::new(context.child("blocks"), conduct);
    blocks.start();
    let log = Log::<B> {
        clock: Arc::new(context.child("log")),
        start: *start,
        held: books.held.clone(),
        backend: Default::default(),
    };
    let (epoch, buffer) = (Epoch::new(EPOCH), NZUsize!(96 * 1024));
    let rules = config::Config {
        epoch,
        floor: Floor::Genesis(mocks::application::genesis::<Sha256>(epoch)),
        scheme: fixture.schemes.get(index).unwrap_or(&fixture.verifier).clone(),
        elector: elector.clone(),
        automaton: mailbox.clone(),
        relay: mailbox,
        forward: ForwardPolicy::Disabled,
        reporter: log,
        blocker: control.clone(),
        strategy: Sequential,
        mailbox_size: NZUsize!(1500),
        partition: format!("peer-{index}"),
        page_cache: CacheRef::new(NZU16!(2048), NZUsize!(24)),
        replay_buffer: buffer,
        write_buffer: buffer,
        view_retention: ViewDelta::new(10),
        track_historical_votes: false,
        leader_timeout: scene.leader_timeout,
        certification_timeout: scene.certification_timeout,
        timeout_retry: scene.retry,
        skip: SkipPolicy::Enabled { timeout: ms(2000), budget: SkipBudget::Participants },
        fetch_timeout: NZDuration!(ms(1000)),
        fetch_retry_delay: ms(100),
    };
    let engine = Engine::new(context.child("simplex"), rules);

    if let Some((_, lies)) = acting {
        let (form, formed) = mpsc::unbounded_channel();
        let (scene, peers) = (scene.clone(), peers.clone());
        let whole = matches!(scene.form, Form::Whole(_));
        let cheater = Cheater {
            scene,
            me: index,
            lies,
            peers,
            sender: list_out,
            receiver: list_in,
            formed,
            primed: BTreeMap::new(),
        };
        context.child("cheater").spawn(move |context| async move {
            match whole {
                true => cheater.run(context, WHOLE).await,
                false => cheater.run(context, Lists::ML_DSA_65).await,
            }
        });
        let divert: Rule = Arc::new(move |to, list| {
            if to == 0 {
                form.send(list.clone()).unwrap();
            }
            None
        });
        let (votes, lists) = ((wire(vote_out, 0, rule), vote_in), (wire(unused, 1, Some(divert)), silence));
        context.sleep_until(*start).await;
        let _ = engine.start(votes, lists, fetch).await;
        return;
    }
    let mut votes = (wire(vote_out, 0, None), if deaf { silence } else { vote_in });
    if let Some(after) = scene.echo {
        let (into, mut out) = mpsc::unbounded_channel::<IoBuf>();
        votes.0.echo = Some(into);
        let sender = votes.0.inner.clone();
        context.child("echo").spawn(move |context| async move {
            while let Some(vote) = out.recv().await {
                let mut sender = sender.clone();
                context.child("vote").spawn(move |context| async move {
                    context.sleep(after).await;
                    sender.send(Recipients::All, vote, true);
                });
            }
        });
    }
    let lists = (wire(list_out, 1, None), list_in);
    macro_rules! relayed {
        ($layout:expr, $settings:expr) => {{
            let committee = committee.clone();
            let config = chain_relay::Config {
                me,
                place: Place::Engine(EPOCH),
                committees: move |_| Some(committee.clone()),
                layout: $layout,
                blocker: control,
                settings: $settings,
            };
            let Channels { votes, certificates, monitor } =
                chain_relay::start::<Digest, Sha256, _, _, _, _, _, _, _, _>(
                    context.child("relay"),
                    config,
                    votes,
                    lists,
                );
            *books.monitor.lock() = monitor;
            engine.start(votes, certificates, fetch)
        }};
    }
    context.sleep_until(*start).await;
    let running = match scene.form {
        Form::Plain => engine.start(votes, lists, fetch),
        Form::Relay(settings) => relayed!(Lists::ML_DSA_65, settings),
        Form::Whole(settings) => relayed!(WHOLE, settings),
    };
    let _ = running.await;
}

/// Plays a scene in simulated time. The same scene gives the same outcome.
pub fn play<B: Backend>(scene: &Scene) -> Outcome {
    let scene = scene.clone();
    let runtime = deterministic::Config::new().with_seed(scene.seed).with_cycle(Duration::from_micros(20));
    deterministic::Runner::new(runtime).start(|mut context| async move {
        let n = scene.n;
        let fixture = fixtures::simplex::<B, _>(&mut context, b"scene", n as u32);
        let outsiders = commonware_cryptography::ed25519::certificate::mocks::participants(
            &mut context,
            scene.observers.0 as u32,
        );
        let committee: Set<PublicKey> = fixture.participants.clone().try_into().unwrap();
        let peers: Arc<Vec<PublicKey>> =
            Arc::new(fixture.participants.iter().chain(outsiders.iter()).cloned().collect());
        let shape = simulated::Config {
            disconnect_on_block: true,
            tracked_peer_sets: NZUsize!(1),
            max_peers_per_set: NZUsize!(peers.len()),
            max_size: max_message_size(&[max_payload_size::<Scheme<PublicKey, B>, Digest>(n as u32)]),
        };
        let (inside, outside) = peers.split_at(n);
        let (wires, oracle) =
            Network::new_with_split_peers(context.child("wires"), shape, inside.to_vec(), outside.to_vec())
                .await;
        wires.start();

        let running =
            |peer: &usize| !matches!(scene.corrupt, Corrupt::Down) || !(scene.honest()..n).contains(peer);
        let running: Vec<usize> = (0..peers.len()).filter(running).collect();
        for &a in &running {
            for &b in running.iter().filter(|b| **b != a) {
                link(&oracle, &scene, &peers, a, b).await;
            }
        }
        let elector = match scene.shuffled {
            true => RoundRobin::<Sha256>::shuffled(&scene.seed.to_be_bytes()),
            false => RoundRobin::default(),
        };
        let (length, ahead) = scene.term.unwrap_or((1, 0));
        let elector = match length {
            1 => elector,
            _ => elector.with_term(TermLength::new(NZU32!(length)), ms(3000), ViewDelta::new(ahead)),
        };
        let built = elector::Config::<Scheme<PublicKey, B>>::build(elector.clone(), &committee);
        let leader = |view| built.elect(Round::new(Epoch::new(EPOCH), View::new(view)), ()).into();
        let leaders: Vec<usize> = (1..=n as u64 * u64::from(length)).map(leader).collect();
        let start = context.current() + ms(20);
        let stage = Arc::new(Stage {
            scene: scene.clone(),
            fixture,
            committee,
            peers: peers.clone(),
            oracle: oracle.clone(),
            elector,
            leaders,
            start,
            payloads: Arc::new(mocks::relay::Relay::new()),
            reached: Arc::default(),
            books: peers.iter().map(|_| Books::default()).collect(),
        });
        let begin = |context: &Context, stage: &Arc<Stage<B>>, index: usize, life: u32| {
            let (stage, context) = (stage.clone(), context.child("peer").with_attribute("index", index));
            context.with_attribute("life", life).spawn(move |context| launch(context, stage, index))
        };
        let tasks: Vec<_> = running.iter().map(|index| begin(&context, &stage, *index, 0)).collect();

        if let Some((count, from, until)) = scene.restart {
            let stage = stage.clone();
            context.child("restart").spawn(move |context| async move {
                context.sleep_until(start + from).await;
                tasks[..count].iter().for_each(|task| task.abort());
                context.sleep_until(start + until).await;
                let _again: Vec<_> = (0..count).map(|index| begin(&context, &stage, index, 1)).collect();
                std::future::pending::<()>().await;
            });
        }

        if let Some((apart, from, until)) = scene.cut {
            let (oracle, scene, peers, running) =
                (oracle.clone(), scene.clone(), peers.clone(), running.clone());
            context.child("cut").spawn(move |context| async move {
                let all = (0..apart).flat_map(|a| running.iter().map(move |b| (a, *b)));
                let pairs: Vec<(usize, usize)> = all.filter(|(a, b)| a < b).collect();
                context.sleep_until(start + from).await;
                for &(a, b) in &pairs {
                    let _ = oracle.remove_link(peers[a].clone(), peers[b].clone()).await;
                    let _ = oracle.remove_link(peers[b].clone(), peers[a].clone()).await;
                }
                context.sleep_until(start + until).await;
                for &(a, b) in &pairs {
                    link(&oracle, &scene, &peers, a, b).await;
                    link(&oracle, &scene, &peers, b, a).await;
                }
            });
        }

        context.sleep_until(start + scene.warm).await;
        let index = |key: &PublicKey| peers.iter().position(|peer| peer == key).unwrap();
        let honest = || (0..scene.honest()).chain(n..peers.len());
        let books = || honest().map(|peer| &stage.books[peer]);
        let bytes = |books: &Books| [0, 1, 2].map(|channel| *books.sent[channel].lock());
        let received = || {
            let reached = stage.reached.lock();
            honest().map(|peer| reached.get(&peers[peer]).copied().unwrap_or(0)).collect::<Vec<_>>()
        };
        // The two ends of the span. In a turn, times and received bytes follow the views of the last honest
        // validator, and the bytes that a peer sends follow its own views.
        let (mut times, mut got) = ([scene.warm, scene.end], [None, None]);
        let mut sent = vec![[None, None]; honest().count()];
        if scene.one_turn {
            // A turn begins as it ends, at the first certificate of a view, which is when lists are sent. By
            // another's views, a validator that is late at the start and early at the end counts one list more.
            let first = books().map(|books| highest(&books.held.lock(), scene.warm)).max().unwrap() + 1;
            let mut now = scene.warm;
            while now < scene.end && sent.iter().any(|ends| ends[1].is_none()) {
                now += ms(1);
                context.sleep_until(start + now).await;
                for (peer, books) in books().enumerate() {
                    let view = highest(&books.held.lock(), now);
                    for (side, mark) in [first, first + n as u64].into_iter().enumerate() {
                        if view >= mark && sent[peer][side].is_none() {
                            sent[peer][side] = Some(bytes(books));
                            if peer == scene.honest() - 1 {
                                (times[side], got[side]) = (now, Some(received()));
                            }
                        }
                    }
                }
            }
            assert!(sent.iter().all(|ends| ends[1].is_some()), "a peer did not end its turn");
        } else {
            got[0] = Some(received());
            books().zip(&mut sent).for_each(|(books, ends)| ends[0] = Some(bytes(books)));
            if scene.warm < scene.end {
                context.sleep_until(start + scene.end).await;
            }
        }
        // Outside a turn, the second end is now.
        let [warm, end] = times;
        let [before, after] = got.map(|got| got.unwrap_or_else(received));
        let received = after.iter().zip(before).map(|(after, before)| after - before).collect();
        let span = |(books, ends): (&Books, [Option<[u64; 3]>; 2])| {
            let [before, after] = ends.map(|end| end.unwrap_or_else(|| bytes(books)));
            [0, 1, 2].map(|channel| after[channel] - before[channel])
        };
        let sent = books().zip(sent).map(span).collect();
        // After one turn the run goes on, so that the last certificates of the turn can spread.
        let last = end + ms(if scene.one_turn { 2000 } else { 0 });
        context.sleep_until(start + last).await;
        Outcome {
            held: books().map(|books| books.held.lock().clone()).collect(),
            sent,
            received,
            counts: books().map(|books| books.monitor.lock().counts()).collect(),
            stored: books().map(|books| books.monitor.lock().stored()).max().unwrap_or(0),
            blocked: oracle
                .blocked()
                .await
                .unwrap()
                .iter()
                .map(|(from, to)| (index(from), index(to)))
                .collect(),
            validators: scene.honest(),
            warm,
            end,
            last,
        }
    })
}
