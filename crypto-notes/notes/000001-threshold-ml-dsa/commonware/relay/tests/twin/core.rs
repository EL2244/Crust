//! The rules of the relay for one epoch, with no input or output.
//!
//! A [Relay] takes events with the time of their arrival, and leaves [Action]s for its caller.
//! The rule numbers are those of the specification.

use crate::{
    layout::{Layout, Shape},
    wire::{self, Kind, Message, PRINT, SALT, Slot},
};
use bytes::{BufMut, Bytes, BytesMut};
use commonware_codec::FixedSize;
use commonware_cryptography::Hasher;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, VecDeque},
    marker::PhantomData,
    num::{NonZeroU32, NonZeroU64},
    ops::AddAssign,
    time::Duration,
};

const LIST: &[u8] = b"certificate-relay/list";
const PART: &[u8] = b"certificate-relay/part";
const FINGERPRINT: &[u8] = b"certificate-relay/fingerprint";
const DRAW: &[u8] = b"certificate-relay/draw";
const ORDER: &[u8] = b"certificate-relay/order";

/// Slots above the last finalization that are remembered as held.
const HELD: usize = 1024;
/// The unit in which a round counts what it asks for: a whole certificate.
const WHOLE: usize = 1 << 10;
/// Lateness that the pace forgives, since timers wake on a coarse tick, and the pause before a replay.
const SLACK: Duration = Duration::from_millis(2);

/// A peer: validators are numbered as in the committee, and other peers follow.
pub type Peer = u32;

/// The relay's settings.
#[derive(Clone, Copy, Debug)]
pub struct Settings {
    /// How long a validator waits after an announcement for its own engine to form the certificate.
    pub grace: Duration,
    /// How long after the first announcement of a certificate a holder waits before it answers asks.
    pub hold: Duration,
    /// How long an ask may stay unanswered before more holders are asked.
    pub timeout: Duration,
    /// How long a holder keeps a certificate after announcing it.
    pub keep: Duration,
    /// The newest certificates that are kept whatever their age.
    pub keep_least: usize,
    /// The most certificates that are kept.
    pub keep_most: usize,
    /// Each announcement credits each peer with this multiple of the certificate's length.
    /// None serves at no charge.
    pub share: Option<NonZeroU32>,
    /// Bytes per second for answers, best about half of the uplink. None sends them as soon as they are due.
    pub rate: Option<NonZeroU64>,
    /// Votes remembered for each validator.
    pub votes: usize,
    /// Announcements remembered for each validator.
    pub announced: usize,
    /// Asks that may wait for each peer.
    pub waiting: usize,
    /// Whether votes that came too early for the engine are given to it again.
    pub replay: bool,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            grace: Duration::from_millis(25),
            hold: Duration::from_millis(100),
            timeout: Duration::from_millis(200),
            keep: Duration::from_secs(2),
            keep_least: 16,
            keep_most: 64,
            share: NonZeroU32::new(2),
            rate: None,
            votes: 32,
            announced: 16,
            waiting: 4,
            replay: true,
        }
    }
}

/// What the caller is to do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    /// Send to all peers.
    Broadcast(Bytes),
    /// Send to one peer.
    Send(Peer, Bytes),
    /// Give the engine this certificate as a message from the peer.
    Deliver(Peer, Bytes),
    /// Give the engine this vote again, as a message from the peer.
    Replay(Peer, Bytes),
}

/// Counts of events.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub announced: u64,
    /// Sends to all that went out whole, since the layout did not fit them.
    pub whole: u64,
    pub asked: u64,
    pub filled: u64,
    pub filled_bytes: u64,
    pub refused: u64,
    /// Certificates rebuilt from votes alone.
    pub rebuilt: u64,
    /// Certificates completed by an answer.
    pub pulled: u64,
    pub replayed: u64,
    pub malformed: u64,
}

impl AddAssign for Counts {
    fn add_assign(&mut self, other: Self) {
        self.announced += other.announced;
        self.whole += other.whole;
        self.asked += other.asked;
        self.filled += other.filled;
        self.filled_bytes += other.filled_bytes;
        self.refused += other.refused;
        self.rebuilt += other.rebuilt;
        self.pulled += other.pulled;
        self.replayed += other.replayed;
        self.malformed += other.malformed;
    }
}

/// A certificate of our own engine.
struct Kept<H: Hasher> {
    slot: Slot,
    message: Bytes,
    /// The parts, and the length of one.
    parts: Bytes,
    part: usize,
    /// The bytes of the message and of any second copy of its body.
    held: usize,
    digests: Vec<H::Digest>,
    announce: Bytes,
    /// The times of the first and of the last announcement.
    first: Duration,
    at: Duration,
    /// Peers whose ask was taken since then.
    taken: BTreeSet<Peer>,
    /// It has been announced more than once, so our engine stands still.
    repeated: bool,
    /// Validators that have announced this slot.
    heard: BTreeSet<Peer>,
}

impl<H: Hasher> Kept<H> {
    /// The length by which credit is counted. A layout may pad its parts beyond the message.
    fn length(&self) -> u64 {
        self.message.len().max(self.parts.len()) as u64
    }
}

/// An ask that waits for its answer to leave.
struct Waiting {
    peer: Peer,
    slot: Slot,
    digest: Bytes,
    missing: Vec<bool>,
    ready: Duration,
    /// A secret toss that orders the answers of one cycle, and serves as a lot.
    toss: u64,
}

/// A validator's announcement of a certificate that our engine lacks.
struct Offer<H: Hasher> {
    peer: Peer,
    subject: Bytes,
    frame: Bytes,
    digest: Bytes,
    shape: Shape,
    /// Announced since we last asked.
    fresh: bool,
    /// An ask is unanswered since this time.
    open: Option<Duration>,
    /// The ask is unanswered and not yet late.
    running: bool,
    /// The hash of the certificate that its answer completed.
    answer: Option<H::Digest>,
}

/// A slot that our engine lacks.
struct Want<H: Hasher> {
    offers: Vec<Offer<H>>,
    due: Option<Duration>,
    /// How many announcers the search has asked, or more by rule 4. One more is the base width of a round.
    reach: usize,
    /// Whom the running search has asked, and when its newest round began.
    asked: BTreeSet<Peer>,
    began: Duration,
    /// It waits for a finalization that covers it, whose search has this reach.
    parked: Option<usize>,
    /// Peers whose certificate the engine was given and has not yet taken up, and until when we wait for each.
    given: BTreeMap<Peer, Duration>,
    /// All who have stopped the rounds in this way. Each can do so once while an offer for the slot stands.
    gave: BTreeSet<Peer>,
}

impl<H: Hasher> Default for Want<H> {
    fn default() -> Self {
        let (asked, began, given, gave) = Default::default();
        Self { offers: Vec::new(), due: None, reach: 0, asked, began, parked: None, given, gave }
    }
}

struct Vote<H: Hasher> {
    slot: Slot,
    message: Bytes,
    subject: Bytes,
    part: Bytes,
    digest: Option<H::Digest>,
    /// It came while the engine was too far behind to be sure of taking it.
    early: bool,
    /// An ask has claimed it, so it stays until this time.
    pinned: Duration,
}

struct PeerState<H: Hasher> {
    blocked: bool,
    votes: VecDeque<Vote<H>>,
    announced: BTreeSet<Slot>,
    /// When an ask to it last failed, in steps of the counter, or zero if an answer has served since.
    failed: u64,
    /// Its announcements since we last asked it.
    since: usize,
    /// When we last asked it, in steps of the counter.
    asked: u64,
    /// When we asked it in each half of a turn, and until when the engine has heard of it lately.
    turned: [u64; 2],
    heard: Duration,
    /// The first cycle of answers in which it may be answered again.
    cycle: u64,
    /// Its credit when the total earned stood at `mark`.
    credit: u64,
    mark: u64,
}

impl<H: Hasher> Default for PeerState<H> {
    fn default() -> Self {
        Self {
            blocked: false,
            votes: VecDeque::new(),
            announced: BTreeSet::new(),
            failed: 0,
            since: usize::MAX,
            asked: 0,
            turned: [0; 2],
            heard: Duration::ZERO,
            cycle: 0,
            credit: u64::MAX,
            mark: 0,
        }
    }
}

/// The relay of one peer for one epoch.
pub struct Relay<L: Layout, H: Hasher> {
    settings: Settings,
    layout: L,
    epoch: u64,
    n: usize,
    me: Option<Peer>,
    payload: usize,
    seed: [u8; 32],

    /// The highest view that our engine has finalized, and the slots above it that it holds.
    finalized: Option<u64>,
    held: BTreeSet<Slot>,
    /// A view that our engine has reached, the lowest view whose early votes it is owed, and when it gets them.
    reached: u64,
    owed: u64,
    replay: Option<Duration>,

    kept: BTreeMap<Bytes, Kept<H>>,
    by_slot: BTreeMap<Slot, Bytes>,
    by_age: VecDeque<Bytes>,
    waiting: Vec<Waiting>,
    earned: u64,
    free_at: Duration,
    cycle: u64,
    /// The cycle of peers outside the committee.
    outer: u64,

    wants: BTreeMap<Slot, Want<H>>,
    peers: Vec<PeerState<H>>,
    step: u64,
    /// When the next turn is due, and the highest slot that each validator offered in each half of the last one.
    turn: Option<Duration>,
    goals: [BTreeMap<Peer, Slot>; 2],

    actions: Vec<Action>,
    counts: Counts,
    hasher: PhantomData<H>,
}

fn list_digest<H: Hasher>(subject: &[u8], frame: &[u8], parts: &[H::Digest]) -> Bytes {
    let mut hasher = H::default();
    hasher.update(LIST).update(subject).update(&(frame.len() as u64).to_be_bytes()).update(frame);
    for part in parts {
        hasher.update(part.as_ref());
    }
    Bytes::copy_from_slice(hasher.finalize().1.as_ref())
}

fn fingerprint<H: Hasher>(salt: &[u8], part: &H::Digest) -> [u8; PRINT] {
    let mut out = [0; PRINT];
    out.copy_from_slice(&H::hash(&[FINGERPRINT, salt, part.as_ref()]).as_ref()[..PRINT]);
    out
}

impl<L: Layout, H: Hasher> Relay<L, H> {
    /// A relay for a committee of `n` validators, whose block digests have `payload` bytes.
    /// `me` is our place in the committee, if any. `seed` is fresh and hidden from peers, who could otherwise
    /// foretell salts and the order of asks and answers.
    pub fn new(
        settings: Settings,
        layout: L,
        epoch: u64,
        n: usize,
        me: Option<Peer>,
        payload: usize,
        seed: [u8; 32],
    ) -> Self {
        assert!(n >= 1 && H::Digest::SIZE >= 32);
        Self {
            settings,
            layout,
            epoch,
            n,
            me,
            payload,
            seed,
            finalized: None,
            held: BTreeSet::new(),
            reached: 0,
            owed: 0,
            replay: None,
            kept: BTreeMap::new(),
            by_slot: BTreeMap::new(),
            by_age: VecDeque::new(),
            waiting: Vec::new(),
            earned: 0,
            free_at: Duration::ZERO,
            cycle: 0,
            outer: 0,
            wants: BTreeMap::new(),
            peers: (0..n).map(|_| PeerState::default()).collect(),
            step: 0,
            turn: None,
            goals: Default::default(),
            actions: Vec::new(),
            counts: Counts::default(),
            hasher: PhantomData,
        }
    }

    /// The actions that are due, oldest first.
    pub fn take(&mut self) -> Vec<Action> {
        std::mem::take(&mut self.actions)
    }

    /// The counts since they were last taken.
    pub fn take_counts(&mut self) -> Counts {
        std::mem::take(&mut self.counts)
    }

    /// When [Self::tick] has work next.
    pub fn wake(&self) -> Option<Duration> {
        let asks = self.wants.values().filter_map(|want| want.due).min();
        let answers = self.waiting.iter().map(|waiting| waiting.ready.max(self.free_at)).min();
        asks.into_iter().chain(answers).chain(self.replay).chain(self.turn).min()
    }

    /// The bytes of certificates, votes and peers' announcements that are held.
    pub fn stored(&self) -> usize {
        let kept: usize = self.kept.values().map(|kept| kept.held).sum();
        let votes: usize =
            self.peers.iter().flat_map(|peer| &peer.votes).map(|vote| vote.message.len()).sum();
        let offers = self.wants.values().flat_map(|want| &want.offers);
        kept + votes + offers.map(|offer| offer.subject.len() + offer.frame.len()).sum::<usize>()
    }

    fn faults(&self) -> usize {
        (self.n - 1) / 3
    }

    fn holds(&self, slot: &Slot) -> bool {
        slot.view <= self.finalized.unwrap_or(0) || self.held.contains(slot)
    }

    fn peer(&mut self, peer: Peer) -> &mut PeerState<H> {
        let index = peer as usize;
        if index >= self.peers.len() {
            self.peers.resize_with(index + 1, PeerState::default);
        }
        &mut self.peers[index]
    }

    /// A fresh salt and a fresh toss.
    fn draw(&mut self) -> (Bytes, u64) {
        self.step += 1;
        let draw = H::hash(&[DRAW, &self.seed, &self.step.to_be_bytes()]);
        let (salt, toss) = draw.as_ref().split_at(SALT);
        (
            Bytes::copy_from_slice(salt),
            u64::from_be_bytes(toss[..8].try_into().expect("checked at the start")),
        )
    }

    /// Rule 1. Our engine sends `message` to all. If this returns false, the caller sends it as it is.
    pub fn broadcast(&mut self, now: Duration, message: Bytes) -> bool {
        let Some(subject) = wire::read_subject(&message, self.payload) else { return false };
        if subject.epoch != self.epoch {
            return false;
        }
        // The finalization that we have announced serves all who lack a lower slot.
        let (view, last) = (subject.slot.view, subject.slot.kind == Kind::Finalize);
        if self.finalized.is_some_and(|top| top > view || (top == view && !last)) {
            return true;
        }
        self.thank(subject.slot, &message);
        let heard = self.mark_held(subject.slot);
        if subject.slot.kind != Kind::Notarize {
            self.reach(now, subject.slot.view);
        }
        if self.me.is_none() {
            return true;
        }
        let digest = match self.by_slot.get(&subject.slot) {
            Some(digest) if self.kept[digest].message == message => {
                self.kept.get_mut(digest).expect("listed by slot").repeated = true;
                digest.clone()
            }
            _ => match self.keep(now, subject, message, heard) {
                Some(digest) => digest,
                None => {
                    self.counts.whole += 1;
                    return false;
                }
            },
        };
        self.by_age.retain(|other| *other != digest);
        self.by_age.push_back(digest.clone());
        let kept = self.kept.get_mut(&digest).expect("just kept");
        kept.at = now;
        kept.taken.clear();
        let share = self.settings.share.map_or(0, |share| u64::from(share.get()));
        self.earned = self.earned.saturating_add(share.saturating_mul(kept.length()));
        self.actions.push(Action::Broadcast(kept.announce.clone()));
        self.counts.announced += 1;
        self.expire(now);
        true
    }

    /// Rule 9. Clears the mark of one holder whose answer is the certificate that our engine now sends.
    fn thank(&mut self, slot: Slot, message: &[u8]) {
        let offers = self.wants.get(&slot).map_or(&[][..], |want| &want.offers);
        let mut sent = None;
        let mut answered = offers.iter().filter(|offer| offer.answer.is_some());
        let served =
            |offer: &&Offer<H>| offer.answer == Some(*sent.get_or_insert_with(|| H::hash(&[message])));
        if let Some(offer) = answered.find(served) {
            self.peers[offer.peer as usize].failed = 0;
        }
    }

    /// Notes that the engine holds `slot`, forgets what this makes useless, and returns who had announced it.
    fn mark_held(&mut self, slot: Slot) -> BTreeSet<Peer> {
        let offers = self.wants.get(&slot).map_or(&[][..], |want| &want.offers);
        let heard = offers.iter().map(|offer| offer.peer).collect();
        if slot.kind == Kind::Finalize && self.finalized.is_none_or(|view| view < slot.view) {
            self.finalized = Some(slot.view);
            self.held.retain(|other| other.view > slot.view);
        } else if !self.holds(&slot) {
            self.held.insert(slot);
            if self.held.len() > HELD {
                self.held.pop_first();
            }
        }
        self.wants.retain(|other, _| !slot.covers(other));
        for peer in &mut self.peers {
            peer.announced.retain(|other| !slot.covers(other));
            peer.votes.retain(|vote| !slot.covers(&vote.slot));
        }
        heard
    }

    /// Cuts a certificate into frame and parts, and stores it under its digest.
    fn keep(
        &mut self,
        now: Duration,
        subject: wire::Subject,
        message: Bytes,
        heard: BTreeSet<Peer>,
    ) -> Option<Bytes> {
        let (body, copied): (Bytes, bool) = match self.layout.arrange(self.n, &message[subject.len..])? {
            Cow::Borrowed(lent) if *lent == message[subject.len..] => (message.slice(subject.len..), false),
            arranged => (arranged.into_owned().into(), true),
        };
        if *self.layout.restore(self.n, &body)? != message[subject.len..] {
            return None;
        }
        let frame = Bytes::from(self.layout.frame(self.n, &body)?);
        let shape = self.layout.shape(self.n, &frame)?;
        let end = shape.head + shape.signers.len() * shape.part;
        let rebuilds = body.len() == end + shape.tail
            && body[..shape.head] == frame[..shape.head]
            && body[end..] == frame[frame.len() - shape.tail..];
        if !rebuilds {
            return None;
        }
        let part = |i: usize| &body[shape.head + i * shape.part..shape.head + (i + 1) * shape.part];
        let digests: Vec<_> = (0..shape.signers.len()).map(|i| H::hash(&[PART, part(i)])).collect();
        let digest = list_digest::<H>(&message[..subject.len], &frame, &digests);
        let announce =
            Message::Announce { subject: message.slice(..subject.len), frame, digest: digest.clone() }
                .encode();
        if let Some(old) = self.by_slot.insert(subject.slot, digest.clone()) {
            self.kept.remove(&old);
            self.by_age.retain(|other| *other != old);
        }
        let kept = Kept {
            slot: subject.slot,
            parts: body.slice(shape.head..end),
            part: shape.part,
            held: message.len() + if copied { body.len() } else { 0 },
            message,
            digests,
            announce,
            first: now,
            at: now,
            taken: BTreeSet::new(),
            repeated: false,
            heard,
        };
        self.kept.insert(digest.clone(), kept);
        Some(digest)
    }

    fn expire(&mut self, now: Duration) {
        while let Some(oldest) = self.by_age.front() {
            let old = self.kept[oldest].at + self.settings.keep < now;
            let len = self.by_age.len();
            if len <= self.settings.keep_most && (len <= self.settings.keep_least || !old) {
                break;
            }
            let kept = self.kept.remove(oldest).expect("listed by age");
            self.by_slot.remove(&kept.slot);
            self.by_age.pop_front();
        }
    }

    /// Rule 2. A vote passes on the vote channel, from a peer or from our own engine.
    pub fn vote(&mut self, now: Duration, sender: Peer, vote: &[u8]) {
        if let Some(peer) = self.peers[..self.n].get_mut(sender as usize) {
            peer.heard = now + self.settings.timeout;
        }
        let Some(subject) = wire::read_subject(vote, self.payload) else { return };
        let Some((signer, at)) = wire::read_varint(vote, subject.len) else { return };
        if subject.epoch != self.epoch || signer != u64::from(sender) || sender as usize >= self.n {
            return;
        }
        if self.peers[sender as usize].blocked {
            return;
        }
        if Some(sender) == self.me {
            self.reach(now, subject.slot.view);
        }
        let known = |other: &Vote<H>| other.subject == vote[..subject.len];
        if self.holds(&subject.slot) || self.peers[sender as usize].votes.iter().any(known) {
            return;
        }
        let message = Bytes::copy_from_slice(vote);
        let Some(part) = self.layout.part(&message[at..]) else { return };
        let votes = &mut self.peers[sender as usize].votes;
        votes.push_back(Vote {
            slot: subject.slot,
            subject: message.slice(..subject.len),
            part: message.slice_ref(part),
            digest: None,
            early: self.reached == 0 || subject.slot.view > self.reached.saturating_add(1),
            pinned: Duration::ZERO,
            message,
        });
        if votes.len() > self.settings.votes {
            let oldest = votes.iter().position(|vote| vote.pinned <= now);
            votes.remove(oldest.expect("the new vote is not pinned"));
        }
    }

    /// Rule 10. The engine has voted in `view`, or has left it.
    fn reach(&mut self, now: Duration, view: u64) {
        if view > self.reached {
            self.reached = view;
            let mut votes = self.peers.iter().flat_map(|peer| &peer.votes);
            let early = self.settings.replay && votes.any(|vote| vote.early && vote.slot.view >= view);
            if early && self.replay.is_none() {
                (self.replay, self.owed) = (Some(now + SLACK), view);
            }
        }
    }

    /// Rule 10. Gives the engine the early votes for the views that it has now come to.
    fn replay(&mut self) {
        self.replay = None;
        for (index, peer) in self.peers.iter_mut().enumerate().filter(|(_, peer)| !peer.blocked) {
            for vote in &mut peer.votes {
                if vote.early && (self.owed..=self.reached.saturating_add(1)).contains(&vote.slot.view) {
                    vote.early = false;
                    self.counts.replayed += 1;
                    self.actions.push(Action::Replay(index as Peer, vote.message.clone()));
                }
            }
        }
    }

    /// Rule 10. A replayed vote found no room on its way to the engine, so it is given again.
    pub fn unplayed(&mut self, now: Duration, signer: Peer, message: &Bytes) {
        let votes = &mut self.peers[signer as usize].votes;
        if let Some(vote) = votes.iter_mut().find(|vote| vote.message == message) {
            vote.early = true;
            self.counts.replayed = self.counts.replayed.saturating_sub(1);
            self.replay = self.replay.or(Some(now + SLACK));
        }
    }

    /// A message arrives on the certificate channel.
    pub fn receive(&mut self, now: Duration, sender: Peer, bytes: Bytes) {
        if !wire::is_relay(&bytes) {
            self.deliver(now, sender, bytes);
            return;
        }
        if self.peer(sender).blocked || Some(sender) == self.me {
            return;
        }
        let well_formed = match Message::decode(&bytes, H::Digest::SIZE, self.payload) {
            Some(Message::Announce { subject, frame, digest }) => {
                let read = wire::read_subject(&subject, self.payload);
                let fits = self.announced(now, sender, subject, frame, digest);
                if fits && (sender as usize) < self.n && read.is_some_and(|read| read.epoch == self.epoch) {
                    self.heed(now, sender);
                }
                fits
            }
            Some(Message::Ask { digest, salt, held }) => self.asked(now, sender, digest, &salt, &held),
            Some(Message::Fill { digest, parts }) => self.filled(now, sender, &digest, &parts),
            Some(Message::Refuse { digest }) => self.failed(now, sender, &digest),
            None => false,
        };
        self.counts.malformed += u64::from(!well_formed);
    }

    /// Rules 11 and 12. An announcement sets a turn, and it shows its sender to an engine that has not heard of it.
    fn heed(&mut self, now: Duration, sender: Peer) {
        let later = now + self.settings.timeout;
        if !self.wants.is_empty() {
            self.turn.get_or_insert(later);
        }
        let peer = &mut self.peers[sender as usize];
        if let Some(newest) = self.by_age.back().filter(|_| peer.heard <= now) {
            peer.heard = later;
            self.actions.push(Action::Deliver(sender, self.kept[newest].message.clone()));
        }
    }

    /// Rule 3. A validator announces a certificate.
    fn announced(
        &mut self,
        now: Duration,
        sender: Peer,
        subject: Bytes,
        frame: Bytes,
        digest: Bytes,
    ) -> bool {
        let Some(read) = wire::read_subject(&subject, self.payload) else { return false };
        let Some(shape) = self.layout.shape(self.n, &frame) else { return false };
        if read.epoch != self.epoch || sender as usize >= self.n {
            return true;
        }
        let slot = read.slot;
        let since = &mut self.peers[sender as usize].since;
        *since = since.saturating_add(1);
        self.waiting.retain(|waiting| waiting.peer != sender || !slot.covers(&waiting.slot));
        self.drained(now);
        if let Some(ours) = self.by_slot.get(&slot) {
            self.kept.get_mut(ours).expect("listed by slot").heard.insert(sender);
        }
        if self.holds(&slot) {
            return true;
        }
        let want = self.wants.entry(slot).or_default();
        let offer = Offer {
            peer: sender,
            subject,
            frame,
            digest,
            shape,
            fresh: true,
            open: None,
            running: false,
            answer: None,
        };
        match want.offers.iter_mut().find(|old| old.peer == sender) {
            Some(old) => {
                if old.digest != offer.digest {
                    let running = old.running;
                    *old = offer;
                    old.running = running;
                }
                old.fresh = true;
            }
            None => want.offers.push(offer),
        }
        if want.due.is_none() {
            want.due = Some(now + self.settings.grace);
        }
        let announced = &mut self.peers[sender as usize].announced;
        announced.insert(slot);
        // Offers below the highest give way, but one for which the rounds wait stays while there is room.
        let spare = announced.len().saturating_sub(self.settings.announced);
        let awaited = |slot: &Slot| {
            let want = &self.wants[slot];
            want.offers.iter().any(|o| o.peer == sender && o.running) || want.given.contains_key(&sender)
        };
        let (asked, idle): (Vec<Slot>, Vec<Slot>) =
            announced.iter().take(spare).partition(|slot| awaited(slot));
        let over = asked.len().saturating_sub(self.settings.announced);
        let mut dropped = Vec::new();
        for lowest in idle.into_iter().chain(asked.into_iter().take(over)) {
            let want = self.wants.get_mut(&lowest).expect("announced slots are wanted");
            announced.remove(&lowest);
            want.offers.retain(|offer| offer.peer != sender);
            if want.offers.is_empty() {
                dropped.extend(
                    self.wants.remove(&lowest).expect("announced slots are wanted").given.into_keys(),
                );
            }
        }
        for peer in dropped {
            self.peers[peer as usize].failed = self.step.max(1);
        }
        true
    }

    /// Rule 6. A peer asks for a certificate that we announced.
    fn asked(&mut self, now: Duration, sender: Peer, digest: Bytes, salt: &[u8], held: &[u8]) -> bool {
        let Some(kept) = self.kept.get_mut(&digest) else {
            self.refuse(sender, digest);
            return true;
        };
        let len = kept.digests.len();
        let Some(bits) = wire::read_bits(held, len) else { return false };
        let prints = &held[len.div_ceil(8)..];
        if prints.len() != bits.iter().filter(|bit| **bit).count() * PRINT {
            return false;
        }
        if !kept.taken.insert(sender) {
            if !self.waiting.iter().any(|waiting| waiting.peer == sender && waiting.digest == digest) {
                self.refuse(sender, digest);
            }
            return true;
        }
        let mut prints = prints.chunks(PRINT);
        let mut missing = Vec::with_capacity(len);
        for (bit, part) in bits.iter().zip(&kept.digests) {
            missing.push(!*bit || prints.next() != Some(&fingerprint::<H>(salt, part)[..]));
        }
        let ready = now.max(kept.first + self.settings.hold);
        let slot = kept.slot;
        let toss = self.draw().1;
        self.waiting.push(Waiting { peer: sender, slot, digest, missing, ready, toss });
        let own = || self.waiting.iter().enumerate().filter(|(_, waiting)| waiting.peer == sender);
        if own().count() > self.settings.waiting {
            let later = own().skip(1).min_by_key(|(_, waiting)| waiting.slot);
            let (lowest, _) = later.or(own().next()).expect("not empty");
            let dropped = self.waiting.remove(lowest);
            self.drained(now);
            self.refuse(sender, dropped.digest);
        }
        true
    }

    fn refuse(&mut self, peer: Peer, digest: Bytes) {
        self.actions.push(Action::Send(peer, Message::Refuse { digest }.encode()));
        self.counts.refused += 1;
    }

    /// Ends the cycle if no ask of a validator is due, so that no peer saves its place for a later one.
    fn drained(&mut self, now: Duration) {
        let due = |waiting: &Waiting| waiting.ready <= now && (waiting.peer as usize) < self.n;
        self.cycle += u64::from(!self.waiting.iter().any(due));
    }

    /// Rule 7. Answers the asks that are due, validators first and each peer once in a cycle, at the pace and
    /// for their price.
    fn serve(&mut self, now: Duration) {
        while self.free_at <= now {
            // Of the asks of one peer the oldest goes first, so that none waits behind later ones, and it alone
            // draws. If it is withdrawn (rules 3, 6) or refused below, the next ask draws in the same cycle.
            let mut seen = BTreeSet::new();
            let ready = self.waiting.iter().enumerate().filter(|(_, waiting)| waiting.ready <= now);
            let oldest = ready.filter(|(_, waiting)| seen.insert(waiting.peer));
            let outside = |waiting: &Waiting| waiting.peer as usize >= self.n;
            let running = |waiting: &Waiting| if outside(waiting) { self.outer } else { self.cycle };
            let cycle = |waiting: &Waiting| self.peers[waiting.peer as usize].cycle.max(running(waiting));
            let turn = |waiting: &Waiting| (outside(waiting), cycle(waiting), waiting.toss);
            let Some((next, _)) = oldest.min_by_key(|(_, waiting)| turn(waiting)) else { return };
            let Waiting { peer, digest, missing, toss, .. } = self.waiting.remove(next);
            let inside = (peer as usize) < self.n;
            let running = if inside { &mut self.cycle } else { &mut self.outer };
            *running = self.peers[peer as usize].cycle.max(*running);
            let after = *running + 1;
            self.drained(now);
            let Some(kept) = self.kept.get(&digest) else {
                self.refuse(peer, digest);
                continue;
            };
            let mut parts = BytesMut::new();
            wire::write_bits(&mut parts, &missing);
            let bytes = (missing.iter().filter(|bit| **bit).count() * kept.part) as u64;

            // At least `price` other honest validators hold this slot, and the asker can turn to each of them.
            let others = kept.heard.len() - usize::from(kept.heard.contains(&peer));
            let price = others.saturating_sub(self.faults()) as u64;
            let cap = kept.length() * (self.n - 1 - self.faults()) as u64;
            let state = &mut self.peers[peer as usize];
            state.credit = state.credit.saturating_add(self.earned - state.mark).min(cap);
            state.mark = self.earned;
            if let Some(share) = self.settings.share {
                match state.credit.checked_sub(bytes * price) {
                    Some(rest) => state.credit = rest,
                    // While the chain stands credit grows slowly, so a few holders answer by lot.
                    None if kept.repeated && toss % price < u64::from(share.get()) => {}
                    None => {
                        self.refuse(peer, digest);
                        continue;
                    }
                }
            }

            for (i, _) in missing.iter().enumerate().filter(|(_, bit)| **bit) {
                parts.put_slice(&kept.parts[i * kept.part..(i + 1) * kept.part]);
            }
            let fill = Message::Fill { digest, parts: parts.freeze() }.encode();
            if let Some(rate) = self.settings.rate {
                let gap = Duration::from_nanos(fill.len() as u64 * 1_000_000_000 / rate);
                self.free_at = self.free_at.max(now.saturating_sub(SLACK)) + gap;
            }
            self.counts.filled += 1;
            self.counts.filled_bytes += fill.len() as u64;
            self.peers[peer as usize].cycle = after;
            self.actions.push(Action::Send(peer, fill));
        }
    }

    /// The vote of `signer` on `subject` that we hold, with its digest.
    fn part(&mut self, subject: &[u8], signer: u32) -> Option<(Bytes, H::Digest)> {
        let votes = &mut self.peers.get_mut(signer as usize)?.votes;
        let vote = votes.iter_mut().find(|vote| vote.subject == subject)?;
        let digest = *vote.digest.get_or_insert_with(|| H::hash(&[PART, &vote.part]));
        Some((vote.part.clone(), digest))
    }

    /// Whether we hold this vote and may keep it for an ask. Half of a signer's places stay free.
    fn can_pin(&self, now: Duration, subject: &[u8], signer: u32) -> bool {
        let Some(peer) = self.peers.get(signer as usize) else { return false };
        let room = 2 * peer.votes.iter().filter(|vote| vote.pinned > now).count() < self.settings.votes;
        peer.votes.iter().any(|vote| vote.subject == subject && (room || vote.pinned > now))
    }

    /// Keeps a vote until the answer to an ask can have come.
    fn pin(&mut self, now: Duration, subject: &[u8], signer: u32) -> bool {
        let pins = self.can_pin(now, subject, signer);
        if pins {
            let mut votes = self.peers[signer as usize].votes.iter_mut();
            votes.find(|vote| vote.subject == subject).expect("held").pinned = now + self.settings.keep;
        }
        pins
    }

    /// The certificate that `offer` announced, if these parts give its digest.
    fn join(layout: &L, n: usize, offer: &Offer<H>, parts: &[(Bytes, H::Digest)]) -> Option<Bytes> {
        let digests: Vec<_> = parts.iter().map(|(_, digest)| *digest).collect();
        if list_digest::<H>(&offer.subject, &offer.frame, &digests) != offer.digest {
            return None;
        }
        let mut out = BytesMut::from(&offer.subject[..]);
        out.put_slice(&offer.frame[..offer.shape.head]);
        for (part, _) in parts {
            out.put_slice(part);
        }
        out.put_slice(&offer.frame[offer.frame.len() - offer.shape.tail..]);
        Some([&offer.subject[..], &layout.restore(n, &out[offer.subject.len()..])?].concat().into())
    }

    /// The slot and position of the unanswered ask to `peer` for `digest`.
    fn open_ask(&self, peer: Peer, digest: &[u8]) -> Option<(Slot, usize)> {
        self.peers.get(peer as usize)?.announced.iter().find_map(|slot| {
            let offers = &self.wants.get(slot)?.offers;
            let found =
                |offer: &Offer<H>| offer.peer == peer && offer.open.is_some() && offer.digest == digest;
            Some((*slot, offers.iter().position(found)?))
        })
    }

    /// Rule 8. A holder answers.
    fn filled(&mut self, now: Duration, sender: Peer, digest: &[u8], sent: &Bytes) -> bool {
        let Some((slot, index)) = self.open_ask(sender, digest) else { return true };
        let offer = &self.wants[&slot].offers[index];
        let (subject, signers, len) = (offer.subject.clone(), offer.shape.signers.clone(), offer.shape.part);
        let mut at = signers.len().div_ceil(8);
        let bits = wire::read_bits(sent, signers.len())
            .filter(|bits| sent.len() == at + bits.iter().filter(|bit| **bit).count() * len);
        let Some(bits) = bits else {
            self.failed(now, sender, digest);
            return false;
        };
        let mut parts = Vec::with_capacity(signers.len());
        for (bit, signer) in bits.iter().zip(signers) {
            if *bit {
                let part = sent.slice(at..at + len);
                at += len;
                parts.push((part.clone(), H::hash(&[PART, &part])));
            } else if let Some(part) = self.part(&subject, signer) {
                parts.push(part);
            } else {
                return self.failed(now, sender, digest);
            }
        }
        let offer = &mut self.wants.get_mut(&slot).expect("found above").offers[index];
        let Some(message) = Self::join(&self.layout, self.n, offer, &parts) else {
            self.failed(now, sender, digest);
            return false;
        };
        (offer.open, offer.running, offer.answer) = (None, false, Some(H::hash(&[&message])));
        self.counts.pulled += 1;
        self.deliver(now, sender, message);
        true
    }

    /// Rule 8. A running ask fails: a round is due unless we await the engine or an ask of the newest round.
    fn failed(&mut self, now: Duration, sender: Peer, digest: &[u8]) -> bool {
        let Some((slot, index)) = self.open_ask(sender, digest) else { return true };
        let want = self.wants.get_mut(&slot).expect("found above");
        let offer = &mut want.offers[index];
        offer.open = None;
        if std::mem::take(&mut offer.running) {
            self.peers[sender as usize].failed = self.step;
            let open = |offer: &Offer<H>| offer.running && offer.open >= Some(want.began);
            if want.given.is_empty() && !want.offers.iter().any(open) {
                want.due = Some(now);
            }
        }
        true
    }

    /// Rule 9. Gives the engine a certificate, and stops asking for its slot for a while.
    fn deliver(&mut self, now: Duration, sender: Peer, message: Bytes) {
        let blocked = self.peer(sender).blocked;
        if let Some(subject) = wire::read_subject(&message, self.payload)
            && subject.epoch == self.epoch
            && !blocked
            && (sender as usize) < self.n
            && let Some(want) = self.wants.get_mut(&subject.slot)
        {
            if want.gave.insert(sender) {
                want.given.insert(sender, now + self.settings.timeout);
                want.due = Some(now + self.settings.timeout);
            } else {
                self.peers[sender as usize].failed = self.step.max(1);
            }
        }
        self.actions.push(Action::Deliver(sender, message));
    }

    /// Rule 9. The engine blocks or unblocks a peer. What a blocked peer gave may have been false.
    pub fn block(&mut self, now: Duration, peer: Peer, blocked: bool) {
        self.peer(peer).blocked = blocked;
        if !blocked {
            return;
        }
        self.peer(peer).votes.retain(|vote| vote.pinned > now);
        self.waiting.retain(|waiting| waiting.peer != peer);
        self.drained(now);
        for want in self.wants.values_mut() {
            let gave = want.given.remove(&peer).is_some();
            if gave || (want.parked.is_some() && want.given.is_empty()) {
                want.due = Some(want.given.values().copied().max().unwrap_or(now));
            }
        }
    }

    /// Time passes.
    pub fn tick(&mut self, now: Duration) {
        if !self.due(now).is_empty() {
            self.mark_late(now);
        }
        let parked: Vec<Slot> = self.due(now).into_iter().filter(|slot| self.park(now, *slot)).collect();
        for slot in self.due(now) {
            self.pursue(now, slot);
        }
        for slot in parked {
            if self.better(now, slot).is_none() {
                self.pursue(now, slot);
            }
        }
        if self.turn.is_some_and(|at| at <= now) {
            let fresh = [0, 1].map(|half| self.half_turn(now, half));
            self.turn = fresh.contains(&true).then(|| now + self.settings.timeout);
        }
        if self.replay.is_some_and(|at| at <= now) {
            self.replay();
        }
        self.expire(now);
        self.serve(now);
    }

    /// Rule 11. One half of a turn, which tells whether an offer was fresh.
    fn half_turn(&mut self, now: Duration, half: usize) -> bool {
        let above = |slot: &Slot| self.held.last().is_none_or(|top| top < slot);
        let inside = |slot: &Slot| if half == 0 { above(slot) } else { slot.kind == Kind::Finalize };
        let fresh = |offer: &&Offer<H>| offer.fresh && !self.peers[offer.peer as usize].blocked;
        let slots = || self.wants.iter().rev().filter(|(slot, _)| inside(slot));
        let more = slots().any(|(_, want)| want.offers.iter().any(|offer| fresh(&offer)));
        let mut highest = BTreeMap::new();
        for (place, (slot, want)) in slots().enumerate() {
            for (index, offer) in
                want.offers.iter().enumerate().filter(|(_, offer)| fresh(offer) && !offer.running)
            {
                highest.entry(offer.peer).or_insert((place, index, *slot));
            }
        }
        let waits =
            |slot: &Slot| self.wants.iter().any(|(other, want)| other.covers(slot) && !want.given.is_empty());
        let short = |goal: &Slot| !self.holds(goal) && (half == 1 || above(goal));
        let turns = highest
            .iter()
            .filter(|(peer, (.., slot))| !waits(slot) && self.goals[half].get(peer).is_some_and(short));
        let first = turns.min_by_key(|(peer, place)| (self.peers[**peer as usize].turned[half], **place));
        let first = first.map(|(peer, place)| (*peer, *place));
        self.goals[half] = highest.into_iter().map(|(peer, (.., slot))| (peer, slot)).collect();
        if let Some((peer, (_, index, slot))) = first {
            let (salt, mut want) = (self.draw().0, self.wants.remove(&slot).expect("a wanted slot"));
            let offer = &mut want.offers[index];
            let signers = offer.shape.signers.iter();
            let claimed: Vec<bool> = signers.map(|signer| self.pin(now, &offer.subject, *signer)).collect();
            let mut held = BytesMut::new();
            wire::write_bits(&mut held, &claimed);
            for (signer, _) in offer.shape.signers.iter().zip(&claimed).filter(|(_, claimed)| **claimed) {
                let (_, digest) = self.part(&offer.subject, *signer).expect("pinned votes are held");
                held.put_slice(&fingerprint::<H>(&salt, &digest));
            }
            let ask = Message::Ask { digest: offer.digest.clone(), salt, held: held.freeze() };
            self.actions.push(Action::Send(peer, ask.encode()));
            self.counts.asked += 1;
            (offer.fresh, offer.open, offer.running) = (false, Some(now), true);
            want.due.get_or_insert(now + self.settings.timeout);
            self.wants.insert(slot, want);
            let (step, peer) = (self.step, &mut self.peers[peer as usize]);
            (peer.since, peer.asked, peer.turned[half]) = (0, step, step);
        }
        more
    }

    /// Whether an honest validator surely stands behind an offer that is fresh, or asked and still awaited.
    fn real(&self, now: Duration, want: &Want<H>) -> bool {
        let recent = |since: Duration| now < since + self.settings.keep;
        let live = |offer: &&Offer<H>| offer.fresh || offer.open.is_some_and(recent);
        want.offers.iter().filter(live).count() > self.faults()
    }

    /// Rule 4. A finalization that makes `slot` needless, and that is with the engine or surely on its way.
    fn better(&self, now: Duration, slot: Slot) -> Option<Slot> {
        let above = self.wants.range(slot..).rev();
        let mut covering = above.filter(|(other, _)| **other != slot && other.covers(&slot));
        covering.find(|(_, want)| !want.given.is_empty() || self.real(now, want)).map(|(other, _)| *other)
    }

    fn due(&self, now: Duration) -> Vec<Slot> {
        let due = self.wants.iter().filter(|(_, want)| want.due.is_some_and(|due| due <= now));
        due.map(|(slot, _)| *slot).collect()
    }

    /// Rule 5. Marks the holders that have left an ask unanswered for a timeout.
    fn mark_late(&mut self, now: Duration) {
        for offer in self.wants.values_mut().flat_map(|want| &mut want.offers) {
            if offer.running && offer.open.is_none_or(|at| at + self.settings.timeout <= now) {
                offer.running = false;
                self.peers[offer.peer as usize].failed = self.step;
            }
        }
    }

    /// Ends the running round of `slot`.
    fn close(&mut self, now: Duration, slot: Slot) {
        let want = self.wants.get_mut(&slot).expect("due slots are wanted");
        for peer in std::mem::take(&mut want.given).into_keys() {
            // The engine has neither taken up nor refused what it was given, so there is no cause to hurry.
            want.reach = 0;
            want.asked.clear();
            self.peers[peer as usize].failed = self.step.max(1);
        }
        want.due = Some(now + self.settings.timeout);
    }

    /// Rule 4. Lets `slot` wait for a better certificate. Cheaters alone can run up the reach of a slot
    /// that may be false, so such a slot hands it on to no other, and keeps to its own course.
    fn park(&mut self, now: Duration, slot: Slot) -> bool {
        let Some(better) = self.better(now, slot) else { return false };
        let (real, reach) = (self.real(now, &self.wants[&slot]), self.wants[&slot].reach);
        // A wait for the engine that has timed out sets the reach to zero (rule 9).
        let handed = if self.wants[&slot].given.is_empty() { reach } else { 0 };
        let other = self.wants.get_mut(&better).expect("found among the wanted");
        if other.given.is_empty() {
            if !real && reach > 0 {
                return false;
            }
            if real && other.reach <= handed {
                (other.reach, other.due) = (handed, Some(now));
            }
        }
        let reach = other.reach;
        self.close(now, slot);
        self.wants.get_mut(&slot).expect("due slots are wanted").parked = Some(reach);
        true
    }

    /// Rule 5. One round for a slot that the engine lacks.
    fn pursue(&mut self, now: Duration, slot: Slot) {
        self.close(now, slot);

        // Order the fresh offers, and try those whose votes we all hold.
        let (salt, secret) = self.draw();
        let step = self.step;
        let mut want = self.wants.remove(&slot).expect("due slots are wanted");
        want.reach = want.reach.max(want.parked.take().unwrap_or(0));
        want.began = now;
        let share = self.settings.share.map_or(usize::MAX, |share| share.get() as usize);
        let faults = self.faults();
        let price = want.offers.len().saturating_sub(1 + faults);
        let running = self.wants.values().flat_map(|other| &other.offers).filter(|offer| offer.running);
        let busy: BTreeSet<Peer> = running.map(|offer| offer.peer).collect();
        let mut order = Vec::new();
        let (mut rebuilt, mut again) = (None, Vec::new());
        for (index, offer) in want.offers.iter().enumerate() {
            if !offer.fresh || self.peers[offer.peer as usize].blocked {
                continue;
            }
            let signers = offer.shape.signers.iter();
            let parts: Vec<_> = signers.map(|signer| self.part(&offer.subject, *signer)).collect();
            let missing = parts.iter().filter(|part| part.is_none()).count();
            if missing == 0 {
                let parts: Vec<_> = parts.iter().flatten().cloned().collect();
                if let Some(message) = Self::join(&self.layout, self.n, offer, &parts) {
                    if want.gave.contains(&offer.peer) {
                        again.push((index, message));
                        continue;
                    }
                    rebuilt = Some((index, message));
                    break;
                }
            }
            if offer.running {
                continue;
            }
            let peer = &self.peers[offer.peer as usize];
            let owed = missing.max(faults).min(parts.len());
            let drained = peer.since.saturating_mul(share).saturating_mul(parts.len()) < owed * price;
            let silent = !peer.votes.iter().any(|vote| vote.subject == offer.subject);
            let toss = H::hash(&[ORDER, &secret.to_be_bytes(), &offer.peer.to_be_bytes()]);
            let standing = (peer.failed > 0, busy.contains(&offer.peer), peer.failed);
            // A fraction and not a count, or an offer of one part would pass a list of which two are missing.
            let lacking = (missing * WHOLE).div_ceil(parts.len());
            order.push(((standing, drained, silent, lacking, peer.asked, toss), index, parts));
        }
        // Each sender is waited for once, so a second certificate from it stops no round.
        for (index, message) in again {
            let offer = &mut want.offers[index];
            offer.fresh = false;
            self.peers[offer.peer as usize].failed = step;
            self.counts.rebuilt += 1;
            self.actions.push(Action::Deliver(offer.peer, message));
        }
        if let Some((index, message)) = rebuilt {
            let offer = &mut want.offers[index];
            offer.fresh = false;
            let peer = offer.peer;
            self.wants.insert(slot, want);
            self.counts.rebuilt += 1;
            self.deliver(now, peer, message);
            return;
        }

        order.sort_unstable_by_key(|(key, ..)| *key);
        if order.is_empty() && want.offers.iter().all(|offer| !offer.running) {
            (want.due, want.reach) = (None, 0);
            want.asked.clear();
        }
        let (least, mut gap, mut most) = (want.reach + 1, 0, 0);
        for (count, (_, index, parts)) in order.into_iter().enumerate() {
            let offer = &mut want.offers[index];
            let can_pin = |signer: &&u32| self.can_pin(now, &offer.subject, **signer);
            let lacking = parts.len() - offer.shape.signers.iter().filter(can_pin).count();
            let cost = |count: usize| (count.min(parts.len()) * WHOLE).div_ceil(parts.len());
            // Cheaters may have given us other bytes for their votes, so an ask counts as f parts or more.
            // A round asks for no more than one announcement adds to our credit at each holder.
            most += cost(lacking.max(faults));
            let wide_enough = count >= least && 2 * gap > least * WHOLE;
            if wide_enough || (count > 0 && most > share.saturating_mul(WHOLE)) {
                break;
            }
            gap += cost(lacking);
            let signers = offer.shape.signers.iter();
            let claimed: Vec<bool> = signers.map(|signer| self.pin(now, &offer.subject, *signer)).collect();
            let mut held = BytesMut::new();
            wire::write_bits(&mut held, &claimed);
            for (part, _) in parts.iter().zip(&claimed).filter(|(_, claimed)| **claimed) {
                let (_, digest) = part.as_ref().expect("pinned votes are held");
                held.put_slice(&fingerprint::<H>(&salt, digest));
            }
            let ask = Message::Ask { digest: offer.digest.clone(), salt: salt.clone(), held: held.freeze() };
            self.actions.push(Action::Send(offer.peer, ask.encode()));
            self.counts.asked += 1;
            (offer.fresh, offer.open, offer.running) = (false, Some(now), true);
            want.reach += usize::from(want.asked.insert(offer.peer));
            let peer = &mut self.peers[offer.peer as usize];
            (peer.since, peer.asked) = (0, step);
        }
        self.wants.insert(slot, want);
    }
}
