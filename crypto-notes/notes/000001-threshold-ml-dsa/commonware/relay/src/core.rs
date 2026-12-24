//! The rules of the relay for one epoch, with no input or output.
//!
//! A [Relay] takes events with the time of their arrival, and leaves [Action]s for its caller.
//! The rule numbers are those of the specification. The counters and times of a [Relay] saturate,
//! and turns among peers would end after 2^64 cycles.

use crate::{
    ext::{self, Hash},
    layout::{Layout, Shape},
    wire::{self, Kind, Message, PRINT, SALT, Slot, Subject},
};
use bytes::Bytes;
use std::{
    borrow::Cow,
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
/// The most bytes of one part.
const LONGEST: usize = u32::MAX as usize;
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
    /// Asks that may wait for each peer. The oldest keeps its place, so newer ones need at least two.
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

type Digest = Vec<u8>;

/// A certificate of our own engine.
struct Kept {
    slot: Slot,
    digest: Bytes,
    message: Bytes,
    /// The parts, and the length of one.
    parts: Bytes,
    part: usize,
    /// The bytes of the message and of any second copy of its body.
    held: usize,
    digests: Vec<Digest>,
    announce: Bytes,
    /// The times of the first and of the last announcement.
    first: Duration,
    at: Duration,
    /// Peers whose ask was taken since then.
    taken: Vec<Peer>,
    /// It has been announced more than once, so our engine stands still.
    repeated: bool,
    /// Validators that have announced this slot.
    heard: Vec<Peer>,
}

impl Kept {
    /// The length by which credit is counted. A layout may pad its parts beyond the message.
    fn length(&self) -> u64 {
        self.message.len().max(self.parts.len()) as u64
    }

    /// The bitmap of the missing parts, then these parts.
    fn fill(&self, missing: &[bool]) -> Vec<u8> {
        let mut out = Vec::new();
        wire::write_bits(&mut out, missing);
        for i in 0..missing.len() {
            if missing[i] {
                out.extend_from_slice(&self.parts[i * self.part..(i + 1) * self.part]);
            }
        }
        out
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
struct Offer {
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
    answer: Option<Digest>,
}

impl Offer {
    /// Whether it is fresh, or asked and still awaited.
    fn live(&self, now: Duration, keep: Duration) -> bool {
        match self.open {
            Some(since) => self.fresh || now < since.saturating_add(keep),
            None => self.fresh,
        }
    }

    /// Whether a round waits for it in vain.
    fn late(&self, now: Duration, timeout: Duration) -> bool {
        match self.open {
            Some(since) => self.running && since.saturating_add(timeout) <= now,
            None => self.running,
        }
    }

    /// Whether its ask is running and was sent at this time or later.
    fn open_since(&self, began: Duration) -> bool {
        match self.open {
            Some(since) => self.running && began <= since,
            None => false,
        }
    }
}

/// A slot that our engine lacks.
struct Want {
    slot: Slot,
    offers: Vec<Offer>,
    due: Option<Duration>,
    /// How many announcers the search has asked, or more by rule 4. One more is the base width of a round.
    reach: usize,
    /// Whom the running search has asked, and when its newest round began.
    asked: Vec<Peer>,
    began: Duration,
    /// It waits for a finalization that covers it, whose search has this reach.
    parked: Option<usize>,
    /// Peers whose certificate the engine was given and has not yet taken up, and until when we wait for each.
    given: Vec<(Peer, Duration)>,
    /// All who have stopped the rounds in this way. Each can do so once while an offer for the slot stands.
    gave: Vec<Peer>,
}

impl Want {
    fn new(slot: Slot) -> Self {
        let (offers, asked, given, gave) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        Self { slot, offers, due: None, reach: 0, asked, began: Duration::ZERO, parked: None, given, gave }
    }

    /// The validators that have announced it.
    fn announcers(&self) -> Vec<Peer> {
        let mut out = Vec::new();
        for k in 0..self.offers.len() {
            out.push(self.offers[k].peer);
        }
        out
    }

    /// Rule 3. Takes an announcement. A new digest replaces the old offer, for which a round may still wait.
    fn hear(&mut self, mut offer: Offer, due: Duration) {
        let peer = offer.peer;
        match self.offers.iter().position(|old| old.peer == peer) {
            Some(k) => {
                if self.offers[k].digest != offer.digest {
                    offer.running = self.offers[k].running;
                    self.offers[k] = offer;
                }
                self.offers[k].fresh = true;
            }
            None => self.offers.push(offer),
        }
        if self.due.is_none() {
            self.due = Some(due);
        }
    }

    /// Rule 9. The engine has blocked `peer`.
    fn blocked(&mut self, now: Duration, peer: Peer) {
        let gave = self.given.iter().any(|given| given.0 == peer);
        self.given.retain(|given| given.0 != peer);
        if gave || (self.parked.is_some() && self.given.is_empty()) {
            let mut due = if self.given.is_empty() { now } else { Duration::ZERO };
            for k in 0..self.given.len() {
                due = due.max(self.given[k].1);
            }
            self.due = Some(due);
        }
    }

    /// Rule 5. Ends the search if no ask is running.
    fn rest(&mut self) {
        if !self.offers.iter().any(|offer| offer.running) {
            self.due = None;
            self.reach = 0;
            self.asked = Vec::new();
        }
    }

    fn is_due(&self, now: Duration) -> bool {
        match self.due {
            Some(due) => due <= now,
            None => false,
        }
    }
}

struct Vote {
    slot: Slot,
    message: Bytes,
    subject: Bytes,
    part: Bytes,
    digest: Option<Digest>,
    /// It came while the engine was too far behind to be sure of taking it.
    early: bool,
    /// An ask has claimed it, so it stays until this time.
    pinned: Duration,
}

struct PeerState {
    blocked: bool,
    /// The oldest stands first.
    votes: Vec<Vote>,
    /// The lowest stands first.
    announced: Vec<Slot>,
    /// When an ask to it last failed, in steps of the counter, or zero if an answer has served since.
    failed: u64,
    /// Its announcements since we last asked it.
    since: usize,
    /// When we last asked it, in steps of the counter.
    asked: u64,
    /// The same for each half of a turn.
    turned: (u64, u64),
    /// Until when the engine has heard of it lately.
    heard: Duration,
    /// The first cycle of answers in which it may be answered again.
    cycle: u64,
    /// Its credit when the total earned stood at `mark`.
    credit: u64,
    mark: u64,
}

impl PeerState {
    fn new() -> Self {
        Self {
            blocked: false,
            votes: Vec::new(),
            announced: Vec::new(),
            failed: 0,
            since: usize::MAX,
            asked: 0,
            turned: (0, 0),
            heard: Duration::ZERO,
            cycle: 0,
            credit: u64::MAX,
            mark: 0,
        }
    }

    /// Forgets the announcements and votes that `slot` covers.
    fn forget(&mut self, slot: Slot) {
        self.announced.retain(|other| !slot.covers(other));
        self.votes.retain(|vote| !slot.covers(&vote.slot));
    }

    /// The place of its vote on `subject`.
    fn voted(&self, subject: &[u8]) -> Option<usize> {
        self.votes.iter().position(|vote| same(&vote.subject, subject))
    }

    /// Whether it has an early vote for this view or a later one.
    fn early(&self, view: u64) -> bool {
        self.votes.iter().any(|vote| vote.early && vote.slot.view >= view)
    }
}

/// An offer's place in the order of a round: its keys by rule 5, with the toss byte by byte.
struct Rank {
    keys: Vec<u64>,
    offer: usize,
}

/// What a round does with the fresh offers.
struct Survey {
    /// Those to ask, the first in front.
    order: Vec<Rank>,
    /// The first whose certificate the remembered votes give.
    rebuilt: Option<(usize, Bytes)>,
    /// The same, from senders for which the rounds have waited before.
    again: Vec<(usize, Bytes)>,
}

/// Validators, each with the slot of its highest fresh offer whose ask does not run.
type Goals = Vec<(Peer, Slot)>;

/// What one half of a turn has found, from the highest slot down.
struct Turn {
    /// Whether an unblocked validator has a fresh offer, and the goals for the next turn.
    fresh: bool,
    met: Goals,
    /// The offer to ask, by slot and place, behind the step of its validator's last turn.
    first: Option<(u64, usize, usize)>,
}

impl Turn {
    /// An offer that may be asked, of a validator whose last turn was at this step.
    fn meet(&mut self, step: u64, w: usize, k: usize) {
        let ahead = match self.first {
            Some(first) => step < first.0,
            None => true,
        };
        if ahead {
            self.first = Some((step, w, k));
        }
    }
}

/// The slot that is noted for a validator.
#[allow(clippy::manual_map)]
fn noted(list: &[(Peer, Slot)], peer: Peer) -> Option<Slot> {
    match list.iter().position(|entry| entry.0 == peer) {
        Some(k) => Some(list[k].1),
        None => None,
    }
}

/// The relay of one peer for one epoch.
pub struct Relay<L: Layout, H: Hash> {
    settings: Settings,
    layout: L,
    epoch: u64,
    n: usize,
    me: Option<Peer>,
    payload: usize,
    seed: [u8; 32],

    /// The highest view that our engine has finalized, and the slots above it that it holds, the lowest first.
    finalized: Option<u64>,
    held: Vec<Slot>,
    /// A view that our engine has reached, the lowest view whose early votes it is owed, and when it gets them.
    reached: u64,
    owed: u64,
    replay: Option<Duration>,

    /// In the order of their last announcements.
    kept: Vec<Kept>,
    waiting: Vec<Waiting>,
    earned: u64,
    free_at: Duration,
    cycle: u64,
    /// The cycle of peers outside the committee.
    outer: u64,

    /// The lowest slot stands first.
    wants: Vec<Want>,
    peers: Vec<PeerState>,
    step: u64,
    /// When the next turn is due, and the highest slot that each validator offered in each half of the last one.
    turn: Option<Duration>,
    goals: (Goals, Goals),

    actions: Vec<Action>,
    counts: Counts,
    hasher: PhantomData<H>,
}

fn same(a: &Bytes, b: &[u8]) -> bool {
    a[..] == *b
}

fn bump(count: &mut u64) {
    *count = count.saturating_add(1);
}

/// Adds a peer to a set, and tells whether it is new.
fn add(set: &mut Vec<Peer>, peer: Peer) -> bool {
    if set.contains(&peer) {
        return false;
    }
    set.push(peer);
    true
}

/// Puts `item` at place `at`, and moves the later items up.
fn put<T>(list: &mut Vec<T>, at: usize, item: T) {
    let mut i = list.len();
    list.push(item);
    while i > at {
        list.swap(i - 1, i);
        i -= 1;
    }
}

/// Adds a slot to a rising list.
fn add_slot(list: &mut Vec<Slot>, slot: Slot) {
    if !list.contains(&slot) {
        let at = list.iter().position(|other| slot.below(other)).unwrap_or(list.len());
        put(list, at, slot);
    }
}

fn ones(bits: &[bool]) -> usize {
    bits.iter().filter(|bit| **bit).count()
}

fn sooner(time: Option<Duration>, other: Duration) -> Option<Duration> {
    match time {
        Some(time) => Some(time.min(other)),
        None => Some(other),
    }
}

/// A number of parts as a fraction of all `parts`, rounded up.
fn cost(count: usize, parts: usize) -> usize {
    (count.min(parts) * WHOLE).div_ceil(parts)
}

/// `digests` holds the digests of the parts, end to end.
fn list_digest<H: Hash>(subject: &[u8], frame: &[u8], digests: &[u8]) -> Digest {
    H::of(&[LIST, subject, &(frame.len() as u64).to_be_bytes(), frame, digests])
}

fn part_digest<H: Hash>(part: &[u8]) -> Digest {
    H::of(&[PART, part])
}

fn message_digest<H: Hash>(message: &[u8]) -> Digest {
    H::of(&[message])
}

/// The toss that orders the offers of one round.
fn order_toss<H: Hash>(secret: u64, peer: Peer) -> Digest {
    H::of(&[ORDER, &secret.to_be_bytes(), &peer.to_be_bytes()])
}

fn widen(out: &mut Vec<u64>, bytes: &[u8]) {
    for j in 0..bytes.len() {
        out.push(u64::from(bytes[j]));
    }
}

fn fingerprint<H: Hash>(salt: &[u8], part: &[u8]) -> [u8; PRINT] {
    let mut out = [0; PRINT];
    out.copy_from_slice(&H::of(&[FINGERPRINT, salt, part])[..PRINT]);
    out
}

/// Rule 6. For each part, whether the asker shows no print of it or a wrong one.
fn missing<H: Hash>(digests: &[Digest], salt: &[u8], bits: &[bool], prints: &[u8]) -> Vec<bool> {
    let mut out = Vec::with_capacity(bits.len());
    let mut at = 0;
    for i in 0..bits.len() {
        if bits[i] {
            out.push(prints[at..at + PRINT] != fingerprint::<H>(salt, &digests[i])[..]);
            at += PRINT;
        } else {
            out.push(true);
        }
    }
    out
}

/// The digest of each part, and all of them end to end.
fn digests<H: Hash>(parts: &[u8], count: usize, part: usize) -> (Vec<Digest>, Vec<u8>) {
    let (mut each, mut all) = (Vec::new(), Vec::new());
    for i in 0..count {
        let digest = part_digest::<H>(&parts[i * part..(i + 1) * part]);
        all.extend_from_slice(&digest);
        each.push(digest);
    }
    (each, all)
}

/// The bytes that a layout gave for `input`, unless it lent bytes equal to the input.
fn other(input: &[u8], given: Cow<[u8]>) -> Option<Vec<u8>> {
    match given {
        Cow::Borrowed(bytes) => {
            if *bytes == *input {
                None
            } else {
                Some(bytes.to_vec())
            }
        }
        Cow::Owned(bytes) => Some(bytes),
    }
}

/// The certificate that `offer` announced, if these parts give its digest.
fn join<L: Layout, H: Hash>(layout: &L, n: usize, offer: &Offer, parts: &[(Bytes, Digest)]) -> Option<Bytes> {
    let mut digests = Vec::new();
    for i in 0..parts.len() {
        digests.extend_from_slice(&parts[i].1);
    }
    if !same(&offer.digest, &list_digest::<H>(&offer.subject, &offer.frame, &digests)) {
        return None;
    }
    let mut out = offer.subject.to_vec();
    out.extend_from_slice(&offer.frame[..offer.shape.head]);
    for i in 0..parts.len() {
        out.extend_from_slice(&parts[i].0);
    }
    out.extend_from_slice(&offer.frame[offer.frame.len() - offer.shape.tail..]);
    let arranged = &out[offer.subject.len()..];
    if let Some(body) = other(arranged, layout.restore(n, arranged)?) {
        out = offer.subject.to_vec();
        out.extend_from_slice(&body);
    }
    Some(Bytes::from(out))
}

impl<L: Layout, H: Hash> Relay<L, H> {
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
        assert!(n >= 1 && H::SIZE >= 32);
        let mut peers = Vec::new();
        for _ in 0..n {
            peers.push(PeerState::new());
        }
        Self {
            settings,
            layout,
            epoch,
            n,
            me,
            payload,
            seed,
            finalized: None,
            held: Vec::new(),
            reached: 0,
            owed: 0,
            replay: None,
            kept: Vec::new(),
            waiting: Vec::new(),
            earned: 0,
            free_at: Duration::ZERO,
            cycle: 0,
            outer: 0,
            wants: Vec::new(),
            peers,
            step: 0,
            turn: None,
            goals: (Vec::new(), Vec::new()),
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
        let mut wake = self.replay;
        if let Some(turn) = self.turn {
            wake = sooner(wake, turn);
        }
        for w in 0..self.wants.len() {
            if let Some(due) = self.wants[w].due {
                wake = sooner(wake, due);
            }
        }
        for i in 0..self.waiting.len() {
            wake = sooner(wake, self.waiting[i].ready.max(self.free_at));
        }
        wake
    }

    /// The bytes of certificates, votes and peers' announcements that are held.
    pub fn stored(&self) -> usize {
        let mut sum = 0usize;
        for k in 0..self.kept.len() {
            sum = sum.saturating_add(self.kept[k].held);
        }
        for i in 0..self.peers.len() {
            for k in 0..self.peers[i].votes.len() {
                sum = sum.saturating_add(self.peers[i].votes[k].message.len());
            }
        }
        for w in 0..self.wants.len() {
            for k in 0..self.wants[w].offers.len() {
                let offer = &self.wants[w].offers[k];
                sum = sum.saturating_add(offer.subject.len()).saturating_add(offer.frame.len());
            }
        }
        sum
    }

    fn faults(&self) -> usize {
        (self.n - 1) / 3
    }

    fn share(&self) -> Option<u64> {
        Some(u64::from(self.settings.share?.get()))
    }

    fn holds(&self, slot: &Slot) -> bool {
        slot.view <= self.finalized.unwrap_or(0) || self.held.contains(slot)
    }

    /// The place of `slot` among the wanted.
    fn wanted(&self, slot: Slot) -> Option<usize> {
        let w = self.place(slot);
        (w < self.wants.len() && self.wants[w].slot == slot).then_some(w)
    }

    /// The number of wanted slots below `slot`, by halving.
    fn place(&self, slot: Slot) -> usize {
        let (mut low, mut high) = (0, self.wants.len());
        while low < high {
            let middle = low + (high - low) / 2;
            if self.wants[middle].slot.below(&slot) {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        low
    }

    /// Makes room for the state of `peer`.
    fn admit(&mut self, peer: Peer) {
        while self.peers.len() <= peer as usize {
            self.peers.push(PeerState::new());
        }
    }

    /// Marks a peer with a step of the counter.
    fn mark(&mut self, peer: Peer, step: u64) {
        self.peers[peer as usize].failed = step;
    }

    /// A fresh salt and a fresh toss. They would repeat after 2^64 draws under one seed.
    fn draw(&mut self) -> (Bytes, u64) {
        bump(&mut self.step);
        let draw = H::of(&[DRAW, &self.seed, &self.step.to_be_bytes()]);
        let mut toss = [0; 8];
        toss.copy_from_slice(&draw[SALT..SALT + 8]);
        (Bytes::copy_from_slice(&draw[..SALT]), u64::from_be_bytes(toss))
    }

    /// Rule 1. Our engine sends `message` to all. If this returns false, the caller sends it as it is.
    pub fn broadcast(&mut self, now: Duration, message: Bytes) -> bool {
        let Some(subject) = wire::read_subject(&message, self.payload) else { return false };
        if subject.epoch != self.epoch {
            return false;
        }
        if self.passed(subject.slot) {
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
        match self.recall(now, subject, message, heard) {
            Some(kept) => {
                self.announce(now, kept);
                true
            }
            None => {
                bump(&mut self.counts.whole);
                false
            }
        }
    }

    /// The finalization that we have announced serves all who lack a lower slot.
    fn passed(&self, slot: Slot) -> bool {
        match self.finalized {
            Some(top) => top > slot.view || (top == slot.view && slot.kind != Kind::Finalize),
            None => false,
        }
    }

    /// Rule 9. Clears the mark of one holder whose answer is the certificate that our engine now sends.
    fn thank(&mut self, slot: Slot, message: &[u8]) {
        let Some(w) = self.wanted(slot) else { return };
        if !self.wants[w].offers.iter().any(|offer| offer.answer.is_some()) {
            return;
        }
        let sent = Some(message_digest::<H>(message));
        if let Some(k) = self.wants[w].offers.iter().position(|offer| offer.answer == sent) {
            self.mark(self.wants[w].offers[k].peer, 0);
        }
    }

    /// Notes that the engine holds `slot`, forgets what this makes useless, and returns who had announced it.
    fn mark_held(&mut self, slot: Slot) -> Vec<Peer> {
        let heard = match self.wanted(slot) {
            Some(w) => self.wants[w].announcers(),
            None => Vec::new(),
        };
        let higher = match self.finalized {
            Some(view) => view < slot.view,
            None => true,
        };
        if slot.kind == Kind::Finalize && higher {
            self.finalized = Some(slot.view);
            self.held.retain(|other| other.view > slot.view);
        } else if !self.holds(&slot) {
            add_slot(&mut self.held, slot);
            if self.held.len() > HELD {
                self.held.remove(0);
            }
        }
        self.wants.retain(|want| !slot.covers(&want.slot));
        for i in 0..self.peers.len() {
            self.peers[i].forget(slot);
        }
        heard
    }

    /// Takes the certificate out of the store if it is a repeat. A new one displaces what was kept for its slot.
    fn recall(&mut self, now: Duration, subject: Subject, message: Bytes, heard: Vec<Peer>) -> Option<Kept> {
        if let Some(k) = self.kept.iter().position(|kept| kept.slot == subject.slot)
            && self.kept[k].message == message
        {
            let mut kept = self.kept.remove(k);
            kept.repeated = true;
            return Some(kept);
        }
        let kept = self.cut(now, subject, message, heard)?;
        self.kept.retain(|other| other.slot != kept.slot && other.digest != kept.digest);
        Some(kept)
    }

    /// The body in the order of frame and parts, and whether it is a copy, if the layout can restore it.
    fn arrange(&self, message: &Bytes, at: usize) -> Option<(Bytes, bool)> {
        let (body, copied) = match other(&message[at..], self.layout.arrange(self.n, &message[at..])?) {
            Some(arranged) => (Bytes::from(arranged), true),
            None => (message.slice(at..), false),
        };
        let restores = match self.layout.restore(self.n, &body)? {
            Cow::Borrowed(restored) => *restored == message[at..],
            Cow::Owned(restored) => restored[..] == message[at..],
        };
        restores.then_some((body, copied))
    }

    /// The layout's shape of a frame, if it keeps head and tail within the frame and names 1 to n + 1 parts of
    /// fewer than 2^32 bytes. So an ask stays short, and no sum of lengths overflows.
    fn shape(&self, frame: &[u8]) -> Option<Shape> {
        let shape = self.layout.shape(self.n, frame)?;
        let fits = !shape.signers.is_empty() && shape.head <= frame.len() && shape.tail <= frame.len();
        let bounded = shape.signers.len() <= self.n + 1 && shape.part <= LONGEST;
        (fits && bounded).then_some(shape)
    }

    /// Cuts a certificate into frame and parts.
    fn cut(&self, now: Duration, subject: Subject, message: Bytes, heard: Vec<Peer>) -> Option<Kept> {
        let (body, copied) = self.arrange(&message, subject.len)?;
        let frame = Bytes::from(self.layout.frame(self.n, &body)?);
        let shape = self.shape(&frame)?;
        let end = shape.head + shape.signers.len() * shape.part;
        let rebuilds = body.len() == end + shape.tail
            && body[..shape.head] == frame[..shape.head]
            && body[end..] == frame[frame.len() - shape.tail..];
        if !rebuilds {
            return None;
        }
        let parts = body.slice(shape.head..end);
        let (digests, all) = digests::<H>(&parts, shape.signers.len(), shape.part);
        let digest = Bytes::from(list_digest::<H>(&message[..subject.len], &frame, &all));
        let announce =
            Message::Announce { subject: message.slice(..subject.len), frame, digest: digest.clone() }
                .encode();
        Some(Kept {
            slot: subject.slot,
            digest,
            parts,
            part: shape.part,
            held: message.len() + if copied { body.len() } else { 0 },
            message,
            digests,
            announce,
            first: now,
            at: now,
            taken: Vec::new(),
            repeated: false,
            heard,
        })
    }

    /// Rule 1. Announces a certificate and keeps it as the newest.
    fn announce(&mut self, now: Duration, mut kept: Kept) {
        kept.at = now;
        kept.taken = Vec::new();
        let share = self.share().unwrap_or(0);
        self.earned = self.earned.saturating_add(share.saturating_mul(kept.length()));
        self.actions.push(Action::Broadcast(kept.announce.clone()));
        bump(&mut self.counts.announced);
        self.kept.push(kept);
        self.expire(now);
    }

    /// Whether the oldest certificate is to go.
    fn stale(&self, now: Duration) -> bool {
        let len = self.kept.len();
        len > self.settings.keep_most
            || (len > self.settings.keep_least && self.kept[0].at.saturating_add(self.settings.keep) < now)
    }

    fn expire(&mut self, now: Duration) {
        while self.stale(now) {
            self.kept.remove(0);
        }
    }

    /// Rule 2. A vote passes on the vote channel, from a peer or from our own engine.
    pub fn vote(&mut self, now: Duration, sender: Peer, vote: &[u8]) {
        if (sender as usize) < self.n {
            self.peers[sender as usize].heard = now.saturating_add(self.settings.timeout);
        }
        self.read_vote(now, sender, vote);
    }

    fn read_vote(&mut self, now: Duration, sender: Peer, vote: &[u8]) {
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
        if self.holds(&subject.slot) || self.peers[sender as usize].voted(&vote[..subject.len]).is_some() {
            return;
        }
        let message = Bytes::copy_from_slice(vote);
        let Some(part) = self.layout.part(&message[at..]) else { return };
        let vote = Vote {
            slot: subject.slot,
            subject: message.slice(..subject.len),
            part: ext::within(&message, part),
            digest: None,
            early: self.reached == 0 || subject.slot.view > self.reached.saturating_add(1),
            pinned: Duration::ZERO,
            message,
        };
        self.remember(now, sender, vote);
    }

    /// Rule 2. The oldest vote that is not pinned gives way.
    fn remember(&mut self, now: Duration, sender: Peer, vote: Vote) {
        let votes = &mut self.peers[sender as usize].votes;
        votes.push(vote);
        if votes.len() > self.settings.votes
            && let Some(oldest) = votes.iter().position(|vote| vote.pinned <= now)
        {
            votes.remove(oldest);
        }
    }

    /// Rule 10. The engine has voted in `view`, or has left it.
    fn reach(&mut self, now: Duration, view: u64) {
        if view > self.reached {
            self.reached = view;
            let early = self.settings.replay && self.peers.iter().any(|peer| peer.early(view));
            if early && self.replay.is_none() {
                self.replay = Some(now.saturating_add(SLACK));
                self.owed = view;
            }
        }
    }

    /// Rule 10. Gives the engine the early votes for the views that it has now come to.
    fn replay(&mut self) {
        self.replay = None;
        for i in 0..self.peers.len() {
            if !self.peers[i].blocked {
                self.replay_of(i);
            }
        }
    }

    fn replay_of(&mut self, i: usize) {
        for k in 0..self.peers[i].votes.len() {
            let view = self.peers[i].votes[k].slot.view;
            if self.peers[i].votes[k].early && self.owed <= view && view <= self.reached.saturating_add(1) {
                self.peers[i].votes[k].early = false;
                bump(&mut self.counts.replayed);
                self.actions.push(Action::Replay(i as Peer, self.peers[i].votes[k].message.clone()));
            }
        }
    }

    /// Rule 10. A replayed vote found no room on its way to the engine, so it is given again.
    pub fn unplayed(&mut self, now: Duration, signer: Peer, message: &Bytes) {
        let i = signer as usize;
        if i < self.peers.len()
            && let Some(k) = self.peers[i].votes.iter().position(|vote| vote.message == *message)
        {
            self.peers[i].votes[k].early = true;
            self.counts.replayed = self.counts.replayed.saturating_sub(1);
            if self.replay.is_none() {
                self.replay = Some(now.saturating_add(SLACK));
            }
        }
    }

    /// A message arrives on the certificate channel.
    pub fn receive(&mut self, now: Duration, sender: Peer, bytes: Bytes) {
        if !wire::is_relay(&bytes) {
            self.deliver(now, sender, bytes);
            return;
        }
        self.admit(sender);
        if self.peers[sender as usize].blocked || Some(sender) == self.me {
            return;
        }
        let well_formed = match Message::decode(&bytes, H::SIZE, self.payload) {
            Some(Message::Announce { subject, frame, digest }) => {
                let ours = self.ours(&subject);
                let fits = self.announced(now, sender, subject, frame, digest);
                if fits && (sender as usize) < self.n && ours {
                    self.heed(now, sender);
                }
                fits
            }
            Some(Message::Ask { digest, salt, held }) => self.asked(now, sender, digest, &salt, &held),
            Some(Message::Fill { digest, parts }) => self.filled(now, sender, &digest, &parts),
            Some(Message::Refuse { digest }) => self.failed(now, sender, &digest),
            None => false,
        };
        if !well_formed {
            bump(&mut self.counts.malformed);
        }
    }

    /// Whether the subject is of our epoch.
    fn ours(&self, subject: &[u8]) -> bool {
        match wire::read_subject(subject, self.payload) {
            Some(read) => read.epoch == self.epoch,
            None => false,
        }
    }

    /// Rules 11 and 12. An announcement sets a turn, and it shows its sender to an engine that has not heard of it.
    fn heed(&mut self, now: Duration, sender: Peer) {
        let later = now.saturating_add(self.settings.timeout);
        if self.turn.is_none() && !self.wants.is_empty() {
            self.turn = Some(later);
        }
        if self.peers[sender as usize].heard <= now && !self.kept.is_empty() {
            self.peers[sender as usize].heard = later;
            let newest = self.kept[self.kept.len() - 1].message.clone();
            self.actions.push(Action::Deliver(sender, newest));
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
        let Some(shape) = self.shape(&frame) else { return false };
        if read.epoch != self.epoch || sender as usize >= self.n {
            return true;
        }
        let slot = read.slot;
        self.peers[sender as usize].since = self.peers[sender as usize].since.saturating_add(1);
        self.waiting.retain(|waiting| waiting.peer != sender || !slot.covers(&waiting.slot));
        self.drained(now);
        if let Some(k) = self.kept.iter().position(|kept| kept.slot == slot) {
            add(&mut self.kept[k].heard, sender);
        }
        if self.holds(&slot) {
            return true;
        }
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
        let w = self.want(slot);
        self.wants[w].hear(offer, now.saturating_add(self.settings.grace));
        add_slot(&mut self.peers[sender as usize].announced, slot);
        self.trim(sender);
        true
    }

    /// The place of `slot` among the wanted, which it joins if it is new.
    fn want(&mut self, slot: Slot) -> usize {
        if let Some(w) = self.wanted(slot) {
            return w;
        }
        let w = self.place(slot);
        put(&mut self.wants, w, Want::new(slot));
        w
    }

    /// Whether the rounds for `slot` wait for `peer`, or for the engine to take up what it gave.
    fn awaited(&self, peer: Peer, slot: Slot) -> bool {
        match self.wanted(slot) {
            Some(w) => {
                self.wants[w].offers.iter().any(|offer| offer.peer == peer && offer.running)
                    || self.wants[w].given.iter().any(|given| given.0 == peer)
            }
            None => false,
        }
    }

    /// Rule 3. Offers below the highest give way, but one for which the rounds wait stays while there is room.
    fn trim(&mut self, peer: Peer) {
        let spare = self.peers[peer as usize].announced.len().saturating_sub(self.settings.announced);
        let (mut asked, mut idle) = (Vec::new(), Vec::new());
        for k in 0..spare {
            let slot = self.peers[peer as usize].announced[k];
            if self.awaited(peer, slot) {
                asked.push(slot);
            } else {
                idle.push(slot);
            }
        }
        for k in 0..idle.len() {
            self.withdraw(peer, idle[k]);
        }
        for k in 0..asked.len().saturating_sub(self.settings.announced) {
            self.withdraw(peer, asked[k]);
        }
    }

    /// Drops the offer of `peer` for `slot`. If it was the last, the senders for which the rounds wait are marked.
    fn withdraw(&mut self, peer: Peer, slot: Slot) {
        self.peers[peer as usize].announced.retain(|other| *other != slot);
        if let Some(w) = self.wanted(slot) {
            self.wants[w].offers.retain(|offer| offer.peer != peer);
            if self.wants[w].offers.is_empty() {
                let given = self.wants.remove(w).given;
                for j in 0..given.len() {
                    self.mark(given[j].0, self.step.max(1));
                }
            }
        }
    }

    /// Rule 6. A peer asks for a certificate that we announced.
    fn asked(&mut self, now: Duration, sender: Peer, digest: Bytes, salt: &[u8], held: &[u8]) -> bool {
        let Some(k) = self.kept.iter().position(|kept| kept.digest == digest) else {
            self.refuse(sender, digest);
            return true;
        };
        let len = self.kept[k].digests.len();
        let Some(bits) = wire::read_bits(held, len) else { return false };
        let prints = &held[len.div_ceil(8)..];
        if prints.len() != ones(&bits) * PRINT {
            return false;
        }
        if !add(&mut self.kept[k].taken, sender) {
            if !self.waiting.iter().any(|waiting| waiting.peer == sender && waiting.digest == digest) {
                self.refuse(sender, digest);
            }
            return true;
        }
        let missing = missing::<H>(&self.kept[k].digests, salt, &bits, prints);
        let ready = now.max(self.kept[k].first.saturating_add(self.settings.hold));
        let slot = self.kept[k].slot;
        let toss = self.draw().1;
        self.waiting.push(Waiting { peer: sender, slot, digest, missing, ready, toss });
        if self.waiting.iter().filter(|waiting| waiting.peer == sender).count() > self.settings.waiting
            && let Some(lowest) = self.lowest(sender)
        {
            self.turn_away(now, lowest);
        }
        true
    }

    /// Refuses the waiting ask `i`.
    fn turn_away(&mut self, now: Duration, i: usize) {
        let Waiting { peer, digest, .. } = self.waiting.remove(i);
        self.drained(now);
        self.refuse(peer, digest);
    }

    /// The waiting ask of `peer` that gives way: the first for the lowest slot. The oldest ask stays if there is
    /// another, so that newer asks cannot push each one out before its answer is due.
    fn lowest(&self, peer: Peer) -> Option<usize> {
        let (mut oldest, mut best): (Option<usize>, Option<usize>) = (None, None);
        for i in 0..self.waiting.len() {
            let lower = match best {
                Some(j) => self.waiting[i].slot.below(&self.waiting[j].slot),
                None => true,
            };
            if self.waiting[i].peer == peer {
                if oldest.is_none() {
                    oldest = Some(i);
                } else if lower {
                    best = Some(i);
                }
            }
        }
        if best.is_some() { best } else { oldest }
    }

    fn refuse(&mut self, peer: Peer, digest: Bytes) {
        self.actions.push(Action::Send(peer, Message::Refuse { digest }.encode()));
        bump(&mut self.counts.refused);
    }

    /// Ends the cycle if no ask of a validator is due, so that no peer saves its place for a later one.
    fn drained(&mut self, now: Duration) {
        let n = self.n;
        if !self.waiting.iter().any(|waiting| waiting.ready <= now && (waiting.peer as usize) < n) {
            bump(&mut self.cycle);
        }
    }

    /// Rule 7. Answers the asks that are due, validators first and each peer once in a cycle, at the pace and
    /// for their price.
    fn serve(&mut self, now: Duration) {
        while let Some(next) = self.next(now) {
            self.answer(now, next);
        }
    }

    /// The cycle in which `peer` is answered next.
    fn cycle_of(&self, peer: Peer) -> u64 {
        let running = if (peer as usize) < self.n { self.cycle } else { self.outer };
        self.peers[peer as usize].cycle.max(running)
    }

    /// Whether ask `i` goes before ask `j`.
    fn ahead(&self, i: usize, j: usize) -> bool {
        let (a, b) = (&self.waiting[i], &self.waiting[j]);
        let turn = [u64::from(a.peer as usize >= self.n), self.cycle_of(a.peer), a.toss];
        turn < [u64::from(b.peer as usize >= self.n), self.cycle_of(b.peer), b.toss]
    }

    /// The ask that is answered now. Of the asks of one peer the oldest goes first, so that none waits behind
    /// later ones, and it alone draws. If it is withdrawn (rules 3, 6) or refused, the next ask draws in the
    /// same cycle.
    fn next(&self, now: Duration) -> Option<usize> {
        if now < self.free_at {
            return None;
        }
        let mut seen = vec![false; self.peers.len()];
        let mut best: Option<usize> = None;
        for i in 0..self.waiting.len() {
            let peer = self.waiting[i].peer as usize;
            if self.waiting[i].ready <= now && !seen[peer] {
                seen[peer] = true;
                let first = match best {
                    Some(j) => self.ahead(i, j),
                    None => true,
                };
                if first {
                    best = Some(i);
                }
            }
        }
        best
    }

    fn answer(&mut self, now: Duration, next: usize) {
        let Waiting { peer, digest, missing, toss, .. } = self.waiting.remove(next);
        let cycle = self.cycle_of(peer);
        if (peer as usize) < self.n {
            self.cycle = cycle;
        } else {
            self.outer = cycle;
        }
        self.drained(now);
        let fits = |kept: &Kept| kept.digest == digest && kept.digests.len() == missing.len();
        let Some(k) = self.kept.iter().position(fits) else {
            self.refuse(peer, digest);
            return;
        };
        if !self.charge(k, peer, ones(&missing), toss) {
            self.refuse(peer, digest);
            return;
        }
        let fill = Message::Fill { digest, parts: Bytes::from(self.kept[k].fill(&missing)) }.encode();
        if let Some(rate) = self.settings.rate {
            let gap = Duration::from_nanos((fill.len() as u64).saturating_mul(1_000_000_000) / rate.get());
            self.free_at = self.free_at.max(now.saturating_sub(SLACK)).saturating_add(gap);
        }
        bump(&mut self.counts.filled);
        self.counts.filled_bytes = self.counts.filled_bytes.saturating_add(fill.len() as u64);
        self.peers[peer as usize].cycle = cycle.saturating_add(1);
        self.actions.push(Action::Send(peer, fill));
    }

    /// Rule 7. Takes the price of `count` parts from the credit of `peer`, and tells whether they are sent.
    fn charge(&mut self, k: usize, peer: Peer, count: usize, toss: u64) -> bool {
        let (kept, i) = (&self.kept[k], peer as usize);
        let bytes = (count * kept.part) as u64;
        // At least `price` other honest validators hold this slot, and the asker can turn to each of them.
        let others = kept.heard.len() - usize::from(kept.heard.contains(&peer));
        let price = others.saturating_sub(self.faults()) as u64;
        let cap = kept.length() * (self.n - 1 - self.faults()) as u64;
        let credit = self.peers[i].credit.saturating_add(self.earned - self.peers[i].mark).min(cap);
        self.peers[i].credit = credit;
        self.peers[i].mark = self.earned;
        let Some(share) = self.share() else { return true };
        match credit.checked_sub(bytes * price) {
            Some(rest) => {
                self.peers[i].credit = rest;
                true
            }
            // While the chain stands credit grows slowly, so a few holders answer by lot.
            None => self.kept[k].repeated && toss % price < share,
        }
    }

    /// The vote of `signer` on `subject` that we hold, with its digest.
    fn part(&mut self, subject: &[u8], signer: u32) -> Option<(Bytes, Digest)> {
        let i = signer as usize;
        if i >= self.peers.len() {
            return None;
        }
        let k = self.peers[i].voted(subject)?;
        let vote = &mut self.peers[i].votes[k];
        let digest = match &vote.digest {
            Some(digest) => digest.clone(),
            None => part_digest::<H>(&vote.part),
        };
        vote.digest = Some(digest.clone());
        Some((vote.part.clone(), digest))
    }

    /// The parts of an offer that we hold, in their order.
    fn parts(&mut self, offer: &Offer) -> Vec<(Bytes, Digest)> {
        let mut parts = Vec::new();
        for j in 0..offer.shape.signers.len() {
            if let Some(part) = self.part(&offer.subject, offer.shape.signers[j]) {
                parts.push(part);
            }
        }
        parts
    }

    /// Whether we hold this vote and may keep it for an ask. Half of a signer's places stay free.
    fn can_pin(&self, now: Duration, subject: &[u8], signer: u32) -> bool {
        let Some(peer) = self.peers.get(signer as usize) else { return false };
        let room = 2 * peer.votes.iter().filter(|vote| vote.pinned > now).count() < self.settings.votes;
        peer.votes.iter().any(|vote| same(&vote.subject, subject) && (room || vote.pinned > now))
    }

    /// Keeps a vote until the answer to an ask can have come.
    fn pin(&mut self, now: Duration, subject: &[u8], signer: u32) -> bool {
        let pins = self.can_pin(now, subject, signer);
        if pins && let Some(k) = self.peers[signer as usize].voted(subject) {
            self.peers[signer as usize].votes[k].pinned = now.saturating_add(self.settings.keep);
        }
        pins
    }

    /// The places of the slot and the offer of the unanswered ask to `peer` for `digest`.
    fn open_ask(&self, peer: Peer, digest: &[u8]) -> Option<(usize, usize)> {
        let announced = &self.peers.get(peer as usize)?.announced;
        let mut found = None;
        for j in 0..announced.len() {
            if found.is_none() {
                found = self.open_in(announced[j], peer, digest);
            }
        }
        found
    }

    fn open_in(&self, slot: Slot, peer: Peer, digest: &[u8]) -> Option<(usize, usize)> {
        let w = self.wanted(slot)?;
        let open = |offer: &Offer| offer.peer == peer && offer.open.is_some() && same(&offer.digest, digest);
        Some((w, self.wants[w].offers.iter().position(open)?))
    }

    /// Rule 8. A holder answers.
    fn filled(&mut self, now: Duration, sender: Peer, digest: &[u8], sent: &Bytes) -> bool {
        let Some((w, k)) = self.open_ask(sender, digest) else { return true };
        let offer = &self.wants[w].offers[k];
        let (subject, signers, len) = (offer.subject.clone(), offer.shape.signers.clone(), offer.shape.part);
        let bits = match wire::read_bits(sent, signers.len()) {
            Some(bits) if sent.len() == signers.len().div_ceil(8) + ones(&bits) * len => bits,
            _ => {
                self.failed(now, sender, digest);
                return false;
            }
        };
        let Some(parts) = self.gather(&subject, &signers, len, &bits, sent) else {
            return self.failed(now, sender, digest);
        };
        let Some(message) = join::<L, H>(&self.layout, self.n, &self.wants[w].offers[k], &parts) else {
            self.failed(now, sender, digest);
            return false;
        };
        let offer = &mut self.wants[w].offers[k];
        (offer.open, offer.running, offer.answer) = (None, false, Some(message_digest::<H>(&message)));
        bump(&mut self.counts.pulled);
        self.deliver(now, sender, message);
        true
    }

    /// The parts that were sent, and our votes for the rest, if we hold them all.
    fn gather(
        &mut self,
        subject: &[u8],
        signers: &[u32],
        len: usize,
        bits: &[bool],
        sent: &Bytes,
    ) -> Option<Vec<(Bytes, Digest)>> {
        let mut parts = Vec::with_capacity(signers.len());
        let (mut at, mut whole) = (signers.len().div_ceil(8), true);
        for j in 0..signers.len() {
            if whole && bits[j] {
                let part = sent.slice(at..at + len);
                at += len;
                let digest = part_digest::<H>(&part);
                parts.push((part, digest));
            } else if whole {
                match self.part(subject, signers[j]) {
                    Some(part) => parts.push(part),
                    None => whole = false,
                }
            }
        }
        whole.then_some(parts)
    }

    /// Rule 8. A running ask fails: a round is due unless we await the engine or an ask of the newest round.
    fn failed(&mut self, now: Duration, sender: Peer, digest: &[u8]) -> bool {
        let Some((w, k)) = self.open_ask(sender, digest) else { return true };
        let running = self.wants[w].offers[k].running;
        self.wants[w].offers[k].open = None;
        self.wants[w].offers[k].running = false;
        if running {
            self.mark(sender, self.step);
            let began = self.wants[w].began;
            let open = self.wants[w].offers.iter().any(|offer| offer.open_since(began));
            if self.wants[w].given.is_empty() && !open {
                self.wants[w].due = Some(now);
            }
        }
        true
    }

    /// Rule 9. Gives the engine a certificate, and stops asking for its slot for a while.
    fn deliver(&mut self, now: Duration, sender: Peer, message: Bytes) {
        self.admit(sender);
        if let Some(subject) = wire::read_subject(&message, self.payload)
            && subject.epoch == self.epoch
            && !self.peers[sender as usize].blocked
            && (sender as usize) < self.n
            && let Some(w) = self.wanted(subject.slot)
        {
            let until = now.saturating_add(self.settings.timeout);
            if add(&mut self.wants[w].gave, sender) {
                self.wants[w].given.push((sender, until));
                self.wants[w].due = Some(until);
            } else {
                self.mark(sender, self.step.max(1));
            }
        }
        self.actions.push(Action::Deliver(sender, message));
    }

    /// Rule 9. The engine blocks or unblocks a peer. What a blocked peer gave may have been false.
    pub fn block(&mut self, now: Duration, peer: Peer, blocked: bool) {
        self.admit(peer);
        self.peers[peer as usize].blocked = blocked;
        if !blocked {
            return;
        }
        self.peers[peer as usize].votes.retain(|vote| vote.pinned > now);
        self.waiting.retain(|waiting| waiting.peer != peer);
        self.drained(now);
        for w in 0..self.wants.len() {
            self.wants[w].blocked(now, peer);
        }
    }

    /// Time passes.
    pub fn tick(&mut self, now: Duration) {
        if !self.due(now).is_empty() {
            self.mark_late(now);
        }
        let parked = self.park_due(now);
        let due = self.due(now);
        for j in 0..due.len() {
            self.pursue(now, due[j]);
        }
        for j in 0..parked.len() {
            if self.better(now, parked[j]).is_none() {
                self.pursue(now, parked[j]);
            }
        }
        if let Some(at) = self.turn
            && at <= now
        {
            self.take_turn(now);
        }
        if let Some(at) = self.replay
            && at <= now
        {
            self.replay();
        }
        self.expire(now);
        self.serve(now);
    }

    /// Rule 11. One ask among the slots above all held ones, and one among the finalizations.
    fn take_turn(&mut self, now: Duration) {
        let high = self.half_turn(now, false);
        let closing = self.half_turn(now, true);
        let more = high.fresh || closing.fresh;
        self.goals = (high.met, closing.met);
        self.turn = if more { Some(now.saturating_add(self.settings.timeout)) } else { None };
    }

    fn half_turn(&mut self, now: Duration, second: bool) -> Turn {
        let turn = self.scan(second);
        if let Some((_, w, k)) = turn.first {
            self.ask_in_turn(now, second, w, k);
        }
        turn
    }

    /// Whether the slot lies above all held ones.
    fn above(&self, slot: &Slot) -> bool {
        self.held.is_empty() || self.held[self.held.len() - 1].below(slot)
    }

    /// Whether the engine has not reached the slot that `peer` offered at the last turn.
    fn short(&self, second: bool, peer: Peer) -> bool {
        match noted(if second { &self.goals.1 } else { &self.goals.0 }, peer) {
            Some(goal) => !self.holds(&goal) && (second || self.above(&goal)),
            None => false,
        }
    }

    fn scan(&self, second: bool) -> Turn {
        let (mut turn, mut covered) = (Turn { fresh: false, met: Vec::new(), first: None }, false);
        for j in 0..self.wants.len() {
            let w = self.wants.len() - 1 - j;
            let (given, closes) =
                (!self.wants[w].given.is_empty(), self.wants[w].slot.kind == Kind::Finalize);
            covered = covered || (given && closes);
            let inside = if second { closes } else { self.above(&self.wants[w].slot) };
            if inside {
                self.scan_slot(second, w, given || covered, &mut turn);
            }
        }
        turn
    }

    /// Notes the slot as the goal of each validator that is met first here. It is left out, and keeps its place, if
    /// the slot `waits` for the engine or its last goal is reached.
    fn scan_slot(&self, second: bool, w: usize, waits: bool, turn: &mut Turn) {
        for k in 0..self.wants[w].offers.len() {
            let offer = &self.wants[w].offers[k];
            let peer = &self.peers[offer.peer as usize];
            if offer.fresh && !peer.blocked {
                turn.fresh = true;
                if !offer.running && noted(&turn.met, offer.peer).is_none() {
                    turn.met.push((offer.peer, self.wants[w].slot));
                    if !waits && self.short(second, offer.peer) {
                        turn.meet(if second { peer.turned.1 } else { peer.turned.0 }, w, k);
                    }
                }
            }
        }
    }

    /// Rule 11. The search of the slot keeps its reach, and a round that is set keeps its time until an answer comes.
    fn ask_in_turn(&mut self, now: Duration, second: bool, w: usize, k: usize) {
        let (salt, _) = self.draw();
        let slot = self.wants[w].slot;
        let mut want = std::mem::replace(&mut self.wants[w], Want::new(slot));
        let (peer, reach, asked) = (want.offers[k].peer as usize, want.reach, want.asked.clone());
        self.ask(now, &mut want, k, &salt);
        (want.reach, want.asked) = (reach, asked);
        if want.due.is_none() {
            want.due = Some(now.saturating_add(self.settings.timeout));
        }
        self.wants[w] = want;
        let (turned, step) = (self.peers[peer].turned, self.step);
        self.peers[peer].turned = if second { (turned.0, step) } else { (step, turned.1) };
    }

    /// Whether an honest validator surely stands behind an offer that is fresh, or asked and still awaited.
    fn real(&self, now: Duration, want: &Want) -> bool {
        let keep = self.settings.keep;
        want.offers.iter().filter(|offer| offer.live(now, keep)).count() > self.faults()
    }

    /// Rule 4. The highest finalization that makes slot `w` needless, and that is with the engine or surely
    /// on its way.
    fn better(&self, now: Duration, w: usize) -> Option<usize> {
        let (slot, mut best) = (self.wants[w].slot, None);
        for other in w + 1..self.wants.len() {
            let want = &self.wants[other];
            if want.slot.covers(&slot) && (!want.given.is_empty() || self.real(now, want)) {
                best = Some(other);
            }
        }
        best
    }

    /// The places of the slots whose round is due.
    fn due(&self, now: Duration) -> Vec<usize> {
        let mut due = Vec::new();
        for w in 0..self.wants.len() {
            if self.wants[w].is_due(now) {
                due.push(w);
            }
        }
        due
    }

    /// Rule 5. Marks the holders that have left an ask unanswered for a timeout.
    fn mark_late(&mut self, now: Duration) {
        for w in 0..self.wants.len() {
            for k in 0..self.wants[w].offers.len() {
                if self.wants[w].offers[k].late(now, self.settings.timeout) {
                    self.wants[w].offers[k].running = false;
                    self.mark(self.wants[w].offers[k].peer, self.step);
                }
            }
        }
    }

    /// Ends the running round of slot `w`.
    fn close(&mut self, now: Duration, w: usize) {
        let given = std::mem::take(&mut self.wants[w].given);
        if !given.is_empty() {
            // The engine has neither taken up nor refused what it was given, so there is no cause to hurry.
            self.wants[w].reach = 0;
            self.wants[w].asked = Vec::new();
        }
        for j in 0..given.len() {
            self.mark(given[j].0, self.step.max(1));
        }
        self.wants[w].due = Some(now.saturating_add(self.settings.timeout));
    }

    /// Rule 4. The slots that were due and now wait.
    fn park_due(&mut self, now: Duration) -> Vec<usize> {
        let (due, mut parked) = (self.due(now), Vec::new());
        for j in 0..due.len() {
            if self.park(now, due[j]) {
                parked.push(due[j]);
            }
        }
        parked
    }

    /// Rule 4. Lets slot `w` wait for a better certificate. Cheaters alone can run up the reach of a slot
    /// that may be false, so such a slot hands it on to no other, and keeps to its own course.
    fn park(&mut self, now: Duration, w: usize) -> bool {
        let Some(other) = self.better(now, w) else { return false };
        let (real, reach) = (self.real(now, &self.wants[w]), self.wants[w].reach);
        // A wait for the engine that has timed out sets the reach to zero (rule 9).
        let handed = if self.wants[w].given.is_empty() { reach } else { 0 };
        if self.wants[other].given.is_empty() {
            if !real && reach > 0 {
                return false;
            }
            if real && self.wants[other].reach <= handed {
                self.wants[other].reach = handed;
                self.wants[other].due = Some(now);
            }
        }
        let reach = self.wants[other].reach;
        self.close(now, w);
        self.wants[w].parked = Some(reach);
        true
    }

    /// Rule 5. One round for a slot that the engine lacks.
    fn pursue(&mut self, now: Duration, w: usize) {
        self.close(now, w);
        let (salt, secret) = self.draw();
        // The slot is taken out for the round, so that only other slots count as waiting.
        let slot = self.wants[w].slot;
        let mut want = std::mem::replace(&mut self.wants[w], Want::new(slot));
        want.reach = want.reach.max(want.parked.unwrap_or(0));
        want.parked = None;
        want.began = now;
        let survey = self.survey(&want, secret);
        self.give_again(&mut want, &survey.again);
        match survey.rebuilt {
            Some((k, message)) => self.give(now, w, want, k, message),
            None => self.search(now, w, want, &survey.order, &salt),
        }
    }

    /// Rules 5 and 9. The remembered votes give the certificate of offer `k`.
    fn give(&mut self, now: Duration, w: usize, mut want: Want, k: usize, message: Bytes) {
        let peer = want.offers[k].peer;
        want.offers[k].fresh = false;
        self.wants[w] = want;
        bump(&mut self.counts.rebuilt);
        self.deliver(now, peer, message);
    }

    /// Rule 5. The search goes on, or ends if no offer is fresh and no ask is running.
    fn search(&mut self, now: Duration, w: usize, mut want: Want, order: &[Rank], salt: &Bytes) {
        if order.is_empty() {
            want.rest();
        }
        self.round(now, &mut want, order, salt);
        self.wants[w] = want;
    }

    /// Rule 9. Each sender is waited for once, so a second certificate from it stops no round.
    fn give_again(&mut self, want: &mut Want, again: &[(usize, Bytes)]) {
        for j in 0..again.len() {
            let k = again[j].0;
            let peer = want.offers[k].peer;
            want.offers[k].fresh = false;
            self.mark(peer, self.step);
            bump(&mut self.counts.rebuilt);
            self.actions.push(Action::Deliver(peer, again[j].1.clone()));
        }
    }

    /// The validators for which a round waits.
    fn busy(&self) -> Vec<bool> {
        let mut busy = vec![false; self.n];
        for w in 0..self.wants.len() {
            for k in 0..self.wants[w].offers.len() {
                if self.wants[w].offers[k].running {
                    busy[self.wants[w].offers[k].peer as usize] = true;
                }
            }
        }
        busy
    }

    /// Rule 5. Orders the fresh offers, and tries those whose votes we all hold.
    fn survey(&mut self, want: &Want, secret: u64) -> Survey {
        let busy = self.busy();
        let mut survey = Survey { order: Vec::new(), rebuilt: None, again: Vec::new() };
        for k in 0..want.offers.len() {
            let offer = &want.offers[k];
            if survey.rebuilt.is_none() && offer.fresh && !self.peers[offer.peer as usize].blocked {
                self.look(want, k, secret, busy[offer.peer as usize], &mut survey);
            }
        }
        survey
    }

    fn look(&mut self, want: &Want, k: usize, secret: u64, busy: bool, survey: &mut Survey) {
        let offer = &want.offers[k];
        let parts = self.parts(offer);
        let missing = offer.shape.signers.len() - parts.len();
        if missing == 0
            && let Some(message) = join::<L, H>(&self.layout, self.n, offer, &parts)
        {
            if want.gave.contains(&offer.peer) {
                survey.again.push((k, message));
            } else {
                survey.rebuilt = Some((k, message));
            }
        } else if !offer.running {
            let keys = self.keys(want, k, missing, secret, busy);
            let at = survey.order.iter().position(|other| keys < other.keys).unwrap_or(survey.order.len());
            put(&mut survey.order, at, Rank { keys, offer: k });
        }
    }

    /// Rule 5. The keys of offer `k`, of whose parts we lack `missing`.
    fn keys(&self, want: &Want, k: usize, missing: usize, secret: u64, busy: bool) -> Vec<u64> {
        let offer = &want.offers[k];
        let (peer, parts) = (&self.peers[offer.peer as usize], offer.shape.signers.len());
        let price = want.offers.len().saturating_sub(1 + self.faults());
        let owed = missing.max(self.faults()).min(parts);
        let drained = peer.since.saturating_mul(self.width()).saturating_mul(parts) < owed * price;
        let silent = peer.voted(&offer.subject).is_none();
        // A fraction and not a count, or an offer of one part would pass a list of which two are missing.
        let lacking = cost(missing, parts) as u64;
        let (marked, busy) = (u64::from(peer.failed > 0), u64::from(busy));
        let mut keys =
            [marked, busy, peer.failed, u64::from(drained), u64::from(silent), lacking, peer.asked].to_vec();
        widen(&mut keys, &order_toss::<H>(secret, offer.peer));
        keys
    }

    /// The certificates that one round may ask for.
    fn width(&self) -> usize {
        match self.settings.share {
            Some(share) => share.get() as usize,
            None => usize::MAX,
        }
    }

    /// Rule 5. Asks the first offers of the order.
    fn round(&mut self, now: Duration, want: &mut Want, order: &[Rank], salt: &Bytes) {
        let (least, mut gap, mut most) = (want.reach.saturating_add(1), 0, 0);
        let (mut count, mut more) = (0, true);
        while more && count < order.len() {
            let k = order[count].offer;
            let (parts, lacking) = (want.offers[k].shape.signers.len(), self.lacking(now, &want.offers[k]));
            // Cheaters may have given us other bytes for their votes, so an ask counts as f parts or more.
            // A round asks for no more than one announcement adds to our credit at each holder.
            most += cost(lacking.max(self.faults()), parts);
            let wide_enough = count >= least && 2 * gap > least.saturating_mul(WHOLE);
            more = !wide_enough && (count == 0 || most <= self.width().saturating_mul(WHOLE));
            if more {
                gap += cost(lacking, parts);
                self.ask(now, want, k, salt);
                count += 1;
            }
        }
    }

    /// The parts of an offer that an ask cannot claim.
    fn lacking(&self, now: Duration, offer: &Offer) -> usize {
        let signers = &offer.shape.signers;
        signers.len() - signers.iter().filter(|signer| self.can_pin(now, &offer.subject, **signer)).count()
    }

    /// The bitmap of the parts that we pin for an ask, then their prints.
    fn claim(&mut self, now: Duration, offer: &Offer, salt: &[u8]) -> Vec<u8> {
        let (mut claimed, mut prints) = (Vec::new(), Vec::new());
        for j in 0..offer.shape.signers.len() {
            let pinned = self.pin(now, &offer.subject, offer.shape.signers[j]);
            claimed.push(pinned);
            if pinned && let Some((_, digest)) = self.part(&offer.subject, offer.shape.signers[j]) {
                prints.extend_from_slice(&fingerprint::<H>(salt, &digest));
            }
        }
        let mut held = Vec::new();
        wire::write_bits(&mut held, &claimed);
        held.extend_from_slice(&prints);
        held
    }

    fn ask(&mut self, now: Duration, want: &mut Want, k: usize, salt: &Bytes) {
        let held = Bytes::from(self.claim(now, &want.offers[k], salt));
        let (peer, digest) = (want.offers[k].peer, want.offers[k].digest.clone());
        self.actions.push(Action::Send(peer, Message::Ask { digest, salt: salt.clone(), held }.encode()));
        bump(&mut self.counts.asked);
        let offer = &mut want.offers[k];
        (offer.fresh, offer.open, offer.running) = (false, Some(now), true);
        if add(&mut want.asked, peer) {
            want.reach = want.reach.saturating_add(1);
        }
        self.peers[peer as usize].since = 0;
        self.peers[peer as usize].asked = self.step;
    }
}
