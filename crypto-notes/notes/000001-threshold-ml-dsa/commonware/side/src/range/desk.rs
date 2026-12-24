//! A coordinator's side: it makes its keys in its shifts, announces each request ahead of finality, and
//! repairs attempts that silent or lying members hold up.

use super::jobs;
use super::kind::*;
use super::pipe::{self, Head};
use super::{ENTRY, Wire, earlier, enrolled, group, half, nonces, shape, shift, terms};
use crate::card::{self, Card, Terms, coordinator, on_header, statement};
use crate::lead::Made;
use crate::signer::{Coins, Seed, Voter};
use crate::view::{self, Budget, Io, View};
use chain_core::bytes::same;
use chain_core::committee::{faults, quorum};
use chain_core::{Digest, KEY, list};
use range_keys::coordinator::{
    Attempt, Checking, Counted, Fault, Key, Opened, Outcome, Planned, Stopped, lives, relay,
};
use range_keys::keygen::COMPLAINT;
use range_keys::shape::{SEED, TAG_LEN};
use range_keys::wire::get_values;
use range_keys::{Group, Shape, decode, label};
use std::sync::Arc;
use zeroize::Zeroizing;

/// Attempts in a row with no signature before a key is replaced.
const FAILED: u32 = 4;
/// Values in a share of a response.
const RESPONSE_LEN: usize = 1280;

/// The states lie in boxes, so that empty places hold few old bytes of the stack.
enum Stage {
    Started,
    Greeted(Vec<u8>),
    Opened(Box<Opened>),
    Checking(Box<Checking>),
    Counted(Box<Counted>),
    Planned(Box<Planned>),
    Made(Box<Key>),
}

/// What the coordinator sends after a step.
enum Next {
    All(Vec<u8>),
    Each(Vec<Vec<u8>>),
}

/// A step that is due, with all that it reads.
pub struct Turn {
    serial: u64,
    kind: u64,
    shape: Shape,
    terms: range_keys::Terms,
    group: Arc<Group>,
    stage: Stage,
    replies: Vec<Vec<u8>>,
    seed: Zeroizing<Seed>,
}

/// The result of a step, with the members that it found false.
pub struct Turned {
    serial: u64,
    result: Option<(Stage, Next, Vec<u8>)>,
    named: Vec<u8>,
}

/// A session that makes a key.
struct Forming {
    serial: u64,
    born: u64,
    terms: Terms,
    shape: Shape,
    group: Option<Arc<Group>>,
    /// The state, which is away while a step runs, and the request whose replies are due.
    stage: Option<Stage>,
    kind: u64,
    replies: Vec<Option<Vec<u8>>>,
    /// The members who can still end the session with a share, and those whose replies are waited for.
    inside: Vec<bool>,
    expected: Vec<bool>,
    sent: u64,
    /// When the round closes without the missing replies. It is set once a quorum has replied.
    closes: Option<u64>,
    slack: u64,
    /// The last time at which members were given cause to begin their step.
    held: u64,
    read: Vec<bool>,
    /// Until when missing parcels are reported.
    reports: u64,
    relayed: u64,
    /// Parcels that receivers lack, by dealer and receiver, and when their dealers are left out.
    lacks: Vec<(usize, usize)>,
    /// The members who joined and have not yet reported missing parcels.
    may_lack: Vec<bool>,
    /// The parcels that have been read, by sender, dealer and receiver.
    supplied: Vec<(usize, usize, usize)>,
    leaves: Option<u64>,
    left_out: Vec<u8>,
}

/// What becomes of a session when its round is looked at.
enum Closed {
    Goes,
    Stalls,
    Ends,
}

/// What a message of signing brings.
enum Filed {
    Nothing,
    /// A string that does not decode.
    False,
    /// A part of the running attempt.
    News,
    /// A response to the last repaired attempt.
    Late,
}

/// One attempt on one nonce.
struct Job {
    height: u64,
    index: usize,
    first: Vec<usize>,
    ready: Vec<u8>,
    /// What is known once the header is final.
    attempt: Option<(Digest, Attempt)>,
    echoes: Vec<Vec<u8>>,
    shares: Vec<Vec<u8>>,
    responses: Vec<Vec<u8>>,
    openings: Option<Vec<u8>>,
    heard: Vec<bool>,
    deadline: u64,
    repairs: u32,
    relayed: bool,
}

struct Live {
    serial: u64,
    born: u64,
    terms: Terms,
    group: Arc<Group>,
    key: Box<Key>,
    card: Digest,
    holders: Vec<bool>,
    next: usize,
    job: Option<Job>,
    /// The members who took part to the end, and how long a new session waits for their vouches.
    expected: Vec<bool>,
    read: Vec<bool>,
    rest: u64,
    /// Attempts in a row that were given up, and attempts in a row with no signature.
    missed: u32,
    failed: u32,
    /// The responses of the last repaired attempt, until they show who lied.
    audit: Option<(usize, Vec<Vec<u8>>)>,
    /// Whether a member that answers has no share.
    back: bool,
    /// Whether the key should be replaced, and whether it has been.
    worn: bool,
    replaced: bool,
}

pub struct Desk {
    me: usize,
    deployment: [u8; 32],
    forming: Option<Box<Forming>>,
    keys: Vec<Live>,
    strikes: Vec<u32>,
    barred: Vec<bool>,
    due: Option<(u64, Digest)>,
    tried: u32,
    stalls: u32,
    shifts: Budget,
    made: [Budget; 2],
    renewed: [Budget; 2],
    /// The first final height of this node and its time, which give the pace of the chain.
    began: Option<(u64, u64)>,
}

impl Desk {
    pub fn new(me: usize, n: usize, deployment: [u8; 32]) -> Self {
        Self {
            me,
            deployment,
            forming: None,
            keys: Vec::new(),
            strikes: vec![0; n],
            barred: vec![false; n],
            due: None,
            tried: 0,
            stalls: 0,
            renewed: [Budget::default(), Budget::default()],
            began: None,
            shifts: Budget::default(),
            made: [Budget::default(), Budget::default()],
        }
    }

    pub fn leads(&self, card: &Digest) -> bool {
        let mut found = false;
        for i in 0..self.keys.len() {
            found |= same(&self.keys[i].card, card);
        }
        found
    }

    pub fn barred(&self) -> Vec<usize> {
        those(&self.barred)
    }

    pub fn deadline(&self) -> Option<u64> {
        let mut first = match &self.forming {
            Some(forming) => forming.deadline(),
            None => None,
        };
        for i in 0..self.keys.len() {
            first = earlier(first, self.keys[i].deadline());
        }
        first
    }

    pub fn finalized(&mut self, view: &View, height: u64, header: Digest, now: u64) {
        if self.began.is_none() {
            self.began = Some((height, now));
        }
        if coordinator(view.n, height) == self.me {
            (self.due, self.tried) = (Some((height, header)), 0);
        }
        let oldest = view.oldest();
        for live in std::mem::take(&mut self.keys) {
            if live.stays(oldest) {
                self.keys.push(live);
            }
        }
    }

    fn head(&self, serial: u64, kind: u64, about: u64) -> Head {
        Head { coordinator: self.me, serial, kind, about }
    }

    fn bar(&mut self, parties: &[u8]) {
        bar(&mut self.barred, self.me, parties);
    }

    /// The place of the first key of this session.
    fn find(&self, serial: u64) -> Option<usize> {
        let mut found = None;
        for i in 0..self.keys.len() {
            if found.is_none() && self.keys[i].serial == serial {
                found = Some(i);
            }
        }
        found
    }

    /// A member has echoed a request.
    pub fn echoed(&mut self, from: usize, head: Head) {
        if let Some(at) = self.find(head.serial) {
            self.keys[at].echoed(from, head.about);
        }
    }

    pub fn take(
        &mut self,
        view: &View,
        voter: &impl Voter,
        from: usize,
        head: Head,
        body: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Option<Made> {
        if head.coordinator != self.me {
            return None;
        }
        if let Some(at) = self.find(head.serial) {
            return self.signing(view, voter, at, from, head, body, wire, io);
        }
        let vouched = match &mut self.forming {
            Some(forming) => forming.take(view, voter, from, head, body, wire, io),
            None => false,
        };
        if vouched { self.certify(view) } else { None }
    }

    /// Ends a session once this node and f others have vouched. Later vouches add holders.
    fn certify(&mut self, view: &View) -> Option<Made> {
        let (card, vouches) = match &self.forming {
            Some(forming) => forming.certificate(view, self.me)?,
            None => return None,
        };
        let live = self.forming.take()?.live(view, card::digest(&card))?;
        self.replace(live.terms.generation);
        self.keys.push(live);
        Some(Made::Card { card, vouches })
    }

    /// The keys of this generation give way to a new one.
    fn replace(&mut self, generation: u64) {
        for live in std::mem::take(&mut self.keys) {
            if let Some(live) = live.beside(generation) {
                self.keys.push(live);
            }
        }
    }

    fn signing(
        &mut self,
        view: &View,
        voter: &impl Voter,
        at: usize,
        from: usize,
        head: Head,
        body: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Option<Made> {
        self.keys[at].note(voter, from, head.kind, &body);
        match self.keys[at].file(view.n, self.me, from, head, body) {
            Filed::Nothing => None,
            Filed::False => {
                self.bar(&[from as u8 + 1]);
                None
            }
            Filed::Late => {
                self.audit(at, io);
                None
            }
            Filed::News => self.drive(view, at, wire, io),
        }
    }

    /// Bars the senders of false responses, once 2f + 1 responses agree.
    fn audit(&mut self, at: usize, io: &mut Io<impl Coins>) {
        if let Some(liars) = self.keys[at].audit(io) {
            self.bar(&liars);
        }
    }

    /// Decodes what has come, and sends what follows from it.
    fn drive(&mut self, view: &View, at: usize, wire: &mut Wire, io: &mut Io<impl Coins>) -> Option<Made> {
        let mut job = self.keys[at].job.take()?;
        let Some((header, mut attempt)) = job.attempt.take() else {
            self.keys[at].job = Some(job);
            return None;
        };
        let head = self.head(self.keys[at].serial, OPENED, job.index as u64);
        if !self.open(view, at, &mut job, &mut attempt, head, wire, io) {
            return None;
        }
        let outcome = self.keys[at].combine(&mut job, &attempt, head, wire, io);
        self.end(view, at, job, header, attempt, outcome, io)
    }

    /// Decodes the openings if they are due. It is false if a false opening ends the attempt.
    fn open(
        &mut self,
        view: &View,
        at: usize,
        job: &mut Job,
        attempt: &mut Attempt,
        head: Head,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> bool {
        if job.openings.is_some() {
            return true;
        }
        let bad = self.keys[at].open(view, job, attempt, head, wire, io);
        self.bar(&attempt.named);
        let Some(dealer) = bad else {
            return true;
        };
        self.keys[at].fails();
        self.bar(&[dealer]);
        false
    }

    /// Ends the attempt on its outcome, or lets it go on.
    fn end(
        &mut self,
        view: &View,
        at: usize,
        mut job: Job,
        header: Digest,
        attempt: Attempt,
        outcome: Option<Outcome>,
        io: &mut Io<impl Coins>,
    ) -> Option<Made> {
        match outcome {
            Some(Outcome::Signed(signature, named)) => {
                let card = self.keys[at].card;
                let made = Made::Signed { height: job.height, header, card, signature };
                self.signed(view, at, job, named, io);
                Some(made)
            }
            Some(Outcome::Missed) => {
                let named = named_liars(&self.keys[at].group, &job.responses, RESPONSE_LEN, io);
                self.keys[at].fails();
                self.bar(&named);
                None
            }
            None => {
                job.attempt = Some((header, attempt));
                self.keys[at].job = Some(job);
                None
            }
        }
    }

    /// Closes an attempt that gave a signature.
    fn signed(&mut self, view: &View, at: usize, job: Job, mut named: Vec<u8>, io: &mut Io<impl Coins>) {
        // With no margin left, one new key in a generation brings back the members that lost their shares.
        let generation = self.keys[at].terms.generation;
        if self.keys[at].tight(view.n, self.me, &job.heard)
            && self.renewed.as_mut_slice()[(generation % 2) as usize].take(generation, 1)
        {
            self.keys[at].worn = true;
        }
        if let Some((due, _)) = self.due
            && due <= job.height
        {
            self.due = None;
        }
        self.keys[at].close(job, &mut named, io);
        self.bar(&named);
        self.audit(at, io);
    }

    pub fn plan(&mut self, view: &View, wire: &mut Wire, io: &mut Io<impl Coins>) {
        if let Some((height, header)) = self.due
            && !view.holds(height, &header)
        {
            self.due = None;
        }
        for at in 0..self.keys.len() {
            self.announce(view, at, wire, io);
            self.repair(view, at, wire, io);
        }
        self.close(view, wire, io);
        self.start(view, wire, io);
    }

    /// Sends the request for the next height of this node, before that height is final.
    fn announce(&mut self, view: &View, at: usize, wire: &mut Wire, io: &mut Io<impl Coins>) {
        let due = if self.tried < view.config.attempts { self.due } else { None };
        let height = match due {
            Some((height, _)) => height,
            None => view.next_slot(self.me),
        };
        let stalls = self.keys[at].give_up(height, self.due, io.now);
        self.stall(stalls);
        if self.request(view, at, height, wire, io) {
            self.begin(view, at, due, wire, io);
        }
    }

    fn stall(&mut self, stalls: bool) {
        self.stalls = self.stalls.saturating_add(u32::from(stalls));
    }

    /// Announces an index if the key serves this height and is idle. It is false if the key is spent.
    fn request(
        &mut self,
        view: &View,
        at: usize,
        height: u64,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> bool {
        if !self.keys[at].free(view.generation(height)) {
            return true;
        }
        let head = self.head(self.keys[at].serial, READY, height);
        self.keys[at].request(view.n, &self.barred, &self.strikes, head, wire, io)
    }

    fn begin(
        &mut self,
        view: &View,
        at: usize,
        due: Option<(u64, Digest)>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        if let Some((height, header)) = due
            && let Some(index) = self.keys[at].begin(height, header, io.now + view.config.wait)
        {
            self.tried += 1;
            // Shares that came before the header was final here are read now.
            let own = self.head(self.keys[at].serial, RESPONSE, index as u64);
            wire.send(&[self.me], own, Vec::new(), io);
        }
    }

    /// A late attempt: strikes for those whose part is missing, and all holders are asked.
    fn repair(&mut self, view: &View, at: usize, wire: &mut Wire, io: &mut Io<impl Coins>) {
        let Some(mut job) = self.keys[at].late(io.now) else {
            return;
        };
        if job.repairs == 3 {
            let stalls = self.keys[at].stalls();
            return self.stall(stalls);
        }
        if job.repairs == 0 {
            strike(&mut self.strikes, &job.first, job.due());
        }
        let head = self.head(self.keys[at].serial, ASK, job.index as u64);
        self.keys[at].ask_again(&job, head, wire, io);
        (job.repairs, job.deadline) = (job.repairs + 1, io.now + view.config.wait);
        self.keys[at].job = Some(job);
    }

    /// Whether no key of generation `g` is fresh at this time.
    fn lacks(&self, g: u64, time: u64, life: u64) -> bool {
        let mut lacks = true;
        for i in 0..self.keys.len() {
            let live = &self.keys[i];
            lacks &= live.terms.generation != g || live.worn || time >= live.born + life / 10 * 9;
        }
        lacks
    }

    /// The generations that need a key now. A key is replaced in the last shift before it is too old. Keys of
    /// the next generation fall due in turn, at a known pace at most max(life / 4, 2(N + 1) shifts) ahead.
    fn wanted(&self, view: &View, time: u64) -> Vec<u64> {
        let (n, gap, life) = (view.n as u64, view.config.ranges.shift, view.config.life);
        let (heights, span) = match self.began {
            Some((height, at)) => (view.top - height, time - at),
            None => (0, 0),
        };
        let cycle = (n + 1) * gap;
        let now = view.generation(view.top + gap);
        let (from, to) = ((now * n * view.config.slots).max(view.opened), (now + 1) * n * view.config.slots);
        let early = match (life / 4 * heights).checked_div(span) {
            Some(early) => early.max(2 * cycle),
            None => u64::MAX,
        };
        let from = from.max(to.saturating_sub(early));
        let point = from + to.saturating_sub(from + cycle) / n * self.me as u64;
        let mut out = Vec::new();
        if self.lacks(now, time + cycle.min(to - view.top) * span / heights.max(1), life) {
            out.push(now);
        }
        if view.top >= point
            && now <= view.generation(view.top + 1)
            && self.lacks(now + 1, time + cycle * span / heights.max(1), life)
        {
            out.push(now + 1);
        }
        out
    }

    /// A new session ends the one before at each member, so it waits for those who still finish it.
    fn waits(&self, now: u64) -> bool {
        let mut waits = false;
        for i in 0..self.keys.len() {
            waits |= now < self.keys[i].rest && short_of(&self.keys[i].expected, &self.keys[i].holders);
        }
        waits
    }

    /// The first of these generations for which a key may still be made.
    fn allowed(&mut self, wanted: &[u64], keys: u32) -> Option<u64> {
        let mut found = None;
        for i in 0..wanted.len() {
            if found.is_none() && self.made.as_mut_slice()[(wanted[i] % 2) as usize].has(wanted[i], keys) {
                found = Some(wanted[i]);
            }
        }
        found
    }

    fn start(&mut self, view: &View, wire: &mut Wire, io: &mut Io<impl Coins>) {
        let shift = shift(view);
        if self.forming.is_some() || coordinator(view.n, shift) != self.me || self.waits(io.now) {
            return;
        }
        let (wanted, keys) = (self.wanted(view, io.now), view.config.ranges.keys);
        let Some(generation) = self.allowed(&wanted, keys) else {
            return;
        };
        if !self.shifts.take(shift, 2) {
            return;
        }
        self.made.as_mut_slice()[(generation % 2) as usize].take(generation, keys);
        let (serial, expected) = (io.serial(), all_but(&self.barred));
        wire.send(&those(&expected), self.head(serial, ENROL, shift), generation.to_be_bytes().to_vec(), io);
        let terms = Terms { domain: view.domain, coordinator: self.me, generation };
        self.forming = Some(Box::new(Forming::new(view, serial, terms, expected, io.now)));
    }

    /// Closes a round once all who are expected have replied, or a quorum has and the others have had
    /// three times its time. Each of the first three stalled keys doubles the patience.
    fn close(&mut self, view: &View, wire: &mut Wire, io: &mut Io<impl Coins>) {
        let doubled = self.stalls.min(3);
        let closed = match &mut self.forming {
            Some(forming) => forming.close(view, self.me, &self.deployment, doubled, wire, io),
            None => Closed::Goes,
        };
        match closed {
            Closed::Goes => {}
            Closed::Stalls => {
                self.forming = None;
                self.stall(true);
            }
            Closed::Ends => self.forming = None,
        }
    }

    /// The session with this number leaves its place.
    fn claim(&mut self, serial: u64) -> Option<Box<Forming>> {
        match &self.forming {
            Some(forming) if forming.serial == serial => self.forming.take(),
            _ => None,
        }
    }

    pub fn done(&mut self, view: &View, turned: Turned, wire: &mut Wire, io: &mut Io<impl Coins>) {
        self.bar(&turned.named);
        let Some(mut forming) = self.claim(turned.serial) else {
            return;
        };
        let Some((stage, next, named)) = turned.result else {
            return self.stall(true);
        };
        self.bar(&named);
        forming.open(view, self.me, self.stalls.min(3), stage, next, wire, io);
        self.forming = Some(forming);
    }
}

/// The places that are set.
fn those(set: &[bool]) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..set.len() {
        if set[i] {
            out.push(i);
        }
    }
    out
}

fn all_but(set: &[bool]) -> Vec<bool> {
    let mut out = Vec::new();
    for i in 0..set.len() {
        out.push(!set[i]);
    }
    out
}

fn count(set: &[bool]) -> usize {
    let mut count = 0;
    for i in 0..set.len() {
        count += usize::from(set[i]);
    }
    count
}

/// Whether one who is expected is not among those who came.
fn short_of(expected: &[bool], came: &[bool]) -> bool {
    let mut short = false;
    for i in 0..expected.len() {
        short |= expected[i] && !came[i];
    }
    short
}

/// The members whose strings are in.
fn filled(replies: &[Vec<u8>]) -> Vec<bool> {
    let mut out = Vec::new();
    for i in 0..replies.len() {
        out.push(!replies[i].is_empty());
    }
    out
}

fn strike(strikes: &mut [u32], first: &[usize], due: &[Vec<u8>]) {
    for j in 0..first.len() {
        if due[first[j]].is_empty() {
            strikes[first[j]] = strikes[first[j]].saturating_add(1);
        }
    }
}

/// Whether member `i` is chosen before `j`: holders that are not barred first, then by strikes, then in turn from
/// `start`.
fn before(i: usize, j: usize, start: usize, fit: &[bool], strikes: &[u32]) -> bool {
    let n = fit.len();
    if fit[i] != fit[j] {
        fit[i]
    } else if strikes[i] != strikes[j] {
        strikes[i] < strikes[j]
    } else {
        (i + n - start) % n < (j + n - start) % n
    }
}

fn rank(j: usize, start: usize, fit: &[bool], strikes: &[u32]) -> usize {
    let mut rank = 0;
    for i in 0..fit.len() {
        rank += usize::from(before(i, j, start, fit, strikes));
    }
    rank
}

fn fit(holders: &[bool], barred: &[bool]) -> Vec<bool> {
    let mut out = Vec::new();
    for i in 0..holders.len() {
        out.push(holders[i] && !barred[i]);
    }
    out
}

/// The `d` members who send shares, rising. They take turns among the holders with the fewest strikes.
fn choose(d: usize, start: usize, fit: &[bool], strikes: &[u32]) -> Vec<usize> {
    let mut out = Vec::new();
    for j in 0..fit.len() {
        if rank(j, start, fit, strikes) < d {
            out.push(j);
        }
    }
    out
}

/// The chosen members, then the request.
fn ready(first: &[usize], request: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for j in 0..first.len() {
        out.push(first[j] as u8);
    }
    out.extend_from_slice(request);
    out
}

/// A flag, the openings and tags.
fn opened(flag: u8, openings: &[u8], tags: &[u8]) -> Vec<u8> {
    let mut out = vec![flag];
    out.extend_from_slice(openings);
    out.extend_from_slice(tags);
    out
}

fn ask_one(
    to: usize,
    openings: &Option<Vec<u8>>,
    tags: &[u8],
    head: Head,
    wire: &mut Wire,
    io: &mut Io<impl Coins>,
) {
    match openings {
        Some(openings) => wire.send(&[to], head.with(OPENED, head.about), opened(1, openings, tags), io),
        None => wire.send(&[to], head.with(ASK, head.about), tags.to_vec(), io),
    }
}

/// Asks each holder whose part is missing, with the tags for it that are in hand.
fn ask(group: &Group, holders: &[bool], job: &Job, head: Head, wire: &mut Wire, io: &mut Io<impl Coins>) {
    let (any, due) = (count(&filled(&job.echoes)) > 0, filled(job.due()));
    let tags = if any { relay(group, &job.echoes) } else { vec![Vec::new(); group.n()] };
    for to in 0..tags.len() {
        if holders[to] && !due[to] {
            ask_one(to, &job.openings, &tags[to], head, wire, io);
        }
    }
}

/// Each member's first string stands. One that does not decode bars its sender.
fn put(place: &mut Vec<u8>, values: &[u8], count: usize, news: Filed) -> Filed {
    if !place.is_empty() || values.is_empty() {
        return Filed::Nothing;
    }
    if get_values(values, count).is_err() {
        return Filed::False;
    }
    *place = values.to_vec();
    news
}

impl Job {
    /// The parts that the attempt waits for.
    fn due(&self) -> &[Vec<u8>] {
        if self.openings.is_some() { &self.responses } else { &self.shares }
    }

    /// The holders who are asked for their echoes alone. Echoes are gathered also after the openings, since a
    /// holder may still lack tags.
    fn mute(&self, holders: &[bool]) -> Vec<usize> {
        let mut out = Vec::new();
        for i in 0..holders.len() {
            let asked = self.openings.is_none() && self.shares[i].is_empty();
            if holders[i] && self.echoes[i].is_empty() && !asked {
                out.push(i);
            }
        }
        out
    }

    /// An echo with a share, in a repair.
    fn state(&mut self, n: usize, from: usize, body: &[u8], shares: usize) -> Filed {
        if body.len() < TAG_LEN * n {
            return Filed::Nothing;
        }
        let new = self.echoes[from].is_empty();
        if new {
            (self.echoes[from], self.heard[from]) = (body[..TAG_LEN * n].to_vec(), true);
        }
        match put(&mut self.shares[from], &body[TAG_LEN * n..], shares, Filed::News) {
            Filed::Nothing if new => Filed::News,
            filed => filed,
        }
    }

    fn file(&mut self, n: usize, me: usize, shares: usize, from: usize, kind: u64, body: &[u8]) -> Filed {
        let wanted = self.repairs > 0 || self.first.contains(&from);
        if kind == RESPONSE {
            self.response(from == me, wanted, from, body)
        } else if kind == SHARE && wanted {
            put(&mut self.shares[from], body, shares, Filed::News)
        } else if kind == STATE && self.repairs > 0 {
            self.state(n, from, body, shares)
        } else {
            Filed::Nothing
        }
    }

    /// An empty response of the node's own is a call to read what has come.
    fn response(&mut self, own: bool, wanted: bool, from: usize, body: &[u8]) -> Filed {
        if own && body.is_empty() {
            Filed::News
        } else if own || wanted {
            put(&mut self.responses[from], body, RESPONSE_LEN, Filed::News)
        } else {
            Filed::Nothing
        }
    }
}

impl Live {
    fn deadline(&self) -> Option<u64> {
        match &self.job {
            Some(job) if job.attempt.is_some() => Some(job.deadline),
            _ => None,
        }
    }

    /// Whether an attempt has begun, or responses are still read.
    fn busy(&self) -> bool {
        self.deadline().is_some() || self.audit.is_some()
    }

    /// Whether the key is kept at a final height: its generation is open, and it serves or is busy.
    fn stays(&self, oldest: u64) -> bool {
        self.terms.generation >= oldest && (!self.replaced || self.busy())
    }

    /// Whether the key may take a request for a height of this generation.
    fn free(&self, generation: u64) -> bool {
        self.job.is_none() && self.terms.generation == generation && !self.replaced
    }

    /// What stays of the key beside a new one for this generation. The key that is replaced ends the attempt that it
    /// has begun and the reading of responses, so that those who lied are barred, and it takes no request.
    fn beside(mut self, generation: u64) -> Option<Live> {
        if self.terms.generation != generation {
            return Some(self);
        }
        if self.replaced || !self.busy() {
            return None;
        }
        if self.deadline().is_none() {
            self.job = None;
        }
        (self.worn, self.replaced) = (true, true);
        Some(self)
    }

    fn echoed(&mut self, from: usize, index: u64) {
        if let Some(job) = &mut self.job
            && job.index as u64 == index
        {
            job.heard[from] = true;
        }
    }

    /// Notes who holds a share.
    fn note(&mut self, voter: &impl Voter, from: usize, kind: u64, body: &[u8]) {
        if kind == REPLY + VOUCH && !self.read[from] {
            self.read[from] = true;
            self.holders[from] = voter.verify(from, &statement(card::VOUCH, &self.card), body);
        }
        if kind == GONE {
            (self.holders[from], self.back) = (false, true);
        }
    }

    /// Takes an echo, a share or a response.
    fn file(&mut self, n: usize, me: usize, from: usize, head: Head, body: Vec<u8>) -> Filed {
        if let Some((index, responses)) = &mut self.audit
            && head.kind == RESPONSE
            && *index as u64 == head.about
        {
            return put(&mut responses[from], &body, RESPONSE_LEN, Filed::Late);
        }
        let shares = SEED * (self.group.f() + 1);
        match &mut self.job {
            Some(job) if job.index as u64 == head.about => job.file(n, me, shares, from, head.kind, &body),
            _ => Filed::Nothing,
        }
    }

    /// The senders of false responses, once they show.
    fn audit(&mut self, io: &mut Io<impl Coins>) -> Option<Vec<u8>> {
        let liars = match &self.audit {
            Some((_, rows)) => liars(&self.group, rows, RESPONSE_LEN, io)?,
            None => return None,
        };
        self.audit = None;
        Some(liars)
    }

    /// Decodes the openings and sends them. It gives the dealer of a false opening.
    fn open(
        &self,
        view: &View,
        job: &mut Job,
        attempt: &mut Attempt,
        head: Head,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Option<u8> {
        match self.key.open(&self.group, attempt, &job.shares, &io.seed()) {
            Ok(openings) => {
                if job.repairs == 0 {
                    wire.send(&those(&self.holders), head, opened(0, &openings, &[]), io);
                }
                (job.openings, job.deadline) = (Some(openings), io.now + view.config.wait);
                if job.repairs > 0 {
                    ask(&self.group, &self.holders, job, head, wire, io);
                    job.relayed = count(&filled(&job.echoes)) >= self.group.quorum();
                }
                None
            }
            Err(Fault::BadLot(dealer)) => Some(dealer),
            Err(_) => {
                if job.repairs == 0 && count(&filled(&job.shares)) > self.group.f() {
                    job.deadline = io.now;
                }
                None
            }
        }
    }

    /// Relays the tags of a quorum once, and combines the responses.
    fn combine(
        &self,
        job: &mut Job,
        attempt: &Attempt,
        head: Head,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Option<Outcome> {
        if !job.relayed && count(&filled(&job.echoes)) >= self.group.quorum() {
            job.relayed = true;
            ask(&self.group, &self.holders, job, head, wire, io);
        }
        if job.openings.is_none() || count(&filled(&job.responses)) <= self.group.f() {
            return None;
        }
        let outcome = self.key.combine(&self.group, attempt, &job.responses, &io.seed()).ok();
        if outcome.is_none() && job.repairs == 0 {
            job.deadline = io.now;
        }
        outcome
    }

    /// Whether a key that still serves has no margin left, while a member has no share.
    fn tight(&self, n: usize, me: usize, heard: &[bool]) -> bool {
        let mut count = 0;
        for i in 0..n {
            count += usize::from(i == me || heard[i]);
        }
        count <= self.group.quorum() && self.back && !self.worn
    }

    /// After a repair the shares are tested, and the responses stay until they show who lied.
    fn close(&mut self, job: Job, named: &mut Vec<u8>, io: &mut Io<impl Coins>) {
        if job.repairs > 0 {
            named.extend_from_slice(&named_liars(&self.group, &job.shares, SEED * (self.group.f() + 1), io));
            self.audit = Some((job.index, job.responses));
        }
        (self.missed, self.failed) = (0, 0);
    }

    /// Drops an attempt below this height. The last allowed attempt runs to its end, and each stays until the wait
    /// after its second repair has passed, so that the replies are read. It is true if the key stalls.
    fn give_up(&mut self, height: u64, due: Option<(u64, Digest)>, now: u64) -> bool {
        let Some(job) = &self.job else {
            return false;
        };
        let begun = job.attempt.is_some();
        let runs = match due {
            Some((due, _)) => begun && due == job.height,
            None => false,
        };
        if job.height >= height || runs || (begun && (job.repairs <= 1 || now < job.deadline)) {
            return false;
        }
        self.job = None;
        begun && self.stalls()
    }

    /// Announces the next index to all members. It is false if the key is spent.
    fn request(
        &mut self,
        n: usize,
        barred: &[bool],
        strikes: &[u32],
        head: Head,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> bool {
        let (index, d) = (self.next, self.group.f() + 1);
        let Ok((_, request)) = self.key.request(&self.group, index, &[], &[]) else {
            self.worn = true;
            return false;
        };
        let first = choose(d, index * d % n, &fit(&self.holders, barred), strikes);
        let ready = ready(&first, &request);
        wire.send(&view::first(n), head, ready.clone(), io);
        self.next += 1;
        self.worn |= self.next + 2 > self.key.nonces();
        self.job = Some(Job {
            height: head.about,
            index,
            first,
            ready,
            attempt: None,
            echoes: vec![Vec::new(); n],
            shares: vec![Vec::new(); n],
            responses: vec![Vec::new(); n],
            openings: None,
            heard: vec![false; n],
            deadline: 0,
            repairs: 0,
            relayed: false,
        });
        true
    }

    /// Begins the announced attempt on the final header of its height, and gives its index.
    fn begin(&mut self, height: u64, header: Digest, deadline: u64) -> Option<usize> {
        let mut job = self.job.take()?;
        let mut begun = None;
        if job.height == height
            && job.attempt.is_none()
            && let Ok((attempt, _)) = self.key.request(&self.group, job.index, &[], &on_header(&header))
        {
            (job.attempt, job.deadline) = (Some((header, attempt)), deadline);
            begun = Some(job.index);
        }
        self.job = Some(job);
        begun
    }

    /// The running attempt leaves its place, if it is late.
    fn late(&mut self, now: u64) -> Option<Job> {
        match &self.job {
            Some(job) if job.attempt.is_some() && now >= job.deadline => self.job.take(),
            _ => None,
        }
    }

    fn ask_again(&self, job: &Job, head: Head, wire: &mut Wire, io: &mut Io<impl Coins>) {
        let unheard = those(&fit(&self.holders, &job.heard));
        wire.send(&unheard, head.with(READY, job.height), job.ready.clone(), io);
        wire.send(&job.mute(&self.holders), head, Vec::new(), io);
        ask(&self.group, &self.holders, job, head, wire, io);
    }

    /// Ends an attempt that ran to its end with no signature. A key that fails again and again is void.
    fn fails(&mut self) {
        (self.job, self.missed, self.failed) = (None, 0, self.failed.saturating_add(1));
        self.worn |= self.failed >= FAILED;
    }

    /// Notes an attempt that was given up. The second in a row wears the key out, and is a stall if the key was
    /// not worn.
    fn stalls(&mut self) -> bool {
        (self.missed, self.failed) = (self.missed.saturating_add(1), self.failed.saturating_add(1));
        let stalls = self.missed == 2 && !self.worn;
        self.worn |= stalls | (self.failed >= FAILED);
        stalls
    }
}

/// How many parcels this dealer has been asked for.
fn asked_of(lacks: &[(usize, usize)], dealer: usize) -> usize {
    let mut count = 0;
    for k in 0..lacks.len() {
        count += usize::from(lacks[k].0 == dealer);
    }
    count
}

/// The most parcels that one dealer has been asked for.
fn most_asked(lacks: &[(usize, usize)], n: usize) -> usize {
    let mut most = 0;
    for dealer in 0..n {
        most = most.max(asked_of(lacks, dealer));
    }
    most
}

fn listed(lacks: &[(usize, usize)], dealer: usize, receiver: usize) -> bool {
    let mut found = false;
    for k in 0..lacks.len() {
        found |= lacks[k].0 == dealer && lacks[k].1 == receiver;
    }
    found
}

fn struck(lacks: &[(usize, usize)], dealer: usize, receiver: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for k in 0..lacks.len() {
        if lacks[k].0 != dealer || lacks[k].1 != receiver {
            out.push(lacks[k]);
        }
    }
    out
}

/// How many complaints this member has backed up.
fn backed(supplied: &[(usize, usize, usize)], member: usize) -> usize {
    let mut count = 0;
    for k in 0..supplied.len() {
        count += usize::from(supplied[k].0 == member && supplied[k].2 == member);
    }
    count
}

/// Notes a parcel, if it has not been read.
fn first_read(supplied: &mut Vec<(usize, usize, usize)>, by: usize, dealer: usize, receiver: usize) -> bool {
    let mut new = true;
    for k in 0..supplied.len() {
        new &= supplied[k].0 != by || supplied[k].1 != dealer || supplied[k].2 != receiver;
    }
    if new {
        supplied.push((by, dealer, receiver));
    }
    new
}

/// The dealers that are left out already or still owe a parcel, rising.
fn leavers(n: usize, left_out: &[u8], lacks: &[(usize, usize)]) -> Vec<u8> {
    let mut out = Vec::new();
    for dealer in 0..n {
        if left_out.contains(&(dealer as u8)) || asked_of(lacks, dealer) > 0 {
            out.push(dealer as u8);
        }
    }
    out
}

fn leave_out(checking: &mut Checking, lacks: &[(usize, usize)]) {
    for k in 0..lacks.len() {
        checking.leave_out(lacks[k].0 + 1);
    }
}

/// Whether the parcel behind each complaint of a verdict is here.
fn backed_up(checking: &Checking, n: usize, from: usize, verdict: &[u8]) -> bool {
    let mut all = true;
    for i in 0..n {
        all &= i >= verdict.len() || verdict[i] != COMPLAINT || checking.shows(i + 1, from + 1);
    }
    all
}

fn present(replies: &[Option<Vec<u8>>]) -> Vec<bool> {
    let mut out = Vec::new();
    for i in 0..replies.len() {
        out.push(replies[i].is_some());
    }
    out
}

/// The members whose replies are whole. A complaint counts once its parcel is here.
fn whole(checking: &Checking, replies: &[Option<Vec<u8>>]) -> Vec<bool> {
    let mut out = Vec::new();
    for from in 0..replies.len() {
        out.push(match &replies[from] {
            Some(verdict) => backed_up(checking, replies.len(), from, verdict),
            None => false,
        });
    }
    out
}

fn or_empty(reply: Option<Vec<u8>>, usable: bool) -> Vec<u8> {
    match reply {
        Some(reply) if usable => reply,
        _ => Vec::new(),
    }
}

/// The replies leave their places. Those that are not whole read as empty, unless all count.
fn taken(replies: &mut [Option<Vec<u8>>], whole: &[bool], all: bool) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for i in 0..replies.len() {
        out.push(or_empty(replies[i].take(), whole[i] || all));
    }
    out
}

/// The keys at the front of the entries.
fn keys_of(entries: &[Vec<u8>]) -> Vec<Option<Vec<u8>>> {
    let mut out = Vec::new();
    for i in 0..entries.len() {
        out.push(if entries[i].len() >= KEY { Some(entries[i][..KEY].to_vec()) } else { None });
    }
    out
}

/// The head of a list with the vouches of these members.
fn vouches(n: usize, who: &[usize], replies: &[Option<Vec<u8>>]) -> Option<Vec<u8>> {
    let mut out = list::encode_head(n, who)?;
    for j in 0..who.len() {
        if let Some(vouch) = &replies[who[j]] {
            out.extend_from_slice(vouch);
        }
    }
    Some(out)
}

fn later(a: Option<u64>, b: u64) -> u64 {
    match a {
        Some(a) => a.max(b),
        None => b,
    }
}

fn fetch(
    lacks: &mut Vec<(usize, usize)>,
    n: usize,
    from: usize,
    dealers: &[u8],
    head: Head,
    wire: &mut Wire,
    io: &mut Io<impl Coins>,
) {
    for k in 0..dealers.len() {
        let dealer = usize::from(dealers[k]);
        if dealer < n && !listed(lacks, dealer, from) {
            lacks.push((dealer, from));
            wire.send(&[dealer], head.with(FETCH, from as u64), Vec::new(), io);
        }
    }
}

fn send_each(mut requests: Vec<Vec<u8>>, head: Head, wire: &mut Wire, io: &mut Io<impl Coins>) {
    for to in 0..requests.len() {
        if !requests[to].is_empty() {
            wire.send(&[to], head, std::mem::take(&mut requests[to]), io);
        }
    }
}

impl Forming {
    fn new(view: &View, serial: u64, terms: Terms, expected: Vec<bool>, now: u64) -> Self {
        Forming {
            serial,
            born: now,
            terms,
            shape: shape(view, 1),
            group: None,
            stage: Some(Stage::Started),
            kind: ENROL,
            replies: vec![None; view.n],
            inside: expected.clone(),
            expected,
            sent: now,
            closes: None,
            slack: 0,
            held: now,
            read: vec![false; view.n],
            reports: 0,
            relayed: 0,
            lacks: Vec::new(),
            may_lack: vec![false; view.n],
            supplied: Vec::new(),
            leaves: None,
            left_out: Vec::new(),
        }
    }

    fn deadline(&self) -> Option<u64> {
        if self.stage.is_none() {
            None
        } else if self.leaves.is_some() {
            self.leaves
        } else {
            self.closes
        }
    }

    /// The number f and the values of a parcel, while dealings are checked.
    fn checks(&self) -> Option<(usize, usize)> {
        match (&self.stage, &self.group) {
            (Some(Stage::Checking(_)), Some(group)) => Some((group.f(), self.shape.values(group))),
            _ => None,
        }
    }

    /// Takes a message of this session. It is true if a vouch has come.
    fn take(
        &mut self,
        view: &View,
        voter: &impl Voter,
        from: usize,
        head: Head,
        body: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> bool {
        if self.serial != head.serial {
            return false;
        }
        if head.kind == LACK {
            self.lack(view, from, head, &body, wire, io);
        } else if head.kind == SUPPLY {
            self.supply(view, from, head, body, wire, io);
        } else if head.kind == REPLY + self.kind && self.stage.is_some() && !self.read[from] {
            return self.reply(view, voter, from, body);
        } else if head.kind > REPLY {
            self.expected[from] = self.inside[from];
        }
        false
    }

    /// An honest receiver lacks the parcels of f dealers at most.
    fn lack(
        &mut self,
        view: &View,
        from: usize,
        head: Head,
        body: &[u8],
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        let Some((f, values)) = self.checks() else {
            return;
        };
        if io.now > self.reports || !self.may_lack[from] {
            return;
        }
        self.may_lack[from] = false;
        fetch(&mut self.lacks, view.n, from, &body[..body.len().min(f)], head, wire, io);
        let parcel = 3 * values;
        let one = pipe::duration(parcel * most_asked(&self.lacks, view.n));
        let all = (parcel * self.lacks.len().min(f * f)) as u64 / view.config.ranges.pace.max(1);
        self.leaves = Some(later(self.leaves, io.now + view.config.root_wait + one.max(all)));
    }

    /// Whether the parcel gives its leaf.
    fn file(&mut self, dealer: usize, receiver: usize, parcel: &[u8]) -> bool {
        match (&mut self.stage, &self.group) {
            (Some(Stage::Checking(checking)), Some(group)) => {
                checking.supply(group, dealer + 1, receiver + 1, parcel)
            }
            _ => false,
        }
    }

    /// A dealer answers a report, and a receiver backs up to f complaints, once each.
    fn supply(
        &mut self,
        view: &View,
        from: usize,
        head: Head,
        body: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        let Some((f, _)) = self.checks() else {
            return;
        };
        let (dealer, receiver) = ((head.about >> 8) as usize, (head.about & 0xff) as usize);
        let asked = from == dealer && listed(&self.lacks, dealer, receiver);
        if (asked || from == receiver && backed(&self.supplied, from) < f)
            && first_read(&mut self.supplied, from, dealer, receiver)
            && self.file(dealer, receiver, &body)
            && asked
        {
            self.lacks = struck(&self.lacks, dealer, receiver);
            if self.lacks.is_empty() {
                self.leaves = None;
            }
            self.relayed += body.len() as u64;
            let all = self.relayed / view.config.ranges.pace.max(1);
            self.hold(io.now + all.max(pipe::duration(f * body.len())));
            wire.send(&[receiver], head.with(RELAY, dealer as u64), body, io);
        }
    }

    /// One reply of each member is read in a round.
    fn reply(&mut self, view: &View, voter: &impl Voter, from: usize, body: Vec<u8>) -> bool {
        self.read[from] = true;
        let mut good = true;
        if self.kind == ENROL {
            good = enrolled(voter, &self.terms, self.serial, from, &body);
        } else if self.kind == VOUCH {
            let Some(card) = self.card(view) else {
                return false;
            };
            good = voter.verify(from, &statement(card::VOUCH, &card::digest(&card)), &body);
        }
        self.replies[from] = if good && self.inside[from] { Some(body) } else { None };
        self.kind == VOUCH
    }

    /// The card with the first f + 1 vouches, once this node's is in.
    fn certificate(&self, view: &View, me: usize) -> Option<(Vec<u8>, Vec<u8>)> {
        let holders = present(&self.replies);
        let mut who = those(&holders);
        who.truncate(faults(view.n) + 1);
        if who.len() <= faults(view.n) || !holders[me] {
            return None;
        }
        Some((self.card(view)?, vouches(view.n, &who, &self.replies)?))
    }

    /// The key that the session has made.
    fn live(self, view: &View, card: Digest) -> Option<Live> {
        let holders = present(&self.replies);
        let Forming { serial, born, expected, read, sent, terms, group, stage, .. } = self;
        let (Some(group), Some(Stage::Made(key))) = (group, stage) else {
            return None;
        };
        Some(Live {
            serial,
            born,
            expected,
            read,
            rest: sent + 2 * view.config.root_wait,
            terms,
            group,
            key,
            card,
            holders,
            next: 0,
            job: None,
            missed: 0,
            failed: 0,
            audit: None,
            back: false,
            worn: false,
            replaced: false,
        })
    }

    /// Leaves out the dealers that have not supplied in time.
    fn leave(&mut self, n: usize, me: usize, wire: &mut Wire, io: &mut Io<impl Coins>) {
        if let (Some(Stage::Checking(checking)), Some(at)) = (&mut self.stage, self.leaves)
            && io.now >= at
        {
            leave_out(checking, &self.lacks);
            self.left_out = leavers(n, &self.left_out, &self.lacks);
            (self.leaves, self.lacks) = (None, Vec::new());
            let head = Head { coordinator: me, serial: self.serial, kind: LEAVE, about: 0 };
            wire.send(&view::first(n), head, self.left_out.clone(), io);
            self.hold(io.now);
        }
    }

    fn replied(&self) -> Vec<bool> {
        match &self.stage {
            Some(Stage::Checking(checking)) if self.kind == FRONTS => whole(checking, &self.replies),
            _ => present(&self.replies),
        }
    }

    /// Whether the round still waits for a member, after a quorum has replied.
    fn waits(&mut self, view: &View, doubled: u32, replied: &[bool], now: u64) -> bool {
        let slack = if self.kind == ENROL { view.config.wait } else { 2 * view.config.root_wait };
        let closes = match self.closes {
            Some(closes) => closes,
            None => {
                self.slack = slack.max(2 * now.saturating_sub(self.held)) << doubled;
                now.max(self.held) + self.slack
            }
        };
        self.closes = Some(closes);
        short_of(&self.expected, replied) && (now < closes || self.leaves.is_some())
    }

    /// The list of the session, and the nonces to ask for.
    fn enrolled(&mut self, view: &View, deployment: &[u8; 32], entries: &[Vec<u8>]) {
        let keys = keys_of(entries);
        let end = (self.terms.generation + 1) * view.n as u64 * view.config.slots;
        let slots = view.config.slots.min(end.saturating_sub(view.top) / view.n as u64 + 1);
        match group(deployment, &self.terms, self.serial, &keys) {
            Some(group) => {
                self.shape.nonces = nonces(&group, slots, count(&present(&keys)));
                self.group = Some(Arc::new(group));
            }
            None => (self.shape.nonces, self.group) = (1, None),
        }
    }

    fn close(
        &mut self,
        view: &View,
        me: usize,
        deployment: &[u8; 32],
        doubled: u32,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Closed {
        if self.stage.is_none() {
            return Closed::Goes;
        }
        self.leave(view.n, me, wire, io);
        let replied = self.replied();
        if count(&replied) < quorum(view.n) || self.kind == VOUCH {
            if io.now >= self.held + ((16 * view.config.root_wait) << doubled) && self.leaves.is_none() {
                wire.pipe.cancel(me, self.serial);
                return Closed::Stalls;
            }
            return Closed::Goes;
        }
        if self.waits(view, doubled, &replied, io.now) {
            return Closed::Goes;
        }
        self.turn(view, deployment, replied, wire, io)
    }

    /// Ends the round, and starts the step on its replies.
    fn turn(
        &mut self,
        view: &View,
        deployment: &[u8; 32],
        replied: Vec<bool>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Closed {
        // At the close each complaint whose parcel is here is judged, whatever stands beside it.
        let replies = taken(&mut self.replies, &replied, self.kind == FRONTS);
        if self.kind <= JOIN {
            self.inside = replied.clone();
        }
        if self.kind == ENROL {
            self.enrolled(view, deployment, &replies);
        }
        // Reports of missing parcels end with their round.
        (self.expected, self.leaves, self.lacks) = (replied, None, Vec::new());
        let (Some(group), Some(stage)) = (self.group.clone(), self.stage.take()) else {
            return Closed::Ends;
        };
        let (serial, kind, shape, terms) = (self.serial, self.kind, self.shape, terms(&self.terms));
        let turn = Turn { serial, kind, shape, terms, group, stage, replies, seed: io.seed() };
        wire.work.push(jobs::Job::Turn(Box::new(turn)));
        Closed::Goes
    }

    /// Opens the next round with the requests that a step gave.
    fn open(
        &mut self,
        view: &View,
        me: usize,
        doubled: u32,
        stage: Stage,
        next: Next,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        (self.stage, self.kind, self.sent, self.closes) = (Some(stage), self.kind + 1, io.now, None);
        (self.held, self.read) = (io.now, vec![false; view.n]);
        let head = Head { coordinator: me, serial: self.serial, kind: self.kind, about: 0 };
        match next {
            Next::All(request) => {
                let sending = (view.n * request.len()) as u64 / view.config.ranges.pace.max(1);
                let arrived = io.now + sending.max(pipe::duration(request.len()));
                self.reports = arrived + ((2 * view.config.root_wait) << doubled);
                wire.send(&view::first(view.n), head, request, io);
            }
            Next::Each(requests) => {
                if self.kind == DEAL {
                    (self.inside, self.may_lack) = (filled(&requests), filled(&requests));
                }
                send_each(requests, head, wire, io);
            }
        }
    }

    /// Members who can begin their step only at this time get the slack of the round.
    fn hold(&mut self, from: u64) {
        self.held = self.held.max(from);
        if let Some(closes) = self.closes {
            self.closes = Some(closes.max(from + self.slack));
        }
    }

    fn card(&self, view: &View) -> Option<Vec<u8>> {
        let Some(Stage::Made(key)) = &self.stage else {
            return None;
        };
        let key = key.public_key().to_vec();
        Card { terms: self.terms.clone(), members: view.n, signers: Vec::new(), key }.encode()
    }
}

/// The count of nonces, then each member's entry or zeros.
fn greeting(nonces: usize, entries: &[Vec<u8>]) -> Vec<u8> {
    let mut out = (nonces as u64).to_be_bytes().to_vec();
    for i in 0..entries.len() {
        if entries[i].is_empty() {
            out.extend_from_slice(&vec![0; ENTRY]);
        } else {
            out.extend_from_slice(&entries[i]);
        }
    }
    out
}

/// The next state and requests with the members found false, or those found false by a step that stops.
type Moved = Result<(Stage, Next, Vec<u8>), Vec<u8>>;

impl Turn {
    /// The steps up to the fronts.
    fn early(&mut self, stage: Stage) -> Moved {
        match stage {
            Stage::Started => {
                if self.kind == ENROL {
                    return Ok((
                        Stage::Started,
                        Next::All(greeting(self.shape.nonces, &self.replies)),
                        Vec::new(),
                    ));
                }
                let lives = lives(&self.group, &self.replies);
                Ok((Stage::Greeted(lives.clone()), Next::All(lives), Vec::new()))
            }
            Stage::Greeted(lives) => {
                match Opened::new(&self.group, self.shape, &self.terms, &lives, &self.replies) {
                    Ok((opened, requests)) => {
                        Ok((Stage::Opened(Box::new(opened)), Next::Each(requests), Vec::new()))
                    }
                    Err(_) => Err(Vec::new()),
                }
            }
            Stage::Opened(opened) => {
                match opened.check_fronts(&self.group, std::mem::take(&mut self.replies)) {
                    Ok((checking, fronts)) => {
                        Ok((Stage::Checking(Box::new(checking)), Next::All(fronts), Vec::new()))
                    }
                    Err(stopped) => Err(cheats(stopped)),
                }
            }
            _ => Err(Vec::new()),
        }
    }

    fn count(&self, checking: Checking) -> Moved {
        match checking.count(&self.group, &self.replies, &[], &half(&self.seed)) {
            Ok((counted, request)) => {
                let named = counted.named.clone();
                Ok((Stage::Counted(Box::new(counted)), Next::All(request), named))
            }
            Err(stopped) => Err(cheats(stopped)),
        }
    }

    fn plan(&self, counted: Counted) -> Moved {
        match counted.plan(&self.group, &self.replies, &self.seed) {
            Ok((planned, request)) => {
                let named = planned.named.clone();
                Ok((Stage::Planned(Box::new(planned)), Next::All(request), named))
            }
            Err(stopped) => Err(cheats(stopped)),
        }
    }

    fn open(&self, planned: Planned) -> Moved {
        match planned.open(&self.group, &self.replies, &self.seed) {
            Ok((key, request)) => {
                let named = key.named.clone();
                Ok((Stage::Made(Box::new(key)), Next::All(request), named))
            }
            Err(stopped) => Err(cheats(stopped)),
        }
    }

    /// Echoes of a decision are relayed, and the state stays.
    fn relay(&self, stage: Stage) -> Moved {
        Ok((stage, Next::Each(relay(&self.group, &self.replies)), Vec::new()))
    }

    fn advance(&mut self, stage: Stage) -> Moved {
        let relays = self.kind == COUNT || self.kind == PLAN;
        match stage {
            Stage::Checking(checking) => self.count(*checking),
            Stage::Counted(counted) => {
                if relays {
                    self.relay(Stage::Counted(counted))
                } else {
                    self.plan(*counted)
                }
            }
            Stage::Planned(planned) => {
                if relays {
                    self.relay(Stage::Planned(planned))
                } else {
                    self.open(*planned)
                }
            }
            stage => self.early(stage),
        }
    }

    /// The seed is wiped where it lies.
    #[allow(clippy::boxed_local)]
    pub fn run(mut self: Box<Self>) -> Turned {
        let stage = std::mem::replace(&mut self.stage, Stage::Started);
        match self.advance(stage) {
            Ok(result) => Turned { serial: self.serial, result: Some(result), named: Vec::new() },
            Err(named) => Turned { serial: self.serial, result: None, named },
        }
    }
}

fn bar(barred: &mut [bool], me: usize, parties: &[u8]) {
    for k in 0..parties.len() {
        let member = usize::from(parties[k]) - 1;
        if member != me {
            barred[member] = true;
        }
    }
}

/// The parties that a step of key generation found false before it stopped.
fn cheats<S>(mut stopped: Stopped<S>) -> Vec<u8> {
    if let Fault::BadLot(dealer) = stopped.fault {
        stopped.named.push(dealer);
    }
    stopped.named
}

/// The members whose shares lie off the decoded polynomials, if the shares decode.
fn liars(group: &Group, shares: &[Vec<u8>], len: usize, io: &mut Io<impl Coins>) -> Option<Vec<u8>> {
    let (mut points, mut rows) = (Vec::new(), Vec::new());
    for i in 0..shares.len() {
        if let Ok(row) = get_values(&shares[i], len) {
            points.push(i as u32 + 1);
            rows.push(row);
        }
    }
    let weights = label::coordinator(&io.seed(), 2 * len);
    Some(decode::robust(&points, &rows, group.f(), &weights)?.1)
}

/// The same, or nobody.
fn named_liars(group: &Group, shares: &[Vec<u8>], len: usize, io: &mut Io<impl Coins>) -> Vec<u8> {
    liars(group, shares, len, io).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_places_of_a_session_are_small() {
        let word = size_of::<usize>();
        assert!(size_of::<Stage>() <= 3 * word && size_of_val(&Desk::new(0, 4, [0; 32]).forming) == word);
    }
}
