//! Majority Moulin as the root: a quorum of the holders signs, and moves the key to the members of each new term.
//!
//! A record is the public part of one sharing of the key. After a move the new holders sign their own
//! record with the key. This proof tells old holders that they may erase their shares, and tells later
//! members who holds the key.
#![allow(clippy::manual_is_multiple_of)]

use crate::cores::{self, Disk, Store};
use crate::ext;
pub use crate::ext::Done;
use crate::record::{self, Describe, Item, Record, Serving, any_items, derive, framed, get_items, hear};
use crate::record::{
    joined, keep, leavers, moves, name_in, names, position, proved, proves, put_item, seed_in, sized,
};
use crate::signer::{self, Job, Lasting, Progress, Root, Said, Seed, Upkeep};
use chain_core::bytes::{get_u64, put_u64, same};
use chain_core::committee::quorum;
use chain_core::{DIGEST, Digest};
use moulin_majority::committee::{CONTEXT, Committee, Share, Task};
use moulin_majority::coordinator::{Failure, Keying, Online, Preparing, Turn, complaints};
use moulin_majority::prepare::Prepare;
use moulin_majority::reshare::Reshare;
use moulin_majority::select::{Findings, Selector};
use moulin_majority::sign::{Batch, Signing};
use moulin_majority::wire::Reply;
use moulin_majority::{Abort, Step, ext::kem_key};
use zeroize::Zeroizing;

/// Attempts in a batch.
const ATTEMPTS: usize = 4;
/// The coordinator of a party after a turn, an enrolment or a time of quiet.
const NOBODY: usize = usize::MAX;
/// Shares that a party stores for one coordinator in a term.
const STORED: usize = 2;

const TASK: u8 = 0;
const PREPARE: u8 = 1;
const DISCLOSE: u8 = 2;
const SIGN: u8 = 3;
const ONLINE: u8 = 4;
const GIVE: u8 = 5;
const TAKE: u8 = 6;
const GIVING: u8 = 7;
const TAKING: u8 = 8;
const CONFIRM: u8 = 9;

/// Committees on enrolled keys.
struct Enrolled;

impl Describe for Enrolled {
    fn committee(order: u64, domain: &Digest, holders: &[Digest], keys: &[Vec<u8>]) -> Option<Committee> {
        if keys.len() != holders.len() || keys.is_empty() || keys.len() > 128 || !sized(keys) {
            return None;
        }
        let (mut named, mut context) = (Vec::new(), [0; CONTEXT]);
        for i in 0..holders.len() {
            named.extend_from_slice(&holders[i]);
        }
        put_u64(&mut named, order);
        context.copy_from_slice(&joined(domain, &ext::hash(b"side-signer/holders", &named)));
        Committee::new(quorum(keys.len()) as u8, keys, &context)
    }
}

/// A share on disk.
struct Held {
    record: Record,
    share: Share,
    kem: Lasting,
    /// The member who coordinated the move.
    by: usize,
    /// Whether all new holders have said that they stored their shares.
    confirmed: bool,
}

impl Held {
    /// The four items on disk.
    fn write(&self, tag: u8, items: &mut Vec<(u8, Zeroizing<Vec<u8>>)>) {
        items.push((tag, Zeroizing::new(self.record.encode())));
        items.push((tag, cores::write_share(&self.share)));
        items.push((tag, Zeroizing::new(self.kem.to_vec())));
        items.push((tag, Zeroizing::new([self.by as u8, u8::from(self.confirmed)].to_vec())));
    }

    fn read(stored: &[u8], items: &[Item]) -> Option<Self> {
        let marks = items[3].of(stored);
        if marks.len() != 2 {
            return None;
        }
        Some(Self {
            record: Record::decode::<Enrolled>(items[0].of(stored))?,
            share: Share::read(items[1].of(stored))?,
            kem: signer::lasting(seed_in(items[2].of(stored))?),
            by: usize::from(marks[0]),
            confirmed: marks[1] == 1,
        })
    }
}

/// The shares in the items from `start` on.
fn read_held(stored: &[u8], items: &[Item], start: usize) -> Option<Vec<Held>> {
    let (mut held, mut formed) = (Vec::new(), (items.len() - start) % 4 == 0);
    for i in 0..if formed { (items.len() - start) / 4 } else { 0 } {
        let at = start + 4 * i;
        match Held::read(stored, &items[at..at + 4]) {
            Some(one) => held.push(one),
            None => formed = false,
        }
    }
    if formed { Some(held) } else { None }
}

/// Whether all records and shares are on this key.
fn all_on(public: &[u8], held: &[Held]) -> bool {
    let mut ours = true;
    for i in 0..held.len() {
        ours = ours
            && same(public, held[i].record.shared.key.bytes())
            && same(public, cores::public(&held[i].share).key.bytes());
    }
    ours
}

/// The first share on the sharing `name`, confirmed if that is asked.
fn holding(held: &[Held], name: &[u8; 64], confirmed: bool) -> Option<usize> {
    let mut at = None;
    for i in 0..held.len() {
        if at.is_none() && held[i].record.shared.name == *name && (held[i].confirmed || !confirmed) {
            at = Some(i);
        }
    }
    at
}

/// The first share from the move with this number.
fn from_move(held: &[Held], order: u64) -> Option<usize> {
    let mut at = None;
    for i in 0..held.len() {
        if at.is_none() && held[i].record.order == order {
            at = Some(i);
        }
    }
    at
}

/// How many shares of this term came from moves of `by`.
fn stored_by(held: &[Held], domain: &Digest, by: usize) -> usize {
    let mut count = 0;
    for i in 0..held.len() {
        if held[i].record.domain == *domain && held[i].by == by {
            count += 1;
        }
    }
    count
}

/// What a party holds for the session that it serves, in boxes, so that empty places hold few old bytes of the stack.
struct Party {
    /// The coordinator of the session.
    by: usize,
    prepare: Option<Box<Prepare>>,
    on: Option<Box<[u8; 64]>>,
    batch: Option<Box<Batch>>,
    signing: Option<Box<Signing>>,
    give: Option<Box<Reshare>>,
    /// The move that the party takes, with its number and the seed of the key that it enrolled.
    take: Option<(Box<Reshare>, u64, Lasting)>,
}

impl Party {
    fn of(by: usize) -> Self {
        Self { by, prepare: None, on: None, batch: None, signing: None, give: None, take: None }
    }

    fn prepared(&mut self, bytes: &[u8]) -> Option<(u8, Vec<u8>)> {
        let Some(prepare) = &mut self.prepare else { return None };
        let (batch, tag, message) = answer(cores::round(prepare, bytes));
        if let Some(batch) = batch {
            self.batch = batch;
        }
        Some((tag, message))
    }

    fn online(&mut self, bytes: &[u8]) -> Option<(u8, Vec<u8>)> {
        let Some(signing) = &mut self.signing else { return None };
        let Some(batch) = &self.batch else { return None };
        let step = signing.round(batch, bytes);
        if step.is_err() {
            (self.batch, self.signing) = (None, None);
        }
        Some(match step {
            Ok(Step::Send(message)) => (WAITS, message),
            Ok(Step::Done((), message)) => (DONE, message),
            Err(why) => aborted(why),
        })
    }

    fn giving(&mut self, bytes: &[u8]) -> Option<(u8, Vec<u8>)> {
        let Some(give) = &mut self.give else { return None };
        let (_, tag, message) = answer(give.round(bytes));
        Some((tag, message))
    }
}

enum Phase {
    Preparing(Box<Preparing>),
    Landing(Box<Preparing>, Box<Batch>),
    Disclosing(Box<Preparing>),
    Online(Box<Online>, Box<Batch>),
    Moving(Box<Keying>),
    Confirming,
    Judging,
}

/// The places of a round: the peer at each, and its reply.
struct Place {
    peer: usize,
    asked: bool,
    done: bool,
    reply: Option<Vec<u8>>,
}

impl Place {
    fn of(peer: usize) -> Self {
        Self { peer, asked: false, done: false, reply: None }
    }
}

/// What the places get in a round.
enum Body {
    Same(Vec<u8>),
    Each(Reply),
}

/// The items of a round. The first `olds` places get the first tag, and the others the second.
struct Round {
    olds: usize,
    tags: (u8, u8),
    body: Body,
}

impl Round {
    fn same(tag: u8, bytes: Vec<u8>) -> Self {
        Self { olds: 0, tags: (tag, tag), body: Body::Same(bytes) }
    }

    fn each(tag: u8, reply: Reply) -> Self {
        Self { olds: 0, tags: (tag, tag), body: Body::Each(reply) }
    }

    fn put(&self, at: usize, request: &mut Vec<u8>) {
        let tag = if at < self.olds { self.tags.0 } else { self.tags.1 };
        match &self.body {
            Body::Same(bytes) => put_item(request, tag, bytes),
            Body::Each(reply) => put_item(request, tag, &reply.to(at)),
        }
    }
}

/// The place of the request to `peer`, which is opened if there is none.
fn slot(requests: &mut Vec<(usize, Vec<u8>)>, peer: usize, step: u64) -> usize {
    let mut at = requests.len();
    for i in 0..requests.len() {
        if at == requests.len() && requests[i].0 == peer {
            at = i;
        }
    }
    if at == requests.len() {
        requests.push((peer, step.to_be_bytes().to_vec()));
    }
    at
}

struct Lead {
    on: Record,
    message: Vec<u8>,
    proves: bool,
    barred: Vec<usize>,
    task: Option<Box<Task>>,
    phase: Phase,
    places: Vec<Place>,
    batches: usize,
}

impl Lead {
    fn replies(&mut self) -> Vec<Option<Vec<u8>>> {
        let mut replies = Vec::new();
        for i in 0..self.places.len() {
            replies.push(self.places[i].reply.take());
        }
        replies
    }

    /// The places from `start` on wait again.
    fn wake(&mut self, start: usize) {
        for i in start..self.places.len() {
            self.places[i].done = false;
        }
    }

    /// The old parties that have left the committee and gave no reply. A member may refuse for its new place, so
    /// silence counts at leavers alone.
    fn silent(&self, olds: &[u8], replies: &[Option<Vec<u8>>], members: usize) -> Vec<u8> {
        let mut out = Vec::new();
        for i in 0..olds.len().min(self.places.len()).min(replies.len()) {
            if self.places[i].asked && self.places[i].peer >= members && replies[i].is_none() {
                out.push(olds[i]);
            }
        }
        out
    }

    /// Gives the items of a reply to the places of its sender that wait.
    fn collect(&mut self, from: usize, bytes: &[u8]) {
        let (items, mut next) = (any_items(bytes), 0);
        for i in 0..self.places.len() {
            if self.places[i].peer == from && self.places[i].asked && next < items.len() {
                let (tag, reply) = (items[next].tag, items[next].of(bytes));
                let reply = if tag == SILENT { None } else { Some(reply.to_vec()) };
                self.places[i] = Place { peer: from, asked: false, done: tag != WAITS, reply };
                next += 1;
            }
        }
    }

    fn waits(&self) -> bool {
        let mut waits = false;
        for i in 0..self.places.len() {
            waits = waits || self.places[i].asked;
        }
        waits
    }
}

/// Whether the selector is one for another sharing, or, with `none`, whether there is none.
fn foreign(selector: &Option<([u8; 64], Selector)>, name: &[u8; 64], none: bool) -> bool {
    match selector {
        Some((other, _)) => *other != *name,
        None => none,
    }
}

/// Whether a lot comes before another. Equal lots keep their order.
fn before(a: &(bool, Seed), b: &(bool, Seed), earlier: bool) -> bool {
    if a.0 != b.0 { b.0 } else { a.1 < b.1 || (earlier && a.1 == b.1) }
}

/// How many lots come before lot `i`.
fn rank(lots: &[(bool, Seed)], i: usize) -> usize {
    let mut rank = 0;
    for j in 0..lots.len() {
        if before(&lots[j], &lots[i], j < i) {
            rank += 1;
        }
    }
    rank
}

/// A failed move names nobody, so each try draws its `t` old parties afresh, known faults last.
fn draw(selector: &Selector, n: usize, t: usize, seed: &Seed) -> Vec<u8> {
    let mut lots = Vec::new();
    for i in 0..n {
        let number = i as u8 + 1;
        let marked = selector.named().contains(&number) || selector.queue().contains(&number);
        lots.push((marked, derive(seed, [254, number])));
    }
    lowest(&lots, t)
}

/// The numbers of the `t` lowest lots, rising.
fn lowest(lots: &[(bool, Seed)], t: usize) -> Vec<u8> {
    let mut set = Vec::new();
    for i in 0..lots.len() {
        if rank(lots, i) < t {
            set.push(i as u8 + 1);
        }
    }
    set
}

/// One validator's part.
pub struct MoulinRoot {
    public: Vec<u8>,
    /// Whether batches pack several values in each polynomial where the sizes allow it.
    packs: bool,
    held: Vec<Held>,
    serving: Serving,
    disk: Disk,
    /// A secret that protects the keys of the party if seeds can be predicted. Each proof, each batch that
    /// the party coordinates and each run that it serves replace it by a hash.
    lasting: Lasting,
    /// The holders of the serving record who have said that it serves with them.
    heard: Vec<Digest>,
    /// The highest number of a move that the party has approved.
    approved: u64,
    /// The number of the last move in which the party gave.
    given: u64,
    first: bool,
    domain: Digest,
    members: Vec<Digest>,
    me: Digest,
    /// The seed of the key that is enrolled in that move, until the move starts.
    enrolled: Option<Lasting>,
    party: Box<Party>,
    lead: Option<Box<Lead>>,
    selector: Option<([u8; 64], Selector)>,
    /// The marks on the other sharing, while a move waits for its proof.
    spare: Option<([u8; 64], Selector)>,
    step: u64,
}

/// The uses of the lasting secret.
const AT_BATCH: u8 = 0;
const FOR_SALTS: u8 = 1;
const FOR_KEY: u8 = 2;
const AT_PROOF: u8 = 3;
const AT_RUN: u8 = 4;
const FOR_REPLY: u8 = 5;

/// A seed that also rests on a lasting secret, for one use and its input.
fn hedged(lasting: &Seed, seed: &Seed, using: u8, about: &[u8]) -> Lasting {
    let mut out = signer::lasting(&[0; 64]);
    mldsa::Xof::labelled(b"side-signer/hedge")
        .with(lasting)
        .with(seed)
        .with(&[using])
        .with(about)
        .finish()
        .squeeze(&mut out[..]);
    out
}

/// The tags of the items in a reply.
const SILENT: u8 = 0;
const WAITS: u8 = 1;
const DONE: u8 = 2;

fn aborted(why: Abort) -> (u8, Vec<u8>) {
    match why {
        Abort::Complaint(party) => (DONE, [party].to_vec()),
        _ => (SILENT, Vec::new()),
    }
}

/// The result of a step, if it has ended with one, and the item for the coordinator.
fn answer<T>(step: Result<Step<T>, Abort>) -> (Option<T>, u8, Vec<u8>) {
    match step {
        Ok(Step::Send(message)) => (None, WAITS, message),
        Ok(Step::Done(result, message)) => (Some(result), DONE, message),
        Err(why) => {
            let (tag, message) = aborted(why);
            (None, tag, message)
        }
    }
}

fn boxed(task: Option<Task>) -> Option<Box<Task>> {
    Some(Box::new(task?))
}

/// Whether this sharing serves with no proof yet.
fn unproved(serving: &Serving, name: &[u8; 64]) -> bool {
    match serving {
        Some((record, None)) => record.shared.name == *name,
        _ => false,
    }
}

/// Whether one of the items starts a run.
fn starts(items: &[Item]) -> bool {
    let mut starts = false;
    for i in 0..items.len() {
        starts = starts || items[i].tag == TASK || items[i].tag == GIVE || items[i].tag == TAKE;
    }
    starts
}

/// Whether each item is of the job's kind.
fn suits(items: &[Item], job: &Job) -> bool {
    let mut suits = true;
    for i in 0..items.len() {
        suits = suits && (items[i].tag >= GIVE) == moves(job);
    }
    suits
}

fn pair(items: &[Item], old: u8, new: u8) -> bool {
    items.len() == 2 && items[0].tag == old && items[1].tag == new
}

impl MoulinRoot {
    /// The part of a validator that holds no share yet, with a secret that only the state keeps. `store` gets
    /// the state to keep on disk each time that it changes, and returns once it is written.
    pub fn new(public: Vec<u8>, packs: bool, lasting: &Seed, store: Store) -> Self {
        Self::on(public, packs, lasting, Disk::new(store))
    }

    fn on(public: Vec<u8>, packs: bool, lasting: &Seed, disk: Disk) -> Self {
        Self {
            public,
            packs,
            held: Vec::new(),
            serving: None,
            disk,
            lasting: signer::lasting(lasting),
            heard: Vec::new(),
            approved: 0,
            given: 0,
            first: true,
            domain: [0; DIGEST],
            members: Vec::new(),
            me: [0; DIGEST],
            enrolled: None,
            party: Box::new(Party::of(0)),
            lead: None,
            selector: None,
            spare: None,
            step: 0,
        }
    }

    /// The committee for key generation among the first members, who bring these encapsulation keys.
    pub fn first_committee(members: &[Digest], keys: &[Vec<u8>]) -> Option<Committee> {
        Enrolled::committee(0, &[0; DIGEST], members, keys)
    }

    /// Whether `share` is the share of `me`, under the seed `kem`, from key generation for the key
    /// `public` on the [first committee](MoulinRoot::first_committee) of `members`.
    pub fn is_first(public: &[u8], members: &[Digest], me: &Digest, share: &Share, kem: &Seed) -> bool {
        ct::wiped!(crate::actor::STACK, {
            let (made, index) = (cores::public(share), usize::from(cores::index(share)));
            let keys = record::keys(&made.committee);
            let Some(first) = Self::first_committee(members, &keys) else { return false };
            same(made.key.bytes(), public)
                && first.hash() == made.committee.hash()
                && 1 <= index
                && index <= members.len()
                && members[index - 1] == *me
                && same(&keys[index - 1], &kem_key(kem))
        })
    }

    /// Takes the first share, if it passes [`MoulinRoot::is_first`]. The members are those of genesis.
    #[must_use = "a validator whose share is refused does not start the chain"]
    pub fn launch(&mut self, members: &[Digest], me: &Digest, share: Share, kem: &Seed) -> Option<()> {
        ct::wiped!(crate::actor::STACK, { self.launched(members, me, share, kem).then_some(()) })
    }

    fn launched(&mut self, members: &[Digest], me: &Digest, share: Share, kem: &Seed) -> bool {
        if !Self::is_first(&self.public, members, me, &share, kem) {
            return false;
        }
        let shared = cores::public(&share).clone();
        let record = Record { order: 0, domain: [0; DIGEST], holders: members.to_vec(), shared };
        self.serving = Some((record.clone(), None));
        self.held.push(Held { record, share, kem: signer::lasting(kem), by: 0, confirmed: true });
        self.save();
        true
    }

    fn save(&mut self) {
        let state = self.state();
        self.disk.put(&state);
    }

    /// The state that is kept on disk.
    pub fn state(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(crate::actor::STACK, {
            let (mut items, tag) = (Vec::new(), u8::from(self.serving.is_none()));
            if let Some((record, proof)) = &self.serving {
                items.push((tag, Zeroizing::new(record.encode())));
                items.push((tag, Zeroizing::new(record::shown(proof))));
            }
            for i in 0..self.held.len() {
                self.held[i].write(tag, &mut items);
            }
            let mut head = Zeroizing::new(Vec::with_capacity(72));
            put_u64(&mut head, self.approved);
            head.extend_from_slice(&self.lasting[..]);
            record::laid(&head, &items, 0)
        })
    }

    /// Takes the state that was stored last, whole or not at all.
    #[must_use = "a validator whose state is not one of the key does not start"]
    pub fn load(&mut self, stored: &[u8]) -> Option<()> {
        ct::wiped!(crate::actor::STACK, { self.loaded(stored).then_some(()) })
    }

    fn loaded(&mut self, stored: &[u8]) -> bool {
        let taken = self.read(stored);
        if !taken {
            self.disk.close();
        }
        taken
    }

    /// The serving record in the first two items, if it is on the key.
    fn read_serving(&self, stored: &[u8], items: &[Item]) -> Serving {
        if items.len() < 2 {
            return None;
        }
        let (record, proof) = (Record::decode::<Enrolled>(items[0].of(stored))?, items[1].of(stored));
        if !same(&self.public, record.shared.key.bytes()) {
            return None;
        }
        Some((record, if proof.is_empty() { None } else { Some(proof.to_vec()) }))
    }

    fn read(&mut self, stored: &[u8]) -> bool {
        if stored.len() < 72 {
            return false;
        }
        let Some(items) = get_items(&stored[72..]) else { return false };
        let serves = !items.is_empty() && items[0].tag == 0;
        let serving = if serves { self.read_serving(&stored[72..], &items) } else { None };
        if serves && serving.is_none() {
            return false;
        }
        let Some(held) = read_held(&stored[72..], &items, if serves { 2 } else { 0 }) else { return false };
        if !all_on(&self.public, &held) {
            return false;
        }
        (self.approved, self.serving, self.held) = (get_u64(stored, 0), serving, held);
        self.lasting.copy_from_slice(&stored[8..72]);
        true
    }

    /// The number of shares on disk.
    pub fn shares(&self) -> usize {
        self.held.len()
    }

    fn peer(&self, id: &Digest) -> Option<usize> {
        let mut peers = self.members.clone();
        peers.extend_from_slice(&leavers(&self.serving, &self.members));
        position(&peers, id)
    }

    /// Whether the key has yet to move in this term.
    fn stale(&self) -> bool {
        record::stale(&self.serving, &self.domain, self.first)
    }

    /// The last confirmed share of this term above this number.
    fn fresh(&self, order: u64) -> Option<usize> {
        let mut at = None;
        for i in 0..self.held.len() {
            let held = &self.held[i];
            if held.confirmed && held.record.domain == self.domain && held.record.order > order {
                at = Some(i);
            }
        }
        at
    }

    /// The record that waits for its proof.
    fn unproven(&self) -> Option<&Record> {
        let Some((serving, proof)) = &self.serving else { return None };
        if proof.is_none() {
            return Some(serving);
        }
        Some(&self.held[self.fresh(serving.order)?].record)
    }

    /// The numbers of the holders that are linked and not barred.
    fn linked(&self, on: &Record, barred: &[usize]) -> Vec<u8> {
        let mut linked = Vec::new();
        for i in 0..on.holders.len() {
            if let Some(peer) = self.peer(&on.holders[i])
                && !barred.contains(&peer)
            {
                linked.push(i as u8 + 1);
            }
        }
        linked
    }

    /// The holders of `on` for the next batch or move, by their numbers.
    fn pick(&mut self, on: &Record, barred: &[usize]) -> Option<(Vec<u8>, usize, usize)> {
        let (linked, committee) = (self.linked(on, barred), &on.shared.committee);
        if foreign(&self.selector, &on.shared.name, false) {
            std::mem::swap(&mut self.selector, &mut self.spare);
        }
        if foreign(&self.selector, &on.shared.name, true) {
            self.selector = Some((on.shared.name, Selector::new(committee.n(), committee.t(), ATTEMPTS)));
        }
        let Some((_, selector)) = &mut self.selector else { return None };
        cores::pick(selector, &linked, self.packs)
    }

    fn places(&self, on: &Record, numbers: &[u8]) -> Option<Vec<Place>> {
        let (mut places, mut linked) = (Vec::new(), true);
        for i in 0..numbers.len() {
            match self.peer(&on.holders[usize::from(numbers[i]) - 1]) {
                Some(peer) => places.push(Place::of(peer)),
                None => linked = false,
            }
        }
        if linked { Some(places) } else { None }
    }

    /// Sends an item to each place that still waits. A peer with two places gets one request.
    fn send(&mut self, round: Round) -> Progress {
        let Some(lead) = &mut self.lead else {
            return Progress::Failed;
        };
        self.step += 1;
        let mut requests = Vec::new();
        for at in 0..lead.places.len() {
            let asked = !lead.places[at].done;
            (lead.places[at].asked, lead.places[at].reply) = (asked, None);
            if asked {
                let slot = slot(&mut requests, lead.places[at].peer, self.step);
                round.put(at, &mut requests[slot].1);
            }
        }
        Progress::Send(requests)
    }

    fn batch(&mut self, seed: &Seed) -> Option<Progress> {
        let Some(lead) = &mut self.lead else { return None };
        if lead.batches >= lead.on.shared.committee.f() + 2 {
            return None;
        }
        lead.batches += 1;
        let (on, barred) = (lead.on.clone(), lead.barred.clone());
        let (set, k, w) = self.pick(&on, &barred)?;
        let task = Task::batch(&on.shared, &set, ATTEMPTS, k, w)?;
        // The secret moves on before the salts are drawn, so that seeds that repeat give no salt twice.
        self.lasting = hedged(&self.lasting, seed, AT_BATCH, &[]);
        self.save();
        let seed = hedged(&self.lasting, seed, FOR_SALTS, &on.shared.name);
        let salts = [derive(&seed, [255, 0]), derive(&seed, [255, 1])];
        let (desk, bytes) = cores::prepare(&on.shared, task.clone(), salts);
        let places = self.places(&on, &set)?;
        let Some(lead) = &mut self.lead else { return None };
        (lead.task, lead.phase, lead.places) = (Some(Box::new(task)), Phase::Preparing(desk), places);
        Some(self.send(Round::same(TASK, joined(&on.shared.name, &bytes))))
    }

    /// Gives findings to the selector, if there is one.
    fn note(&mut self, found: &Findings) -> bool {
        let Some((_, selector)) = &mut self.selector else { return false };
        selector.note(found);
        true
    }

    fn again(&mut self, found: &Findings, seed: &Seed) -> Option<Progress> {
        if self.note(found) { self.batch(seed) } else { None }
    }

    fn attempt(&mut self, mut batch: Box<Batch>, seed: &Seed) -> Option<Progress> {
        let left = batch.left();
        if left.is_empty() {
            return self.batch(seed);
        }
        let Some(lead) = &self.lead else { return None };
        let Some(task) = &lead.task else { return None };
        let (group, message) = (cores::group(task), framed(&lead.message));
        let (desk, request) = Online::start(&mut batch, cores::olds(group), &[left[0]], &message).ok()?;
        let places = self.places(&lead.on, &cores::holders(group))?;
        let Some(lead) = &mut self.lead else { return None };
        (lead.phase, lead.places) = (Phase::Online(Box::new(desk), batch), places);
        Some(self.send(Round::same(SIGN, request)))
    }

    /// Sets the phase, and sends.
    fn goes(&mut self, phase: Phase, round: Round) -> Option<Progress> {
        let Some(lead) = &mut self.lead else { return None };
        lead.phase = phase;
        Some(self.send(round))
    }

    fn prepare(
        &mut self,
        mut desk: Box<Preparing>,
        replies: &[Option<Vec<u8>>],
        seed: &Seed,
    ) -> Option<Progress> {
        let Some(lead) = &mut self.lead else { return None };
        // In a packed batch the parties that hold no output leave at the commit point.
        let size = cores::olds(cores::desk_group(&desk)).len();
        lead.places.truncate(size);
        match cores::desk_round(&mut desk, &replies[..size]) {
            Ok(Turn::Reply(reply)) => self.goes(Phase::Preparing(desk), Round::each(PREPARE, reply)),
            Ok(Turn::Done(batch, reply)) => {
                self.goes(Phase::Landing(desk, Box::new(batch)), Round::each(PREPARE, reply))
            }
            Err(Failure::Disclose) => {
                lead.wake(0);
                self.goes(Phase::Disclosing(desk), Round::same(DISCLOSE, Vec::new()))
            }
            Err(Failure::Found(found)) => self.again(&found, seed),
            Err(Failure::Abort(_)) => self.batch(seed),
        }
    }

    fn land(
        &mut self,
        desk: &Preparing,
        batch: Box<Batch>,
        replies: &[Option<Vec<u8>>],
        seed: &Seed,
    ) -> Option<Progress> {
        let Some(lead) = &self.lead else { return None };
        let Some(task) = &lead.task else { return None };
        let found = complaints(cores::desk_group(desk), cores::olds(cores::group(task)), replies);
        if cores::disputed(&found) { self.again(&found, seed) } else { self.attempt(batch, seed) }
    }

    /// The first signature of a phase: the proof with its record, or the signature on the message.
    fn signed(&self, signature: &[u8]) -> Option<Progress> {
        let Some(lead) = &self.lead else { return None };
        Some(if lead.proves {
            Progress::Done(Some(joined(signature, &lead.on.encode())))
        } else {
            Progress::Signed(signature.to_vec())
        })
    }

    fn online(
        &mut self,
        mut desk: Box<Online>,
        batch: Box<Batch>,
        replies: &[Option<Vec<u8>>],
        seed: &Seed,
    ) -> Option<Progress> {
        match desk.round(&batch, replies) {
            Ok(Turn::Reply(reply)) => self.goes(Phase::Online(desk, batch), Round::each(ONLINE, reply)),
            Ok(Turn::Done(signatures, _)) => {
                if signatures.is_empty() {
                    self.attempt(batch, seed)
                } else {
                    self.signed(&signatures[0])
                }
            }
            Err(Failure::Found(found)) => self.again(&found, seed),
            Err(_) => self.batch(seed),
        }
    }

    fn moving(&mut self, mut desk: Box<Keying>, replies: &[Option<Vec<u8>>]) -> Option<Progress> {
        let Some(lead) = &mut self.lead else { return None };
        let Some(task) = &lead.task else { return None };
        let olds = cores::olds(cores::group(task)).to_vec();
        match desk.round(replies) {
            Ok(Turn::Reply(reply)) => {
                let round = Round { olds: olds.len(), tags: (GIVING, TAKING), body: Body::Each(reply) };
                self.goes(Phase::Moving(desk), round)
            }
            Ok(Turn::Done(_, reply)) => {
                lead.wake(olds.len());
                Some(self.send(Round::each(CONFIRM, reply)))
            }
            Err(_) => {
                let silent = lead.silent(&olds, replies, self.members.len());
                self.note(&cores::silent(silent));
                None
            }
        }
    }

    /// The coordinator's step on the replies in hand. A missing reply counts as silence.
    fn advance(&mut self, seed: &Seed) -> Option<Progress> {
        let Some(lead) = &mut self.lead else { return None };
        let replies = lead.replies();
        match std::mem::replace(&mut lead.phase, Phase::Confirming) {
            Phase::Preparing(desk) => self.prepare(desk, &replies, seed),
            Phase::Landing(desk, batch) => self.land(&desk, batch, &replies, seed),
            Phase::Disclosing(desk) => {
                lead.phase = Phase::Judging;
                Some(Progress::Replay(cores::replay(self.step, desk, replies)))
            }
            Phase::Judging => {
                lead.phase = Phase::Judging;
                Some(Progress::Wait)
            }
            Phase::Online(desk, batch) => self.online(desk, batch, &replies, seed),
            Phase::Moving(desk) => self.moving(desk, &replies),
            Phase::Confirming => Some(Progress::Done(None)),
        }
    }

    /// The record and the message of a job.
    fn subject(&self, job: &Job) -> Option<(Record, Vec<u8>)> {
        if proves(job) {
            let record = self.unproven()?;
            return Some((record.clone(), record.claim()));
        }
        let Some((record, _)) = &self.serving else { return None };
        Some((record.clone(), record::message(job)))
    }

    /// Starts a move from `on` to `to`.
    fn reshare(&mut self, on: &Record, to: &Committee, barred: &[usize], seed: &Seed) -> Option<Progress> {
        self.pick(on, barred)?;
        let Some((_, selector)) = &self.selector else { return None };
        let set = draw(selector, on.holders.len(), on.shared.committee.t(), seed);
        let (desk, bytes) = Keying::reshare(&on.shared, &set, to)?;
        let mut places = self.places(on, &set)?;
        for peer in 0..to.n() {
            places.push(Place::of(peer));
        }
        let Some(lead) = &mut self.lead else { return None };
        (lead.task, lead.places) = (boxed(Task::reshare(&on.shared, &set, to)), places);
        let body = Body::Same(joined(&on.shared.name, &bytes));
        self.goes(Phase::Moving(Box::new(desk)), Round { olds: set.len(), tags: (GIVE, TAKE), body })
    }

    fn begin(&mut self, job: &Job, barred: &[usize], seed: &Seed) -> Option<Progress> {
        let (on, message) = self.subject(job)?;
        self.lead = Some(Box::new(Lead {
            on: on.clone(),
            message,
            proves: proves(job),
            barred: barred.to_vec(),
            task: None,
            phase: Phase::Confirming,
            places: Vec::new(),
            batches: 0,
        }));
        let Job::Move { order, keys } = job else {
            return self.batch(seed);
        };
        let to = Enrolled::committee(*order, &self.domain, &self.members, keys)?;
        self.reshare(&on, &to, barred, seed)
    }

    /// The message that the job lets this party sign on the sharing `name`.
    fn approved(&self, job: &Job, name: &[u8; 64]) -> Option<Vec<u8>> {
        match job {
            Job::Sign(message) => Some(message.clone()),
            Job::Prove => {
                let first = unproved(&self.serving, name);
                let held = &self.held[holding(&self.held, name, true)?];
                if first || held.record.domain == self.domain { Some(held.record.claim()) } else { None }
            }
            Job::Move { .. } => None,
        }
    }

    /// The number and the committee of a move.
    fn target(&self, job: &Job) -> (u64, Option<Committee>) {
        match job {
            Job::Move { order, keys } => {
                (*order, Enrolled::committee(*order, &self.domain, &self.members, keys))
            }
            _ => (0, None),
        }
    }

    fn tasked(&mut self, bytes: &[u8], seed: &Seed) -> Option<(u8, Vec<u8>)> {
        if bytes.len() < 64 {
            return None;
        }
        let name = name_in(bytes);
        let held = &self.held[holding(&self.held, &name, false)?];
        if cores::attempts(&Task::read_batch(&bytes[64..], &held.record.shared)?) != ATTEMPTS {
            return None;
        }
        let (prepare, message) = cores::start(&held.share, &bytes[64..], seed)?;
        (self.party.prepare, self.party.on) = (Some(Box::new(prepare)), Some(Box::new(name)));
        Some((WAITS, message))
    }

    fn sign(&mut self, bytes: &[u8], job: &Job) -> Option<(u8, Vec<u8>)> {
        let Some(on) = &self.party.on else { return None };
        let message = framed(&self.approved(job, on)?);
        let Some(batch) = &mut self.party.batch else { return None };
        let (signing, first) = batch.sign(bytes, &message).ok()?;
        self.party.signing = Some(Box::new(signing));
        Some((WAITS, first))
    }

    /// A member has approved the number at its enrolment, and another holder does so now.
    fn give(&mut self, bytes: &[u8], job: &Job, seeds: &[Seed; 2]) -> Option<(u8, Vec<u8>)> {
        if bytes.len() < 64 {
            return None;
        }
        let (order, target) = self.target(job);
        let held = &self.held[holding(&self.held, &name_in(bytes), false)?];
        let enrolled = order == self.approved && order > self.given && self.enrolled.is_some();
        if !enrolled && (order <= self.approved || self.members.contains(&self.me)) {
            return None;
        }
        let (give, message) = Reshare::give(&held.share, &target?, &held.kem, &bytes[64..], seeds).ok()?;
        (self.party.give, self.approved, self.given) = (Some(Box::new(give)), order, order);
        self.save();
        Some((WAITS, message))
    }

    /// The enrolment for this number is spent whatever follows, and a give beside it stands only if this passes.
    fn take_on(&mut self, from: usize, bytes: &[u8], job: &Job, seeds: &[Seed; 2]) -> Option<(u8, Vec<u8>)> {
        let (order, target) = self.target(job);
        let kem = if order == self.approved { self.enrolled.take() } else { None };
        let give = self.party.give.take();
        if bytes.len() < 64 {
            return None;
        }
        let Some((on, Some(_))) = &self.serving else { return None };
        if on.shared.name != name_in(bytes) || stored_by(&self.held, &self.domain, from) >= STORED {
            return None;
        }
        let kem = kem?;
        let (take, message) = Reshare::take(&on.shared, &target?, &kem, &bytes[64..], seeds).ok()?;
        (self.party.take, self.party.give) = (Some((Box::new(take), order, kem)), give);
        Some((WAITS, message))
    }

    fn taking(&mut self, from: usize, bytes: &[u8]) -> Option<(u8, Vec<u8>)> {
        let Some((take, order, kem)) = &mut self.party.take else { return None };
        let (made, tag, message) = answer(take.round(bytes));
        if let Some(Some(share)) = made {
            let (order, domain, holders) = (*order, self.domain, self.members.clone());
            let record = Record { order, domain, holders, shared: cores::public(&share).clone() };
            let kem = signer::lasting(kem);
            self.held.push(Held { record, share, kem, by: from, confirmed: false });
            self.save();
        }
        Some((tag, message))
    }

    fn confirm(&mut self, bytes: &[u8]) -> Option<(u8, Vec<u8>)> {
        let (take, order, _) = self.party.take.take()?;
        if take.confirm(bytes).is_err() {
            return None;
        }
        let at = from_move(&self.held, order)?;
        self.held[at].confirmed = true;
        self.save();
        Some((DONE, Vec::new()))
    }

    fn item(&mut self, from: usize, tag: u8, bytes: &[u8], job: &Job, seed: &Seed) -> Option<(u8, Vec<u8>)> {
        let seeds = Zeroizing::new([derive(seed, [tag, 0]), derive(seed, [tag, 1])]);
        match tag {
            TASK => self.tasked(bytes, &seeds.as_slice()[0]),
            PREPARE => self.party.prepared(bytes),
            DISCLOSE => Some((DONE, cores::disclose(*self.party.prepare.take()?)?)),
            SIGN => self.sign(bytes, job),
            ONLINE => self.party.online(bytes),
            GIVE => self.give(bytes, job, &seeds),
            TAKE => self.take_on(from, bytes, job, &seeds),
            GIVING => self.party.giving(bytes),
            TAKING => self.taking(from, bytes),
            CONFIRM => self.confirm(bytes),
            _ => None,
        }
    }

    /// Adds the answer to one item. After a failed step, nothing of a batch serves again.
    fn respond(&mut self, from: usize, tag: u8, bytes: &[u8], job: &Job, seed: &Seed, reply: &mut Vec<u8>) {
        let (tag, bytes) = match self.item(from, tag, bytes, job, seed) {
            Some(item) => item,
            None => (SILENT, Vec::new()),
        };
        put_item(reply, tag, &bytes);
        if tag == SILENT {
            (self.party.batch, self.party.signing) = (None, None);
        }
    }

    /// Opens a session if the items do so, and tells whether the party serves them.
    fn admits(&mut self, coordinator: usize, items: &[Item], job: &Job) -> bool {
        // Only a holder that stays has two places, an old one and a new one.
        if items.len() != 1 && !pair(items, GIVE, TAKE) && !pair(items, GIVING, TAKING) {
            return false;
        }
        // A member gives only beside taking, which spends its enrolment.
        if items.len() == 1 && items[0].tag == GIVE && self.members.contains(&self.me) {
            return false;
        }
        if starts(items) {
            *self.party = Party::of(coordinator);
        }
        self.party.by == coordinator && suits(items, job)
    }

    /// Erases the shares below a proved number, and ends all runs but the taking of a later move.
    fn erase(&mut self, order: u64) {
        let mut marks = Vec::new();
        for i in 0..self.held.len() {
            marks.push(self.held[i].record.order >= order);
        }
        keep(&mut self.held, &marks);
        let later = matches!(&self.party.take, Some((_, taken, _)) if *taken > order);
        let take = if later { self.party.take.take() } else { None };
        *self.party = Party::of(self.party.by);
        self.party.take = take;
    }
}

impl Root for MoulinRoot {
    fn public(&self) -> Vec<u8> {
        self.public.clone()
    }

    fn enter(&mut self, first: bool, domain: &Digest, members: &[Digest], me: &Digest) {
        (self.first, self.domain, self.members, self.me) = (first, *domain, members.to_vec(), *me);
        (self.enrolled, self.party, self.lead) = (None, Box::new(Party::of(NOBODY)), None);
    }

    fn others(&self) -> Vec<Digest> {
        leavers(&self.serving, &self.members)
    }

    fn knows(&self) -> bool {
        self.serving.is_some()
    }

    fn upkeep(&self) -> Option<Upkeep> {
        if self.unproven().is_some() {
            return Some(Upkeep::Prove);
        }
        if self.stale() { Some(Upkeep::Move) } else { None }
    }

    fn enrol(&mut self, order: u64, seed: &Seed) -> Option<Vec<u8>> {
        if order <= self.approved || !self.stale() || !self.members.contains(&self.me) {
            return None;
        }
        let seed = hedged(&self.lasting, seed, FOR_KEY, &order.to_be_bytes());
        let key = kem_key(&seed);
        // Calls put off the erasure after a time of quiet, so the session that the party serves ends here.
        (self.approved, self.enrolled, self.party) = (order, Some(seed), Box::new(Party::of(NOBODY)));
        self.save();
        Some(key)
    }

    fn greeting(&self) -> Vec<u8> {
        proved(&self.serving).to_be_bytes().to_vec()
    }

    fn notice(&mut self, from: &Digest, notice: &[u8]) -> Option<Said> {
        let heard = hear::<Enrolled>(&self.serving, &self.public, &mut self.heard, &self.me, from, notice);
        let (record, proof) = match heard {
            Ok(newer) => newer,
            Err(said) => return said,
        };
        // Parties end their runs on a proof, so what the running session notes says nothing.
        (self.lead, self.selector, self.spare) = (None, None, None);
        self.heard.clear();
        let order = record.order;
        self.lasting = hedged(&self.lasting, &[0; 64], AT_PROOF, &order.to_be_bytes());
        self.erase(order);
        self.serving = Some((record, Some(proof)));
        // A proof ends the enrolments of lower number, and all once the key has moved in this term.
        if self.approved <= order || !self.stale() {
            self.enrolled = None;
        }
        self.approved = self.approved.max(order);
        self.save();
        let named = self.members.contains(&self.me) && names(&self.serving, &self.me);
        Some(Said::All(if named { self.greeting() } else { notice.to_vec() }))
    }

    fn rest(&mut self) {
        (self.enrolled, self.party) = (None, Box::new(Party::of(NOBODY)));
    }

    fn opens(&self, request: &[u8]) -> bool {
        request.len() >= 8 && starts(&any_items(&request[8..]))
    }

    fn holds(&self) -> bool {
        !self.held.is_empty() || record::hands(&self.serving, &self.me, self.heard.len())
    }

    fn start(&mut self, job: &Job, barred: &[usize], seed: &Seed) -> Progress {
        // Steps start at a random number, so that no late reply counts in another session.
        self.step = get_u64(&derive(seed, [253, 0]), 0) >> 1;
        record::or_failed(self.begin(job, barred, seed))
    }

    fn take(&mut self, from: usize, reply: &[u8], seed: &Seed) -> Progress {
        let Some(lead) = &mut self.lead else { return Progress::Wait };
        if reply.len() < 8 || get_u64(reply, 0) != self.step {
            return Progress::Wait;
        }
        lead.collect(from, &reply[8..]);
        if lead.waits() { Progress::Wait } else { self.late(seed) }
    }

    fn late(&mut self, seed: &Seed) -> Progress {
        record::or_failed(self.advance(seed))
    }

    fn found(&mut self, done: Done, seed: &Seed) -> Progress {
        let Some(lead) = &self.lead else { return Progress::Failed };
        let judges = matches!(lead.phase, Phase::Judging);
        let Some((step, found)) = cores::replayed(done) else { return Progress::Wait };
        if judges && step == self.step { record::or_failed(self.again(&found, seed)) } else { Progress::Wait }
    }

    fn serve(&mut self, coordinator: usize, request: &[u8], job: &Job, seed: &Seed) -> Option<Vec<u8>> {
        if request.len() < 8 {
            return None;
        }
        let bytes = &request[8..];
        let items = get_items(bytes)?;
        if !self.admits(coordinator, &items, job) {
            return None;
        }
        // The secret moves on before a run draws its seeds, so that a request that repeats gets no dealing twice.
        if starts(&items) {
            self.lasting = hedged(&self.lasting, seed, AT_RUN, &[]);
            self.save();
        }
        let (mut reply, seed) = (request[..8].to_vec(), hedged(&self.lasting, seed, FOR_REPLY, request));
        for i in 0..items.len() {
            self.respond(coordinator, items[i].tag, items[i].of(bytes), job, &seed, &mut reply);
        }
        if pair(&items, GIVE, TAKE) && self.party.take.is_none() { None } else { Some(reply) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use moulin_core::fips::LEN_K;
    use moulin_core::pack::{Vector, len};

    #[test]
    #[cfg(feature = "mocks")]
    fn the_buffer_of_the_state_never_moves() {
        let ids: Vec<Digest> = (0..5).map(|i| [i; DIGEST]).collect();
        let states = crate::mocks::launch(&ids, 4, false).into_iter().map(|part| part.state());
        states.for_each(|state| assert_eq!(state.capacity(), state.len()));
    }

    #[test]
    #[cfg(feature = "mocks")]
    fn erased_seeds_leave_no_copy_in_the_part() {
        let ids: Vec<Digest> = (0..4).map(|i| [i; DIGEST]).collect();
        let mut parts = crate::mocks::launch(&ids, 4, false);
        let (mut part, mut later) = (Box::new(parts.remove(0)), parts.remove(0).held.remove(0));
        let kem = **later.kem;
        later.record.order = 1;
        part.held.push(later);
        (1..=2).for_each(|order| part.erase(order));
        assert!(!signer::lies_in(part.held.as_ptr(), part.held.capacity(), &kem));
        part.enter(false, &[9; DIGEST], &ids, &ids[0]);
        part.enrol(5, &[7; 64]).unwrap();
        let enrolled = ***part.enrolled.as_ref().unwrap();
        drop(part.enrolled.take());
        assert!(!signer::lies_in(&*part, 1, &enrolled));
    }

    #[test]
    fn empty_places_of_a_session_are_small() {
        let word = size_of::<usize>();
        assert!(size_of::<Party>() <= 9 * word && size_of::<Phase>() <= 3 * word);
        assert!(size_of::<Lead>() <= size_of::<Record>() + 15 * word);
    }

    #[test]
    fn vector_of_a_record() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/record.txt");
        let head =
            "Number 9, domain 1, name 2, rho 3, t 0; holder i has the identity i and the key from seed i.";
        let mut vectors = harness::Vectors::open(path, head);
        let holder = |i: u8| [vec![i; DIGEST], kem_key(&[i; 64])].concat();
        let t = vec![0; len(&[Vector::values_q(LEN_K)])];
        let head = [9u64.to_be_bytes().to_vec(), vec![1; DIGEST], vec![2; 64], vec![3; 32], t].concat();
        let bytes = [head, (0..4).flat_map(holder).collect()].concat();
        let record = Record::decode::<Enrolled>(&bytes).unwrap();
        assert_eq!(record.encode(), bytes);
        vectors.digest("record", &bytes);
        vectors.bytes("holds", &record.claim());
        vectors.bytes("description", &record.shared.committee.hash());
        vectors.finish();
    }
}
