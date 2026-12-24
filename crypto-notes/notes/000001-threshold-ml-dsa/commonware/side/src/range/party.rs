//! A member's side: it helps to make keys in the shifts of their coordinators, and echoes final headers alone.

use super::jobs::Job;
use super::kind::*;
use super::pipe::Head;
use super::{
    ENTRY, OWN, Wire, dealing_len, earlier, enrolled, enrolment, flags_a_blank, front_len, group, half, kept,
    placed, shape, shift, sound, terms,
};
use crate::card::{self, Card, Terms, on_header, statement};
use crate::ext::Mark;
use crate::nilas::Setup;
use crate::signer::{Coins, Seed, Voter};
use crate::view::{Budget, Io, View};
use chain_core::KEY;
use chain_core::bytes::{get_u64, same};
use nilas::commit::digest_from;
use range_keys::keygen::{
    self, COMPLAINT, Checked, DealEchoed, Dealt, Greeted, Joined, KeyOpened, PlanEchoed, Spared, hello,
};
use range_keys::shape::{EK_LEN, SEAL_LEN, SEED, SEED_LEN, TAG_LEN};
use range_keys::signer::Signer;
use range_keys::wire::{get_values, index, packed, seed_bytes, zero};
use range_keys::{Abort, Digest, Group, Identity, Shape, deal, decode, label};
use std::collections::BTreeMap;
use std::sync::Arc;
use zeroize::Zeroizing;

/// Keys that are kept for a coordinator, and attempts for a key.
const KEPT: usize = 3;
/// Shifts after which a session that has not ended is dropped.
const SHIFTS: u64 = 64;
/// Asks and openings that are read for an attempt. An honest coordinator sends nine at most.
const ASKS: u32 = 10;

/// The states lie in boxes, so that empty places hold few old bytes of the stack.
enum Stage {
    Enrolled,
    Greeted(Box<Greeted>),
    /// With the name of the session and this member's life, on which the seal of its dealing is tested.
    Joined(Box<Joined>, Box<Digest>, Box<Digest>),
    Dealt(Box<Dealt>),
    Checked(Box<Checked>),
    Counted(Box<DealEchoed>),
    Spared(Box<Spared>),
    Planned(Box<PlanEchoed>),
    Opened(Box<KeyOpened>),
    Made(Box<Signer>),
}

/// A session that makes a key.
struct Making {
    /// A number of this node's own, by which the result of a step finds its session.
    name: u64,
    serial: u64,
    born: u64,
    shift: u64,
    terms: Terms,
    shape: Shape,
    identity: Arc<Identity>,
    mark: Mark,
    group: Option<Arc<Group>>,
    /// The state, which is away while a step runs, and the request that is due next.
    stage: Option<Stage>,
    next: u64,
    asked: BTreeMap<u64, Vec<u8>>,
    /// The digests of this member's encapsulation keys, by dealer.
    keys: BTreeMap<usize, Digest>,
    /// Parcels for this member with their leaves, by dealer, and its own parcels, by receiver.
    parcels: BTreeMap<usize, (Digest, Vec<u8>)>,
    dealt: BTreeMap<usize, Vec<u8>>,
    left_out: Vec<u8>,
    /// When missing parcels are reported. It is set once.
    lack: Option<(u64, bool)>,
}

/// A step that is due, with all that it reads.
pub struct Step {
    me: usize,
    name: u64,
    born: u64,
    head: Head,
    terms: Terms,
    shape: Shape,
    deployment: [u8; 32],
    identity: Arc<Identity>,
    mark: Mark,
    group: Option<Arc<Group>>,
    stage: Stage,
    request: Vec<u8>,
    lasting: Box<Zeroizing<[u8; 32]>>,
    seed: Box<Zeroizing<Seed>>,
    rnd: Box<Zeroizing<[u8; 32]>>,
}

/// The result of a step.
pub struct Stepped {
    name: u64,
    born: u64,
    head: Head,
    terms: Terms,
    group: Option<Arc<Group>>,
    result: Option<(Stage, Vec<u8>)>,
    /// The request, which comes back where parcels are read from it.
    request: Vec<u8>,
}

struct Attempt {
    index: usize,
    height: u64,
    first: Vec<usize>,
    request: Vec<u8>,
    echo: Option<Vec<u8>>,
    share: Option<Vec<u8>>,
    openings: Option<Vec<u8>>,
    wanted: bool,
    charged: bool,
    /// Whether the shares of the chosen members have been tried.
    tried: bool,
    /// The members whose tags have been tested.
    tested: Vec<bool>,
    asked: u32,
}

/// The newest two strings of one kind from one member, with their indexes.
struct Heard {
    newest: Option<(u64, Vec<u8>)>,
    older: Option<(u64, Vec<u8>)>,
}

/// A share of a key with its nonces.
struct Share {
    serial: u64,
    born: u64,
    terms: Terms,
    group: Arc<Group>,
    signer: Box<Signer>,
    /// The newest attempt comes first.
    attempts: Vec<Attempt>,
    /// Tags and shares of openings, by member.
    tags: Vec<Heard>,
    shares: Vec<Heard>,
}

struct Line {
    making: Option<Box<Making>>,
    shares: Vec<Share>,
    shifts: Budget,
    /// Three generations can be open at once.
    keys: [Budget; 3],
    attempts: [Budget; 2],
}

pub struct Party {
    me: usize,
    /// The most nonces of a key.
    most: usize,
    deployment: [u8; 32],
    lasting: Box<Zeroizing<[u8; 32]>>,
    lines: Vec<Line>,
}

impl Party {
    pub fn new(me: usize, n: usize, most: usize, setup: &Setup) -> Self {
        let (deployment, lasting) = (setup.deployment, half(&setup.lasting));
        let mut lines = Vec::new();
        for _ in 0..n {
            lines.push(Line::new());
        }
        Self { me, most, deployment, lasting, lines }
    }

    pub fn runs(&self) -> usize {
        let mut count = 0;
        for i in 0..self.lines.len() {
            count += self.lines[i].shares.len() + usize::from(self.lines[i].making.is_some());
        }
        count
    }

    pub fn deadline(&self) -> Option<u64> {
        let mut first = None;
        for i in 0..self.lines.len() {
            first = earlier(first, self.lines[i].deadline());
        }
        first
    }

    /// Erases what is out of date.
    pub fn expire(&mut self, view: &View, now: u64) {
        for i in 0..self.lines.len() {
            self.lines[i].expire(view, now);
        }
    }

    /// Echoes the requests whose headers have become final.
    pub fn finalized(&mut self, view: &View, wire: &mut Wire, io: &mut Io<impl Coins>) {
        for from in 0..self.lines.len() {
            self.lines[from].finalized(view, self.me, from, wire, io);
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
    ) {
        let line = &mut self.lines[head.coordinator];
        if head.kind == ENROL {
            if line.enrol(view, voter, self.me, &self.lasting, head, &body, wire, io) {
                voter.mark().set();
            }
        } else if head.kind >= READY {
            line.sign(view, self.me, from, head, body, wire, io);
        } else if let Some(making) = &mut line.making
            && making.serial == head.serial
        {
            making.take(view, voter, self.me, self.most, from, head, body, wire, io);
        }
    }

    /// Starts the steps that are due, and reports parcels that have not come.
    pub fn plan(&mut self, view: &View, wire: &mut Wire, io: &mut Io<impl Coins>) {
        for coordinator in 0..self.lines.len() {
            self.plan_line(view, coordinator, wire, io);
        }
    }

    fn plan_line(&mut self, view: &View, coordinator: usize, wire: &mut Wire, io: &mut Io<impl Coins>) {
        if let Some(making) = &mut self.lines[coordinator].making {
            making.plan(view, self.me, coordinator, &self.deployment, &self.lasting, wire, io);
        }
    }

    pub fn done(
        &mut self,
        view: &View,
        voter: &impl Voter,
        stepped: Stepped,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        self.lines[stepped.head.coordinator].done(view, voter, self.me, stepped, wire, io);
    }
}

/// The group of the keys that a greeting lists, each behind a flag.
fn greeted(deployment: &[u8; 32], terms: &Terms, serial: u64, request: &[u8]) -> Option<Arc<Group>> {
    let mut keys = Vec::new();
    for i in 0..request.len().div_ceil(1 + KEY) {
        let (at, end) = (i * (1 + KEY), request.len().min((i + 1) * (1 + KEY)));
        keys.push(if request[at] == 1 { Some(request[at + 1..end].to_vec()) } else { None });
    }
    Some(Arc::new(group(deployment, terms, serial, &keys)?))
}

/// The digests of the keys in a member's join, with zeros at its own place.
fn digests(n: usize, me: usize, join: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..n {
        if i == me {
            out.extend_from_slice(&[0; 64]);
        } else {
            out.extend_from_slice(&key_for(me, i, join));
        }
    }
    out
}

/// The digest of the key for dealer `i` in the join of `me`.
fn key_for(me: usize, i: usize, join: &[u8]) -> Digest {
    let at = EK_LEN * if i < me { i } else { i - 1 };
    label::key(&join[at..at + EK_LEN])
}

/// The name of the session and the life that a stage holds after the join.
fn named(stage: &Stage) -> (Digest, Digest) {
    match stage {
        Stage::Joined(_, sid, life) => (**sid, **life),
        _ => ([0; 64], [0; 64]),
    }
}

/// The first four steps.
fn early(step: &Step, g: &Group, stage: Stage) -> Result<(Stage, Vec<u8>), Abort> {
    let Step { identity, request, lasting, seed, rnd, .. } = step;
    match stage {
        Stage::Enrolled => {
            let (s, r) = hello(g, step.me + 1, seed, lasting)?;
            Ok((Stage::Greeted(Box::new(s)), r))
        }
        Stage::Greeted(s) => {
            let (s, r) = s.join(g, identity, step.shape, &terms(&step.terms), request, seed, lasting, rnd)?;
            let (sid, life) = (step.session(g), digest_from(request, 64 * step.me));
            Ok((Stage::Joined(Box::new(s), Box::new(sid), Box::new(life)), r))
        }
        Stage::Joined(s, _, _) => {
            if flags_a_blank(g, &step.terms, step.head.serial, request) {
                return Err(Abort::Join);
            }
            let (s, r) = s.deal(g, request, seed, lasting, rnd)?;
            Ok((Stage::Dealt(Box::new(s)), r))
        }
        Stage::Dealt(s) => {
            let (s, r) = s.check(g, request)?;
            Ok((Stage::Checked(Box::new(s)), r))
        }
        _ => Err(Abort::Malformed),
    }
}

/// The step from a stage.
fn advance(step: &Step, g: &Group, stage: Stage) -> Result<(Stage, Vec<u8>), Abort> {
    match stage {
        Stage::Checked(s) => {
            let (s, r) = s.echo(g, &step.request)?;
            Ok((Stage::Counted(Box::new(s)), r))
        }
        Stage::Counted(s) => {
            let (s, r) = s.spares(g, &step.request)?;
            Ok((Stage::Spared(Box::new(s)), r))
        }
        Stage::Spared(s) => {
            let (s, r) = s.echo(g, &step.request)?;
            Ok((Stage::Planned(Box::new(s)), r))
        }
        Stage::Planned(s) => {
            let (s, r) = s.open(g, &step.request)?;
            Ok((Stage::Opened(Box::new(s)), r))
        }
        Stage::Opened(s) => {
            let (s, r) = s.vouch(g, &step.identity, &step.request, &step.rnd)?;
            Ok((Stage::Made(Box::new(s)), r))
        }
        stage => early(step, g, stage),
    }
}

impl Step {
    pub fn mark(&self) -> Mark {
        self.mark
    }

    /// The name of the session, at the join.
    fn session(&self, g: &Group) -> Digest {
        let (shape, terms) = (self.shape.encode(), terms(&self.terms).encode());
        label::session(&g.name(), &g.rule(), &shape, &self.request, &terms)
    }

    /// Whether the signature of this join passes.
    fn signed(&self, g: &Group, join: &[u8]) -> bool {
        let signed = label::join(&self.session(g), self.me as u8 + 1, &digests(g.n(), self.me, join));
        sound(self.identity.public_key(), &keygen::JOIN, &signed, &join[EK_LEN * (g.n() - 1)..])
    }

    /// Whether the seal of this dealing passes the test of its receivers.
    fn sealed(&self, g: &Group, sid: &Digest, life: &Digest, dealing: &[u8]) -> bool {
        let at = g.header_len();
        deal::sealed(sid, self.me + 1, life, &dealing[..at], &dealing[at..at + SEAL_LEN])
    }

    /// A one-time key or a listed key that gives no signature has met a fault. A coordinator can only unlist
    /// the second.
    fn unsigned(&self, g: &Group) -> bool {
        self.head.kind == DEAL
            || ((self.head.kind == JOIN || self.head.kind == VOUCH)
                && same(g.list().key(self.me as u8 + 1), self.identity.public_key()))
    }

    /// The result on a group, and whether signing met a fault.
    fn on(&self, g: &Group, stage: Stage) -> (Option<(Stage, Vec<u8>)>, bool) {
        let (sid, life) = named(&stage);
        let result = advance(self, g, stage);
        #[cfg(feature = "mocks")]
        let result = super::unsigned(self.head.kind, result);
        match result {
            #[allow(unused_mut)]
            Ok((Stage::Joined(s, sid, life), mut join)) => {
                #[cfg(feature = "mocks")]
                super::spoil(2, &mut join[EK_LEN * (g.n() - 1)..]);
                let faulty = !self.signed(g, &join);
                (Some((Stage::Joined(s, sid, life), join)), faulty)
            }
            #[allow(unused_mut)]
            Ok((Stage::Dealt(s), mut dealing)) => {
                #[cfg(feature = "mocks")]
                super::spoil(5, &mut dealing[g.header_len() + range_keys::shape::ONCE_LEN..]);
                let faulty = !self.sealed(g, &sid, &life, &dealing);
                (Some((Stage::Dealt(s), dealing)), faulty)
            }
            Ok(result) => (Some(result), false),
            Err(Abort::Identity) => (None, self.unsigned(g)),
            Err(_) => (None, false),
        }
    }

    /// The result, and whether signing met a fault.
    pub fn run(mut self: Box<Self>) -> (Stepped, bool) {
        let stage = std::mem::replace(&mut self.stage, Stage::Enrolled);
        let group = match self.group.take() {
            Some(group) => Some(group),
            None => greeted(&self.deployment, &self.terms, self.head.serial, &self.request),
        };
        let (result, faulty) = match &group {
            Some(g) => self.on(g, stage),
            None => (None, false),
        };
        let Step { name, born, head, terms, request, .. } = *self;
        (Stepped { name, born, head, terms, group, result, request }, faulty)
    }
}

/// Whether a state that ends at this time, on these terms, is still kept.
fn live(view: &View, now: u64, end: u64, terms: &Terms) -> bool {
    now < end && terms.generation >= view.oldest()
}

/// The place of the first share of this session.
fn find(shares: &[Share], serial: u64) -> Option<usize> {
    let mut found = None;
    for i in 0..shares.len() {
        if found.is_none() && shares[i].serial == serial {
            found = Some(i);
        }
    }
    found
}

/// Puts the newer of two neighbours first.
fn order(shares: &mut [Share], at: usize) {
    let (a, b) = (&shares[at], &shares[at + 1]);
    if a.terms.generation < b.terms.generation
        || (a.terms.generation == b.terms.generation && a.born < b.born)
    {
        shares.swap(at, at + 1);
    }
}

/// Whether the share at this place was never asked to sign, and a younger one serves its generation.
fn spare(shares: &[Share], at: usize, generation: u64) -> bool {
    let of = shares[at].terms.generation;
    let mut younger = of == generation;
    for i in 0..at {
        younger |= shares[i].terms.generation == of;
    }
    shares[at].attempts.is_empty() && younger
}

fn unheard(n: usize) -> Vec<Heard> {
    let mut out = Vec::new();
    for _ in 0..n {
        out.push(Heard { newest: None, older: None });
    }
    out
}

impl Line {
    fn new() -> Self {
        let keys = [Budget::default(), Budget::default(), Budget::default()];
        let attempts = [Budget::default(), Budget::default()];
        Self { making: None, shares: Vec::new(), shifts: Budget::default(), keys, attempts }
    }

    fn deadline(&self) -> Option<u64> {
        let Some(making) = &self.making else { return None };
        match &making.lack {
            Some((at, false)) => Some(*at),
            _ => None,
        }
    }

    fn makes(&self, serial: u64) -> bool {
        match &self.making {
            Some(making) => making.serial == serial,
            None => false,
        }
    }

    fn expire(&mut self, view: &View, now: u64) {
        if let Some(making) = &self.making
            && !(live(view, now, making.born + view.config.life / 4, &making.terms)
                && shift(view) <= making.shift + SHIFTS)
        {
            self.making = None;
        }
        for share in std::mem::take(&mut self.shares) {
            if live(view, now, share.born + view.config.life, &share.terms) {
                self.shares.push(share);
            }
        }
    }

    fn finalized(&mut self, view: &View, me: usize, from: usize, wire: &mut Wire, io: &mut Io<impl Coins>) {
        for i in 0..self.shares.len() {
            self.shares[i].finalized(view, me, from, &mut self.attempts, wire, io);
        }
    }

    /// A step of signing goes to the share of its session.
    fn sign(
        &mut self,
        view: &View,
        me: usize,
        from: usize,
        head: Head,
        body: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        match find(&self.shares, head.serial) {
            Some(at) => self.shares[at].take(view, me, from, head, body, &mut self.attempts, wire, io),
            None => {
                if head.kind == READY && !self.makes(head.serial) {
                    wire.send(&[from], head.with(GONE, 0), Vec::new(), io);
                }
            }
        }
    }

    /// The rule for new keys: in a shift of the coordinator within one of the chain's shift, two at most, on
    /// terms of the running term, and a few for each generation.
    fn admits(&mut self, view: &View, head: Head, terms: &Terms) -> bool {
        let slot = (terms.generation % 3) as usize;
        if head.about.abs_diff(shift(view)) > 1
            || card::coordinator(view.n, head.about) != head.coordinator
            || !view.admits(head.coordinator, terms)
            || !self.keys.as_mut_slice()[slot].has(terms.generation, view.config.ranges.keys)
            || !self.shifts.take(head.about, 2)
        {
            return false;
        }
        self.keys.as_mut_slice()[slot].take(terms.generation, view.config.ranges.keys);
        true
    }

    /// Joins a new session if the rule allows it. It is true if signing met a fault.
    fn enrol(
        &mut self,
        view: &View,
        voter: &impl Voter,
        me: usize,
        lasting: &[u8; 32],
        head: Head,
        body: &[u8],
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> bool {
        if body.len() != 8 || self.makes(head.serial) {
            return false;
        }
        let terms =
            Terms { domain: view.domain, coordinator: head.coordinator, generation: get_u64(body, 0) };
        if !self.admits(view, head, &terms) {
            return false;
        }
        let Some(identity) = session_key(&io.seed(), lasting, &terms, head.serial) else {
            return false;
        };
        let named = enrolment(&terms, head.serial, identity.public_key());
        let Some(own) = own(&identity, &placed(&named, me), &half(&io.seed())) else {
            return true;
        };
        let Some(vote) = voter.sign(&named) else {
            return false;
        };
        let mut entry = identity.public_key().to_vec();
        entry.extend_from_slice(&vote);
        entry.extend_from_slice(&own);
        wire.send(&[head.coordinator], head.with(REPLY + ENROL, 0), entry, io);
        if let Some(old) = &self.making {
            wire.pipe.cancel(head.coordinator, old.serial);
        }
        self.making = Some(Box::new(Making::new(view, head, terms, identity, voter.mark(), io)));
        false
    }

    /// Makes room for a share of this generation. A share that was never asked to sign goes first, if a younger
    /// one serves its generation.
    fn make_room(&mut self, generation: u64) {
        if self.shares.len() == KEPT {
            order(&mut self.shares, 0);
            order(&mut self.shares, 1);
            order(&mut self.shares, 0);
            let mut out = KEPT - 1;
            for at in 0..KEPT {
                if spare(&self.shares, at, generation) {
                    out = at;
                }
            }
            self.shares.remove(out);
        }
    }

    /// Keeps a finished key, and vouches for its card.
    fn keep(&mut self, view: &View, voter: &impl Voter, share: Share) -> Vec<u8> {
        let key = share.signer.public_key().to_vec();
        let card = Card { terms: share.terms.clone(), members: view.n, signers: Vec::new(), key };
        self.make_room(share.terms.generation);
        let mut older = std::mem::take(&mut self.shares);
        self.shares.push(share);
        self.shares.append(&mut older);
        vouch(voter, &card)
    }

    /// The session with this name leaves its place.
    fn claim(&mut self, name: u64) -> Option<Box<Making>> {
        match &self.making {
            Some(making) if making.name == name => self.making.take(),
            _ => None,
        }
    }

    fn done(
        &mut self,
        view: &View,
        voter: &impl Voter,
        me: usize,
        stepped: Stepped,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        let Stepped { name, born, head, terms, group, result, request } = stepped;
        let making = self.claim(name);
        let (Some(group), Some((stage, reply))) = (group, result) else {
            return;
        };
        if group.n() != view.n {
            return;
        }
        let stage = match stage {
            // A finished key is kept, even if the next session has begun.
            Stage::Made(signer) => {
                let (attempts, tags, shares) = (Vec::new(), unheard(view.n), unheard(view.n));
                let share = Share { serial: head.serial, born, terms, group, signer, attempts, tags, shares };
                let vouch = self.keep(view, voter, share);
                return wire.send(&[head.coordinator], head.with(REPLY + VOUCH, 0), vouch, io);
            }
            stage => stage,
        };
        self.go_on(making, me, head, group, stage, &request, reply, wire, io);
    }

    /// The session takes its next state, if it is still here.
    fn go_on(
        &mut self,
        making: Option<Box<Making>>,
        me: usize,
        head: Head,
        group: Arc<Group>,
        stage: Stage,
        request: &[u8],
        reply: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        if let Some(mut making) = making {
            let reply = making.after(&group, me, head, request, reply, wire, io);
            wire.send(&[head.coordinator], head.with(REPLY + head.kind, 0), reply, io);
            (making.group, making.stage, making.next) = (Some(group), Some(stage), head.kind + 1);
            self.making = Some(making);
        }
    }
}

/// The key of a session. The lasting secret enters it, so that a weak source of seeds alone shows nothing.
fn session_key(fresh: &Seed, lasting: &[u8; 32], terms: &Terms, serial: u64) -> Option<Identity> {
    let mut seed = Zeroizing::new([0; 32]);
    let draw = mldsa::Xof::labelled(b"side-signer/session-key").with(fresh).with(lasting);
    draw.with(&enrolment(terms, serial, &[])).finish().squeeze(&mut *seed);
    Identity::from_seed(mldsa::Set::MlDsa65, &seed)
}

/// The session key's signature on its place, if it passes.
fn own(identity: &Identity, placed: &[u8], rnd: &[u8; 32]) -> Option<Vec<u8>> {
    #[allow(unused_mut)]
    let mut own = identity.sign(OWN, placed, rnd).ok()?;
    #[cfg(feature = "mocks")]
    super::spoil(1, &mut own);
    if sound(identity.public_key(), OWN, placed, &own) { Some(own) } else { None }
}

/// The vote key's vouch for a card, or no bytes.
fn vouch(voter: &impl Voter, card: &Card) -> Vec<u8> {
    let Some(card) = card.encode() else {
        return Vec::new();
    };
    voter.sign(&statement(card::VOUCH, &card::digest(&card))).unwrap_or_default()
}

/// Each key of a greeting, behind a flag that says whether its signatures pass.
fn tested(voter: &impl Voter, terms: &Terms, serial: u64, n: usize, body: &[u8]) -> Vec<u8> {
    let mut keys = Vec::new();
    for i in 0..n {
        let entry = &body[8 + ENTRY * i..8 + ENTRY * (i + 1)];
        keys.push(u8::from(enrolled(voter, terms, serial, i, entry)));
        keys.extend_from_slice(&entry[..KEY]);
    }
    keys
}

/// The dealers whose fronts are shown and count, each with the place of its front.
fn shown(n: usize, len: usize, me: usize, left_out: &[u8], fronts: &[u8]) -> Vec<(usize, usize)> {
    let (mut out, mut at) = (Vec::new(), n);
    for i in 0..n {
        if fronts[i] == 1 && len <= fronts.len() - at {
            if i != me && !left_out.contains(&(i as u8)) {
                out.push((i, at));
            }
            at += len;
        }
    }
    out
}

/// Whether the parcel of a dealer is in hand and gives this leaf.
fn holds(parcels: &BTreeMap<usize, (Digest, Vec<u8>)>, dealer: usize, leaf: &[u8]) -> bool {
    match parcels.get(&dealer) {
        Some((got, _)) => same(got, leaf),
        None => false,
    }
}

/// The shown dealers whose parcels are missing or miss their leaves.
fn lacking(
    shown: &[(usize, usize)],
    me: usize,
    fronts: &[u8],
    parcels: &BTreeMap<usize, (Digest, Vec<u8>)>,
) -> Vec<u8> {
    let mut out = Vec::new();
    for k in 0..shown.len() {
        let (i, at) = (shown[k].0, shown[k].1);
        if !holds(parcels, i, &fronts[at + 128 + 64 * me..at + 192 + 64 * me]) {
            out.push(i as u8);
        }
    }
    out
}

/// A flag for each member, then each shown front with its parcel.
fn joined(
    n: usize,
    len: usize,
    shown: &[(usize, usize)],
    fronts: &[u8],
    parcels: &BTreeMap<usize, (Digest, Vec<u8>)>,
) -> Vec<u8> {
    let mut request = vec![0; n];
    for k in 0..shown.len() {
        let (i, at) = (shown[k].0, shown[k].1);
        request[i] = 1;
        request.extend_from_slice(&fronts[at..at + len]);
        request.extend_from_slice(&parcels[&i].1);
    }
    request
}

impl Making {
    fn new(
        view: &View,
        head: Head,
        terms: Terms,
        identity: Identity,
        mark: Mark,
        io: &mut Io<impl Coins>,
    ) -> Self {
        Making {
            name: io.serial(),
            serial: head.serial,
            born: io.now,
            shift: head.about,
            terms,
            shape: shape(view, 1),
            identity: Arc::new(identity),
            mark,
            group: None,
            stage: Some(Stage::Enrolled),
            next: HELLO,
            asked: BTreeMap::new(),
            keys: BTreeMap::new(),
            parcels: BTreeMap::new(),
            dealt: BTreeMap::new(),
            left_out: Vec::new(),
            lack: None,
        }
    }

    fn take(
        &mut self,
        view: &View,
        voter: &impl Voter,
        me: usize,
        most: usize,
        from: usize,
        head: Head,
        body: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        if head.kind == PARCEL {
            self.parcel(me, from, false, body);
        } else if head.kind == RELAY {
            self.parcel(me, head.about as usize, true, body);
        } else if head.kind == FETCH {
            if let Some(parcel) = self.dealt.remove(&(head.about as usize)) {
                wire.send(&[from], head.with(SUPPLY, (me as u64) << 8 | head.about), parcel, io);
            }
        } else if head.kind == LEAVE {
            self.left_out = body;
        } else if head.kind == HELLO {
            self.greet(view, voter, most, &body);
        } else {
            self.file(head.kind, body);
        }
    }

    /// Takes a parcel of the right length until the check. Only a relayed one replaces another.
    fn parcel(&mut self, me: usize, dealer: usize, relayed: bool, body: Vec<u8>) {
        if let (Some(key), Some(group)) = (self.keys.get(&dealer), &self.group)
            && self.next <= FRONTS
            && body.len() == deal::parcel_len(group, &self.shape, dealer + 1, me + 1)
            && (relayed || !self.parcels.contains_key(&dealer))
        {
            let leaf = label::leaf(key, &body);
            self.parcels.insert(dealer, (leaf, body));
        }
    }

    /// The keys of the list need the signatures of vote keys, which are tested here.
    fn greet(&mut self, view: &View, voter: &impl Voter, most: usize, body: &[u8]) {
        if self.next != HELLO || body.len() != 8 + view.n * ENTRY {
            return;
        }
        let count = get_u64(body, 0);
        if self.stage.is_some() && 1 <= count && count <= most as u64 {
            let keys = tested(voter, &self.terms, self.serial, view.n, body);
            self.shape.nonces = count as usize;
            self.asked.insert(HELLO, keys);
        }
    }

    /// The first request of each coming step stands.
    fn file(&mut self, kind: u64, body: Vec<u8>) {
        if JOIN <= kind && kind <= VOUCH && kind >= self.next && !self.asked.contains_key(&kind) {
            self.asked.insert(kind, body);
        }
    }

    /// Starts the step that is due.
    fn plan(
        &mut self,
        view: &View,
        me: usize,
        coordinator: usize,
        deployment: &[u8; 32],
        lasting: &Zeroizing<[u8; 32]>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        if self.stage.is_none() {
            return;
        }
        let head = Head { coordinator, serial: self.serial, kind: self.next, about: 0 };
        let request = if self.next == FRONTS {
            self.assemble(view, me, head, wire, io)
        } else {
            self.asked.remove(&head.kind)
        };
        if let Some(request) = request
            && let Some(stage) = self.stage.take()
        {
            wire.work.push(Job::Step(Box::new(Step {
                me,
                name: self.name,
                born: self.born,
                head,
                terms: self.terms.clone(),
                shape: self.shape,
                deployment: *deployment,
                identity: self.identity.clone(),
                mark: self.mark,
                group: self.group.clone(),
                stage,
                request,
                lasting: kept(lasting),
                seed: kept(&io.seed()),
                rnd: half(&io.seed()),
            })));
        }
    }

    /// The request of the check, once each front has a parcel that matches its leaf.
    fn assemble(
        &mut self,
        view: &View,
        me: usize,
        head: Head,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Option<Vec<u8>> {
        let (missing, request) = self.gather(me)?;
        if !missing.is_empty() {
            self.report(view, head, missing, wire, io);
            return None;
        }
        self.lack = None;
        self.asked.remove(&FRONTS);
        Some(request)
    }

    /// The dealers whose parcels are missing, or if none is, the request.
    fn gather(&self, me: usize) -> Option<(Vec<u8>, Vec<u8>)> {
        let (Some(group), Some(fronts)) = (&self.group, self.asked.get(&FRONTS)) else {
            return None;
        };
        let (n, len) = (group.n(), front_len(group, &self.shape));
        if fronts.len() < n {
            return None;
        }
        let shown = shown(n, len, me, &self.left_out, fronts);
        let missing = lacking(&shown, me, fronts, &self.parcels);
        if !missing.is_empty() {
            return Some((missing, Vec::new()));
        }
        Some((missing, joined(n, len, &shown, fronts, &self.parcels)))
    }

    /// Reports missing parcels once, after a wait.
    fn report(
        &mut self,
        view: &View,
        head: Head,
        missing: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        let (at, told) = match self.lack {
            Some(lack) => lack,
            None => (io.now + view.config.root_wait, false),
        };
        let due = io.now >= at;
        self.lack = Some((at, due || told));
        if due && !told {
            wire.send(&[head.coordinator], head.with(LACK, 0), missing, io);
        }
    }

    /// What a step leaves to do beside its reply, and the part of the reply that goes to the coordinator.
    fn after(
        &mut self,
        group: &Group,
        me: usize,
        head: Head,
        request: &[u8],
        mut reply: Vec<u8>,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Vec<u8> {
        if head.kind == JOIN {
            self.note_keys(group.n(), me, &reply);
        } else if head.kind == DEAL {
            self.hand_out(group, me, head, request, &reply, wire, io);
            reply.truncate(dealing_len(group, &self.shape));
        } else if head.kind == FRONTS {
            self.back_up(group.n(), me, head, &reply, wire, io);
        } else if head.kind == COUNT {
            self.dealt.clear();
        }
        reply
    }

    fn note_keys(&mut self, n: usize, me: usize, join: &[u8]) {
        self.keys = BTreeMap::new();
        for i in 0..n {
            if i != me {
                self.keys.insert(i, key_for(me, i, join));
            }
        }
    }

    /// Sends each parcel of a dealing to its receiver.
    fn hand_out(
        &mut self,
        group: &Group,
        me: usize,
        head: Head,
        request: &[u8],
        dealing: &[u8],
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        let mut at = dealing_len(group, &self.shape);
        for to in 0..group.n() {
            if to != me && request[to] == 1 {
                let end = at + deal::parcel_len(group, &self.shape, me + 1, to + 1);
                wire.send(&[to], head.with(PARCEL, 0), dealing[at..end].to_vec(), io);
                self.dealt.insert(to, dealing[at..end].to_vec());
                at = end;
            }
        }
    }

    /// Sends the coordinator the parcel behind each complaint.
    fn back_up(
        &mut self,
        n: usize,
        me: usize,
        head: Head,
        verdicts: &[u8],
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        for dealer in 0..n {
            if verdicts[dealer] == COMPLAINT {
                let parcel = self.give_up(dealer);
                wire.send(&[head.coordinator], head.with(SUPPLY, (dealer << 8 | me) as u64), parcel, io);
            }
        }
        self.parcels.clear();
    }

    fn give_up(&mut self, dealer: usize) -> Vec<u8> {
        match self.parcels.remove(&dealer) {
            Some((_, parcel)) => parcel,
            None => Vec::new(),
        }
    }
}

fn names(entry: &Option<(u64, Vec<u8>)>, index: u64) -> bool {
    match entry {
        Some((at, _)) => *at == index,
        None => false,
    }
}

impl Heard {
    fn has(&self, index: u64) -> bool {
        names(&self.newest, index) || names(&self.older, index)
    }

    /// Takes the string if it is the first for its index.
    fn hear(&mut self, index: u64, bytes: &[u8]) -> bool {
        let new = !self.has(index);
        if new {
            self.older = self.newest.take();
            self.newest = Some((index, bytes.to_vec()));
        }
        new
    }

    /// The string for this index, or no bytes.
    fn get(&self, index: u64) -> Vec<u8> {
        match (&self.newest, &self.older) {
            (Some((at, bytes)), _) if *at == index => bytes.clone(),
            (_, Some((at, bytes))) if *at == index => bytes.clone(),
            _ => Vec::new(),
        }
    }
}

/// The members that a request names, if they rise and lie below `n`.
fn chosen(named: &[u8], n: usize) -> Option<Vec<usize>> {
    let (mut first, mut good) = (Vec::new(), true);
    for j in 0..named.len() {
        good &= usize::from(named[j]) < n && (j == 0 || named[j - 1] < named[j]);
        first.push(usize::from(named[j]));
    }
    if good { Some(first) } else { None }
}

/// The place of the first attempt on this index.
fn attempt_on(attempts: &[Attempt], index: u64) -> Option<usize> {
    let mut found = None;
    for i in 0..attempts.len() {
        if found.is_none() && attempts[i].index as u64 == index {
            found = Some(i);
        }
    }
    found
}

/// Takes the tags that a coordinator relays, but for blanks.
fn hear_all(heard: &mut [Heard], index: u64, tags: &[u8]) {
    for i in 0..heard.len().min(tags.len() / TAG_LEN) {
        let tag = &tags[TAG_LEN * i..TAG_LEN * (i + 1)];
        if !zero(tag) {
            heard[i].hear(index, tag);
        }
    }
}

/// The members but one.
fn without(members: &[usize], one: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..members.len() {
        if members[i] != one {
            out.push(members[i]);
        }
    }
    out
}

fn send_tags(echo: &[u8], me: usize, head: Head, wire: &mut Wire, io: &mut Io<impl Coins>) {
    for to in 0..echo.len() / TAG_LEN {
        if to != me {
            wire.send(&[to], head, echo[TAG_LEN * to..TAG_LEN * (to + 1)].to_vec(), io);
        }
    }
}

/// The values of the shares of these members, if all are in and well formed.
fn rows(first: &[usize], shares: &[Heard], index: u64, count: usize) -> Option<Vec<Vec<u32>>> {
    let (mut rows, mut all) = (Vec::new(), true);
    for j in 0..first.len() {
        match get_values(&shares[first[j]].get(index), count) {
            Ok(row) => rows.push(row),
            Err(_) => all = false,
        }
    }
    if all { Some(rows) } else { None }
}

/// The openings that the shares of the `d` chosen members give.
fn interpolate(first: &[usize], rows: &[Vec<u32>], d: usize) -> Vec<u8> {
    let mut points = Vec::new();
    for j in 0..first.len() {
        points.push(first[j] as u32 + 1);
    }
    let values = decode::at_zero(&points, rows, d);
    let mut out = Vec::new();
    for j in 0..d {
        out.extend_from_slice(&seed_bytes(&values, SEED * j));
    }
    out
}

impl Attempt {
    /// Whether a message of this kind may be read. Asks and openings are counted.
    fn reads(&mut self, kind: u64) -> bool {
        if kind != ASK && kind != OPENED {
            return true;
        }
        if self.asked == ASKS {
            return false;
        }
        (self.asked, self.tested) = (self.asked + 1, vec![false; self.tested.len()]);
        true
    }

    /// Takes the flag and the `d` openings that the coordinator sends.
    fn open(&mut self, kind: u64, d: usize, body: &[u8]) {
        if kind == OPENED {
            (self.wanted, self.openings) = (body[0] == 1, Some(body[1..1 + SEED_LEN * d].to_vec()));
        }
    }

    /// The request with the tags in hand. Tags are tested again only for a new sender, or on a request of the
    /// coordinator.
    fn tags(&mut self, quorum: usize, heard: &[Heard]) -> Option<Vec<u8>> {
        let (index, mut senders, mut new) = (self.index as u64, 0, false);
        for i in 0..heard.len() {
            if heard[i].has(index) {
                senders += 1;
                new |= !self.tested[i];
            }
        }
        if senders + 1 < quorum || !new {
            return None;
        }
        let mut request = self.request[..4].to_vec();
        for i in 0..heard.len() {
            if heard[i].has(index) {
                self.tested[i] = true;
                request.extend_from_slice(&heard[i].get(index));
            } else {
                request.extend_from_slice(&[0; TAG_LEN]);
            }
        }
        Some(request)
    }

    /// The openings from the coordinator, or once from the shares of the chosen members.
    fn openings(&mut self, me: usize, d: usize, shares: &[Heard]) -> Option<Vec<u8>> {
        if self.openings.is_some() {
            return self.openings.take();
        }
        if !self.first.contains(&me) || self.charged || self.tried {
            return None;
        }
        let rows = rows(&self.first, shares, self.index as u64, SEED * d)?;
        self.tried = true;
        Some(interpolate(&self.first, &rows, d))
    }

    /// Whether the response is asked for, or due from a chosen member.
    fn wants(&self, me: usize) -> bool {
        self.wanted || self.first.contains(&me) && !self.charged
    }

    /// The request to answer on these openings, and whether it asks for the response.
    fn answer(&self, me: usize, openings: &[u8]) -> Option<(Vec<u8>, bool)> {
        let want = self.wants(me);
        if !want && self.charged {
            return None;
        }
        let mut request = self.request[..4].to_vec();
        request.push(u8::from(want));
        request.extend_from_slice(openings);
        Some((request, want))
    }

    fn answered(
        &mut self,
        want: bool,
        result: Result<Vec<u8>, Abort>,
        head: Head,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        match result {
            Ok(response) => {
                (self.charged, self.wanted) = (true, false);
                if want {
                    wire.send(&[head.coordinator], head.with(RESPONSE, head.about), response, io);
                }
            }
            Err(Abort::Budget) => {
                self.charged = true;
                wire.send(&[head.coordinator], head.with(GONE, 0), Vec::new(), io);
            }
            Err(_) => {}
        }
    }

    /// Answers an ask with the echo, and with the share of the openings if it is made.
    fn tell(&self, to: usize, head: Head, wire: &mut Wire, io: &mut Io<impl Coins>) {
        if head.kind == ASK
            && let Some(echo) = &self.echo
        {
            let mut state = echo.clone();
            if let Some(share) = &self.share {
                state.extend_from_slice(share);
            }
            wire.send(&[to], head.with(STATE, head.about), state, io);
        }
    }
}

impl Share {
    fn finalized(
        &mut self,
        view: &View,
        me: usize,
        from: usize,
        budgets: &mut [Budget],
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        for at in 0..self.attempts.len() {
            self.advance(view, me, from, at, budgets, wire, io);
        }
    }

    /// Opens an attempt on a new index, and forgets the oldest beyond those that are kept.
    fn ready(&mut self, n: usize, height: u64, body: &[u8]) -> bool {
        let d = self.group.f() + 1;
        if body.len() < d {
            return false;
        }
        let (Some(first), Ok(index)) = (chosen(&body[..d], n), index(&body[d..])) else {
            return false;
        };
        if attempt_on(&self.attempts, index as u64).is_some() {
            return false;
        }
        let mut older = std::mem::take(&mut self.attempts);
        self.attempts.push(Attempt {
            index,
            height,
            first,
            request: body[d..].to_vec(),
            echo: None,
            share: None,
            openings: None,
            wanted: false,
            charged: false,
            tried: false,
            tested: vec![false; n],
            asked: 0,
        });
        self.attempts.append(&mut older);
        if self.attempts.len() > KEPT {
            let old = self.attempts.remove(KEPT);
            self.signer.forget(old.index);
        }
        true
    }

    /// Takes tags and shares. It is false if the message brings nothing.
    fn hear(&mut self, from: usize, head: Head, body: &[u8]) -> bool {
        let d = self.group.f() + 1;
        if head.kind == TAG {
            body.len() == TAG_LEN && self.tags[from].hear(head.about, body)
        } else if head.kind == SHARE {
            body.len() == packed(SEED * d) && self.shares[from].hear(head.about, body)
        } else if head.kind == ASK {
            hear_all(&mut self.tags, head.about, body);
            true
        } else if head.kind == OPENED && body.len() > SEED_LEN * d {
            hear_all(&mut self.tags, head.about, &body[1 + SEED_LEN * d..]);
            true
        } else {
            false
        }
    }

    fn take(
        &mut self,
        view: &View,
        me: usize,
        from: usize,
        head: Head,
        body: Vec<u8>,
        budgets: &mut [Budget],
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        if head.kind == READY {
            if self.ready(view.n, head.about, &body) {
                self.advance(view, me, from, 0, budgets, wire, io);
            }
            return;
        }
        let Some(at) = attempt_on(&self.attempts, head.about) else {
            self.hear(from, head, &body);
            return;
        };
        if self.attempts[at].reads(head.kind) && self.hear(from, head, &body) {
            self.attempts[at].open(head.kind, self.group.f() + 1, &body);
            self.advance(view, me, head.coordinator, at, budgets, wire, io);
            self.attempts[at].tell(from, head, wire, io);
        }
    }

    /// Takes an attempt as far as it can go: echo, hold, answer.
    fn advance(
        &mut self,
        view: &View,
        me: usize,
        coordinator: usize,
        at: usize,
        budgets: &mut [Budget],
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        let head =
            Head { coordinator, serial: self.serial, kind: TAG, about: self.attempts[at].index as u64 };
        if self.echo(view, me, head, at, budgets, wire, io) && self.hold(me, head, at, wire, io) {
            self.answer(me, head, at, wire, io);
        }
    }

    /// The approval rule: the message names the header that this node holds as final. It is true once the echo is
    /// made.
    fn echo(
        &mut self,
        view: &View,
        me: usize,
        head: Head,
        at: usize,
        budgets: &mut [Budget],
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> bool {
        if self.attempts[at].echo.is_some() {
            return true;
        }
        let (height, index) = (self.attempts[at].height, self.attempts[at].index);
        let slot = height / view.n as u64;
        let Some(header) = view.header(height) else {
            return false;
        };
        if !self.terms.cover(view.n, view.config.slots, height, &view.domain)
            || !budgets[(slot % 2) as usize].has(slot, view.config.attempts)
        {
            return false;
        }
        let request = &self.attempts[at].request;
        let Ok(echo) = self.signer.echo(&self.group, request, index, &[], &on_header(&header)) else {
            return false;
        };
        budgets[(slot % 2) as usize].take(slot, view.config.attempts);
        send_tags(&echo, me, head, wire, io);
        self.attempts[at].echo = Some(echo);
        true
    }

    /// Holds the request on the tags of a quorum, and sends the share of the openings if chosen. It is true once the
    /// share is made.
    fn hold(&mut self, me: usize, head: Head, at: usize, wire: &mut Wire, io: &mut Io<impl Coins>) -> bool {
        if self.attempts[at].share.is_some() {
            return true;
        }
        let Some(request) = self.attempts[at].tags(self.group.quorum(), &self.tags) else {
            return false;
        };
        let Ok(share) = self.signer.open(&self.group, &request) else {
            return false;
        };
        if self.attempts[at].first.contains(&me) {
            let mut to = without(&self.attempts[at].first, head.coordinator);
            to.push(head.coordinator);
            wire.send(&to, head.with(SHARE, head.about), share.clone(), io);
        }
        self.attempts[at].share = Some(share);
        true
    }

    /// Tests openings, charges the index, and responds if chosen or asked.
    fn answer(&mut self, me: usize, head: Head, at: usize, wire: &mut Wire, io: &mut Io<impl Coins>) {
        let Some(openings) = self.attempts[at].openings(me, self.group.f() + 1, &self.shares) else {
            return;
        };
        if let Some((request, want)) = self.attempts[at].answer(me, &openings) {
            let result = self.signer.answer(&self.group, &request);
            self.attempts[at].answered(want, result, head, wire, io);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_places_of_a_session_are_small() {
        let word = size_of::<usize>();
        assert!(size_of::<Stage>() <= 4 * word && size_of_val(&Line::new().making) == word);
    }

    #[test]
    fn the_secrets_of_a_step_lie_in_boxes() {
        fn place<T>(_: fn(&Step) -> &T) -> usize {
            size_of::<T>()
        }
        let places = [place(|step| &step.lasting), place(|step| &step.seed), place(|step| &step.rnd)];
        assert_eq!(places, [size_of::<usize>(); 3]);
    }
}
