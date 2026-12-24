//! A member's side: it helps to make keys in the shifts of their coordinators, and echoes final headers alone.

use super::kind::*;
use super::pipe::Head;
use super::{
    ENTRY, OWN, Wire, enrolled, enrolment, flags_a_blank, front_len, group, half, shape, shift, sound, terms,
};
use crate::card::{self, Card, Terms, on_header, statement};
use crate::ext::{Mark, Work};
use crate::nilas::Setup;
use crate::signer::{Coins, Voter};
use crate::view::{Budget, Io, View};
use chain_core::KEY;
use chain_core::bytes::get_u64;
use range_keys::keygen::{
    self, COMPLAINT, Checked, DealEchoed, Dealt, Greeted, Joined, KeyOpened, PlanEchoed, Spared, hello,
};
use range_keys::shape::{EK_LEN, SEAL_LEN, SEED, SEED_LEN, TAG_LEN};
use range_keys::signer::Signer;
use range_keys::wire::{get_values, index, packed, seed_bytes};
use range_keys::{Abort, Digest, Group, Identity, Shape, deal, decode, label};
use std::cmp::Reverse;
use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

use zeroize::Zeroizing;

/// Keys that are kept for a coordinator, and attempts for a key.
const KEPT: usize = 3;
/// Shifts after which a session that has not ended is dropped.
const SHIFTS: u64 = 64;
/// Asks and openings that are read for an attempt. An honest coordinator sends nine at most.
const ASKS: u32 = 10;

enum Stage {
    Enrolled,
    Greeted(Greeted),
    Joined(Joined, Vec<u8>),
    Dealt(Dealt),
    Checked(Checked),
    Counted(DealEchoed),
    Spared(Spared),
    Planned(PlanEchoed),
    Opened(KeyOpened),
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
    tested: u128,
    asked: u32,
}

type Heard = VecDeque<(u64, Vec<u8>)>;

/// A share of a key with its nonces.
struct Share {
    serial: u64,
    born: u64,
    terms: Terms,
    group: Arc<Group>,
    signer: Box<Signer>,
    attempts: VecDeque<Attempt>,
    /// The newest two tags and shares of openings from each member, with their indexes.
    heard: BTreeMap<(u64, usize), Heard>,
}

#[derive(Default)]
struct Line {
    making: Option<Making>,
    shares: VecDeque<Share>,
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
    lasting: Zeroizing<[u8; 32]>,
    lines: Vec<Line>,
}

impl Party {
    pub fn new(me: usize, n: usize, most: usize, setup: &Setup) -> Self {
        let (deployment, lasting) = (setup.deployment, half(&setup.lasting));
        Self { me, most, deployment, lasting, lines: (0..n).map(|_| Line::default()).collect() }
    }

    pub fn runs(&self) -> usize {
        self.lines.iter().map(|line| line.shares.len() + usize::from(line.making.is_some())).sum()
    }

    pub fn deadline(&self) -> Option<u64> {
        let lacks = self.lines.iter().filter_map(|line| line.making.as_ref()?.lack);
        lacks.filter(|(_, told)| !told).map(|(at, _)| at).min()
    }

    /// Erases what is out of date.
    pub fn expire(&mut self, view: &View, now: u64) {
        let live = |end: u64, terms: &Terms| now < end && terms.generation >= view.oldest();
        for line in &mut self.lines {
            line.making = line.making.take().filter(|making| {
                live(making.born + view.config.life / 4, &making.terms)
                    && shift(view) <= making.shift + SHIFTS
            });
            line.shares.retain(|share| live(share.born + view.config.life, &share.terms));
        }
    }

    /// Echoes the requests whose headers have become final.
    pub fn finalized(&mut self, view: &View, wire: &mut Wire, io: &mut Io<impl Coins>) {
        for (from, line) in self.lines.iter_mut().enumerate() {
            for share in &mut line.shares {
                for at in 0..share.attempts.len() {
                    share.advance(view, self.me, from, at, &mut line.attempts, wire, io);
                }
            }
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
        let (me, line) = (self.me, &mut self.lines[head.coordinator]);
        if head.kind == ENROL {
            return line.enrol(view, voter, me, &self.lasting, head, &body, wire, io);
        }
        if head.kind >= READY {
            match line.shares.iter_mut().find(|share| share.serial == head.serial) {
                Some(share) => share.take(view, me, from, head, body, &mut line.attempts, wire, io),
                None if line.making.as_ref().is_some_and(|making| making.serial == head.serial) => {}
                None if head.kind == READY => wire.send([from], head.with(GONE, 0), Vec::new(), io),
                None => {}
            }
            return;
        }
        let Some(making) = line.making.as_mut().filter(|making| making.serial == head.serial) else {
            return;
        };
        match head.kind {
            PARCEL | RELAY if making.next <= FRONTS => {
                let dealer = if head.kind == PARCEL { from } else { head.about as usize };
                if let (Some(key), Some(group)) = (making.keys.get(&dealer), &making.group)
                    && body.len() == deal::parcel_len(group, &making.shape, dealer + 1, me + 1)
                    && (head.kind == RELAY || !making.parcels.contains_key(&dealer))
                {
                    making.parcels.insert(dealer, (label::leaf(key, &body), body));
                }
            }
            FETCH => {
                if let Some(parcel) = making.dealt.remove(&(head.about as usize)) {
                    wire.send([from], head.with(SUPPLY, (me as u64) << 8 | head.about), parcel, io);
                }
            }
            LEAVE => making.left_out = body,
            HELLO if making.next == HELLO && body.len() == 8 + view.n * ENTRY => {
                let count = get_u64(&body, 0);
                if making.stage.is_none() || !(1..=self.most as u64).contains(&count) {
                    return;
                }
                // The keys of the list need the signatures of vote keys, which are tested here.
                let mut keys = Vec::new();
                for (i, entry) in body[8..].chunks(ENTRY).enumerate() {
                    keys.push(u8::from(enrolled(voter, &making.terms, head.serial, i, entry)));
                    keys.extend_from_slice(&entry[..KEY]);
                }
                making.shape.nonces = count as usize;
                making.asked.insert(HELLO, keys);
            }
            kind @ JOIN..=VOUCH if kind >= making.next => drop(making.asked.entry(kind).or_insert(body)),
            _ => {}
        }
    }

    /// Starts the steps that are due, and reports parcels that have not come.
    pub fn plan(&mut self, view: &View, wire: &mut Wire, io: &mut Io<impl Coins>) {
        for (coordinator, line) in self.lines.iter_mut().enumerate() {
            let Some(making) = line.making.as_mut().filter(|making| making.stage.is_some()) else {
                continue;
            };
            let head = Head { coordinator, serial: making.serial, kind: making.next, about: 0 };
            let request = match making.next {
                FRONTS => making.assemble(view, self.me, head, wire, io),
                kind => making.asked.remove(&kind),
            };
            let Some((request, stage)) = request.and_then(|request| Some((request, making.stage.take()?)))
            else {
                continue;
            };
            let (me, shape, terms, deployment) =
                (self.me, making.shape, terms(&making.terms), self.deployment);
            let (identity, known, lasting) =
                (making.identity.clone(), making.group.clone(), self.lasting.clone());
            let (name, born, named, mark) = (making.name, making.born, making.terms.clone(), making.mark);
            let (seed, rnd) = (io.seed(), half(&io.seed()));
            wire.work.push_back(Work::new(move || {
                let listed = || request.chunks(1 + KEY).map(|entry| (entry[0] == 1).then_some(&entry[1..]));
                let group = known.or_else(|| {
                    group(&deployment, &named, head.serial, &listed().collect::<Vec<_>>()).map(Arc::new)
                });
                let lives = if let Stage::Joined(_, lives) = &stage { lives.clone() } else { Vec::new() };
                let step = |g: &Group| -> Result<(Stage, Vec<u8>), Abort> {
                    Ok(match stage {
                        Stage::Enrolled => {
                            hello(g, me + 1, &seed, &lasting).map(|(s, r)| (Stage::Greeted(s), r))?
                        }
                        Stage::Greeted(s) => s
                            .join(g, &identity, shape, &terms, &request, &seed, &lasting, &rnd)
                            .map(|(s, r)| (Stage::Joined(s, request.clone()), r))?,
                        Stage::Joined(..) if flags_a_blank(g, &named, head.serial, &request) => {
                            return Err(Abort::Join);
                        }
                        Stage::Joined(s, _) => {
                            s.deal(g, &request, &seed, &lasting, &rnd).map(|(s, r)| (Stage::Dealt(s), r))?
                        }
                        Stage::Dealt(s) => s.check(g, &request).map(|(s, r)| (Stage::Checked(s), r))?,
                        Stage::Checked(s) => s.echo(g, &request).map(|(s, r)| (Stage::Counted(s), r))?,
                        Stage::Counted(s) => s.spares(g, &request).map(|(s, r)| (Stage::Spared(s), r))?,
                        Stage::Spared(s) => s.echo(g, &request).map(|(s, r)| (Stage::Planned(s), r))?,
                        Stage::Planned(s) => s.open(g, &request).map(|(s, r)| (Stage::Opened(s), r))?,
                        Stage::Opened(s) => s
                            .vouch(g, &identity, &request, &rnd)
                            .map(|(s, r)| (Stage::Made(Box::new(s)), r))?,
                        Stage::Made(_) => return Err(Abort::Malformed),
                    })
                };
                let result = group.as_ref().map(|group| step(group));
                let result = result.map(|result| super::unsigned(head.kind, result));
                // A listed key that gives no signature has met a fault. A coordinator can only unlist it.
                if let (Some(g), Some(Err(Abort::Identity)), JOIN | VOUCH) = (&group, &result, head.kind)
                    && g.list().key(me as u8 + 1) == identity.public_key()
                {
                    mark.set();
                }
                if let (Some(Err(Abort::Identity)), DEAL) = (&result, head.kind) {
                    mark.set();
                }
                let mut result = result.and_then(Result::ok);
                if let (Some(g), Some((Stage::Dealt(_), reply))) = (&group, &result) {
                    let sid = label::session(&g.name(), &g.rule(), &shape.encode(), &lives, &terms.encode());
                    let (header, rest) = reply.split_at(g.header_len());
                    if !deal::sealed(&sid, me + 1, &lives[64 * me..][..64], header, &rest[..SEAL_LEN]) {
                        mark.set();
                    }
                }
                if let (Some(g), Some((Stage::Joined(..), reply))) = (&group, &mut result) {
                    let sid =
                        label::session(&g.name(), &g.rule(), &shape.encode(), &request, &terms.encode());
                    let (keys, signature) = reply.split_at_mut(EK_LEN * (g.n() - 1));
                    let mut digests: Vec<_> = keys.chunks(EK_LEN).map(label::key).collect();
                    digests.insert(me, [0; 64]);
                    let signed = label::join(&sid, me as u8 + 1, &digests.concat());
                    // The mark is set here, since a turn drops the result.
                    if !sound(identity.public_key(), &keygen::JOIN, &signed, signature) {
                        mark.set();
                    }
                }
                Stepped { name, born, head, terms: named, group, result, request }
            }));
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
        let Stepped { name, born, head, terms, group, result, request } = stepped;
        let line = &mut self.lines[head.coordinator];
        let making = line.making.take_if(|making| making.name == name);
        let (Some(group), Some((stage, mut reply))) = (group.filter(|group| group.n() == view.n), result)
        else {
            return;
        };
        // A finished key is kept, even if the next session has begun.
        if let Stage::Made(signer) = stage {
            let (terms, key) = (terms, signer.public_key().to_vec());
            let card = Card { terms: terms.clone(), members: view.n, signers: Vec::new(), key }.encode();
            let vouch = card.and_then(|card| voter.sign(&statement(card::VOUCH, &card::digest(&card))));
            let (attempts, heard) = (VecDeque::new(), BTreeMap::new());
            if line.shares.len() == KEPT {
                line.shares
                    .make_contiguous()
                    .sort_by_key(|share| Reverse((share.terms.generation, share.born)));
                // A share that was never asked to sign goes first, if a younger one serves its generation.
                let spare = (0..KEPT).rev().find(|at| {
                    let of = line.shares[*at].terms.generation;
                    let younger = line.shares.range(..at).any(|share| share.terms.generation == of);
                    line.shares[*at].attempts.is_empty() && (younger || of == terms.generation)
                });
                line.shares.remove(spare.unwrap_or(KEPT - 1));
            }
            line.shares.push_front(Share {
                serial: head.serial,
                born,
                terms,
                group,
                signer,
                attempts,
                heard,
            });
            return wire.send([head.coordinator], head.with(REPLY + VOUCH, 0), vouch.unwrap_or_default(), io);
        }
        let Some(mut making) = making else {
            return;
        };
        match head.kind {
            JOIN => {
                let dealers = (0..view.n).filter(|i| *i != self.me);
                making.keys = dealers.zip(reply.chunks(EK_LEN).map(label::key)).collect();
            }
            DEAL => {
                let (shape, me) = (&making.shape, self.me + 1);
                let end = front_len(&group, shape) + shape.body_at(&group, shape.lots(&group));
                let mut parcels = &reply[end..];
                for l in (1..=group.n()).filter(|l| *l != me && request[l - 1] == 1) {
                    let (parcel, rest) = parcels.split_at(deal::parcel_len(&group, shape, me, l));
                    wire.send([l - 1], head.with(PARCEL, 0), parcel.to_vec(), io);
                    making.dealt.insert(l - 1, parcel.to_vec());
                    parcels = rest;
                }
                reply.truncate(end);
            }
            FRONTS => {
                for dealer in (0..group.n()).filter(|i| reply[*i] == COMPLAINT) {
                    let parcel = making.parcels.remove(&dealer).map(|(_, parcel)| parcel).unwrap_or_default();
                    wire.send(
                        [head.coordinator],
                        head.with(SUPPLY, (dealer << 8 | self.me) as u64),
                        parcel,
                        io,
                    );
                }
                making.parcels.clear();
            }
            COUNT => making.dealt.clear(),
            _ => {}
        }
        wire.send([head.coordinator], head.with(REPLY + head.kind, 0), reply, io);
        (making.group, making.stage, making.next) = (Some(group), Some(stage), head.kind + 1);
        line.making = Some(making);
    }
}

impl Line {
    /// The rule for new keys: in a shift of the coordinator within one of the chain's shift, two at most, on
    /// terms of the running term, and a few for each generation.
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
    ) {
        if body.len() != 8 || self.making.as_ref().is_some_and(|making| making.serial == head.serial) {
            return;
        }
        let terms =
            Terms { domain: view.domain, coordinator: head.coordinator, generation: get_u64(body, 0) };
        if head.about.abs_diff(shift(view)) > 1
            || card::coordinator(view.n, head.about) != head.coordinator
            || !view.admits(head.coordinator, &terms)
            || !self.keys[(terms.generation % 3) as usize].has(terms.generation, view.config.ranges.keys)
            || !self.shifts.take(head.about, 2)
        {
            return;
        }
        self.keys[(terms.generation % 3) as usize].take(terms.generation, view.config.ranges.keys);
        // The lasting secret enters the key, so that a weak source of seeds alone shows nothing.
        let (fresh, mut seed) = (io.seed(), Zeroizing::new([0; 32]));
        let draw = mldsa::Xof::labelled(b"side-signer/session-key").with(&fresh[..]).with(lasting);
        draw.with(&enrolment(&terms, head.serial, &[])).finish().squeeze(&mut *seed);
        let Some(identity) = Identity::from_seed(mldsa::Set::MlDsa65, &seed) else {
            return;
        };
        let key = identity.public_key();
        let named = enrolment(&terms, head.serial, key);
        let placed = [&named[..], &[me as u8]].concat();
        let own = identity.sign(OWN, &placed, &half(&io.seed())).ok();
        let Some(own) = own.and_then(|mut own| sound(key, OWN, &placed, &mut own).then_some(own)) else {
            return voter.mark().set();
        };
        let Some(vote) = voter.sign(&named) else {
            return;
        };
        wire.send([head.coordinator], head.with(REPLY + ENROL, 0), [key, &vote, &own].concat(), io);
        if let Some(old) = &self.making {
            wire.pipe.cancel(head.coordinator, old.serial);
        }
        self.making = Some(Making {
            name: io.serial(),
            serial: head.serial,
            born: io.now,
            shift: head.about,
            terms,
            shape: shape(view, 1),
            identity: Arc::new(identity),
            mark: voter.mark(),
            group: None,
            stage: Some(Stage::Enrolled),
            next: HELLO,
            asked: BTreeMap::new(),
            keys: BTreeMap::new(),
            parcels: BTreeMap::new(),
            dealt: BTreeMap::new(),
            left_out: Vec::new(),
            lack: None,
        });
    }
}

impl Making {
    /// The request of the check, once each front has a parcel that matches its leaf.
    fn assemble(
        &mut self,
        view: &View,
        me: usize,
        head: Head,
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) -> Option<Vec<u8>> {
        let (group, fronts) = (self.group.as_ref()?, self.asked.get(&FRONTS)?);
        let (flags, fronts) = fronts.split_at_checked(group.n())?;
        let flagged =
            (0..group.n()).filter(|i| flags[*i] == 1).zip(fronts.chunks_exact(front_len(group, &self.shape)));
        let shown: Vec<(usize, &[u8])> =
            flagged.filter(|(i, _)| *i != me && !self.left_out.contains(&(*i as u8))).collect();
        let leaf = |front: &[u8]| front[128 + 64 * me..192 + 64 * me].to_vec();
        let lacks =
            |(i, front): &&(usize, &[u8])| self.parcels.get(i).is_none_or(|(got, _)| got[..] != leaf(front));
        let missing: Vec<u8> = shown.iter().filter(lacks).map(|(i, _)| *i as u8).collect();
        if !missing.is_empty() {
            let (at, told) = self.lack.get_or_insert((io.now + view.config.root_wait, false));
            if io.now >= *at && !std::mem::replace(told, true) {
                wire.send([head.coordinator], head.with(LACK, 0), missing, io);
            }
            return None;
        }
        let mut request: Vec<u8> =
            (0..group.n()).map(|i| u8::from(shown.iter().any(|(j, _)| i == *j))).collect();
        for (i, front) in shown {
            request.extend_from_slice(front);
            request.extend_from_slice(&self.parcels[&i].1);
        }
        self.lack = None;
        self.asked.remove(&FRONTS);
        Some(request)
    }
}

impl Share {
    fn take(
        &mut self,
        view: &View,
        me: usize,
        from: usize,
        head: Head,
        body: Vec<u8>,
        budgets: &mut [Budget; 2],
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        let (n, d) = (view.n, self.group.f() + 1);
        if head.kind == READY {
            let Some((first, request)) = body.split_at_checked(d) else {
                return;
            };
            let first: Vec<usize> = first.iter().map(|i| usize::from(*i)).collect();
            let Ok(index) = index(request) else {
                return;
            };
            if first.is_sorted_by(|a, b| a < b)
                && first[d - 1] < n
                && self.attempts.iter().all(|a| a.index != index)
            {
                self.attempts.push_front(Attempt {
                    index,
                    height: head.about,
                    first,
                    request: request.to_vec(),
                    echo: None,
                    share: None,
                    openings: None,
                    wanted: false,
                    charged: false,
                    tried: false,
                    tested: 0,
                    asked: 0,
                });
                self.attempts
                    .drain(KEPT.min(self.attempts.len())..)
                    .for_each(|old| self.signer.forget(old.index));
                self.advance(view, me, from, 0, budgets, wire, io);
            }
            return;
        }
        let at = self.attempts.iter().position(|attempt| attempt.index as u64 == head.about);
        if let (ASK | OPENED, Some(at)) = (head.kind, at) {
            let attempt = &mut self.attempts[at];
            if attempt.asked == ASKS {
                return;
            }
            (attempt.asked, attempt.tested) = (attempt.asked + 1, 0);
        }
        let mut hear = |kind: u64, from: usize, bytes: &[u8]| {
            let heard = self.heard.entry((kind, from)).or_default();
            let new = heard.iter().all(|(index, _)| *index != head.about);
            if new {
                heard.push_front((head.about, bytes.to_vec()));
                heard.truncate(2);
            }
            new
        };
        let tags = match head.kind {
            TAG if body.len() == TAG_LEN && hear(TAG, from, &body) => &[][..],
            SHARE if body.len() == packed(SEED * d) && hear(SHARE, from, &body) => &[][..],
            ASK => &body[..],
            OPENED if body.len() > SEED_LEN * d => &body[1 + SEED_LEN * d..],
            _ => return,
        };
        let relayed = tags.as_chunks::<TAG_LEN>().0.iter().take(n).enumerate();
        for (i, tag) in relayed.filter(|(_, tag)| **tag != [0; TAG_LEN]) {
            hear(TAG, i, tag);
        }
        let Some(at) = at else {
            return;
        };
        if head.kind == OPENED {
            self.attempts[at].wanted = body[0] == 1;
            self.attempts[at].openings = Some(body[1..1 + SEED_LEN * d].to_vec());
        }
        self.advance(view, me, head.coordinator, at, budgets, wire, io);
        let attempt = &self.attempts[at];
        if let (ASK, Some(echo)) = (head.kind, &attempt.echo) {
            let state = [echo, attempt.share.as_deref().unwrap_or_default()].concat();
            wire.send([from], head.with(STATE, head.about), state, io);
        }
    }

    /// Takes an attempt as far as it can go: echo, hold, answer.
    fn advance(
        &mut self,
        view: &View,
        me: usize,
        coordinator: usize,
        at: usize,
        budgets: &mut [Budget; 2],
        wire: &mut Wire,
        io: &mut Io<impl Coins>,
    ) {
        let (group, attempt) = (&self.group, &mut self.attempts[at]);
        let head = Head { coordinator, serial: self.serial, kind: TAG, about: attempt.index as u64 };
        if attempt.echo.is_none() {
            // The approval rule: the message names the header that this node holds as final.
            let slot = attempt.height / view.n as u64;
            let Some(header) = view.header(attempt.height) else {
                return;
            };
            if !self.terms.cover(view.n, view.config.slots, attempt.height, &view.domain)
                || !budgets[(slot % 2) as usize].has(slot, view.config.attempts)
            {
                return;
            }
            let Ok(echo) = self.signer.echo(group, &attempt.request, attempt.index, &[], &on_header(&header))
            else {
                return;
            };
            budgets[(slot % 2) as usize].take(slot, view.config.attempts);
            for (to, tag) in echo.chunks(TAG_LEN).enumerate().filter(|(to, _)| *to != me) {
                wire.send([to], head, tag.to_vec(), io);
            }
            attempt.echo = Some(echo);
        }
        let heard = |kind: u64, from: usize| {
            self.heard
                .get(&(kind, from))?
                .iter()
                .find(|(index, _)| *index == head.about)
                .map(|(_, bytes)| bytes)
        };
        let number = &attempt.request[..4];
        if attempt.share.is_none() {
            let tags: Vec<Option<&Vec<u8>>> = (0..view.n).map(|from| heard(TAG, from)).collect();
            // Tags are tested again only for a new sender, or on a request of the coordinator.
            let senders = (0..view.n).filter(|i| tags[*i].is_some()).fold(0u128, |set, i| set | 1 << i);
            if senders.count_ones() as usize + 1 < group.quorum() || senders & !attempt.tested == 0 {
                return;
            }
            attempt.tested |= senders;
            let tags = tags.iter().flat_map(|tag| tag.map_or(&[0; TAG_LEN][..], |tag| tag)).copied();
            let request: Vec<u8> = number.iter().copied().chain(tags).collect();
            let Ok(share) = self.signer.open(group, &request) else {
                return;
            };
            if attempt.first.contains(&me) {
                let to = attempt.first.iter().copied().filter(|i| *i != coordinator).chain([coordinator]);
                wire.send(to, head.with(SHARE, head.about), share.clone(), io);
            }
            attempt.share = Some(share);
        }
        let chosen = attempt.first.contains(&me);
        let openings = attempt.openings.take().or_else(|| {
            let d = (chosen && !attempt.charged && !attempt.tried).then_some(group.f() + 1)?;
            let rows = attempt.first.iter().map(|i| get_values(heard(SHARE, *i)?, SEED * d).ok());
            let points: Vec<u32> = attempt.first.iter().map(|i| *i as u32 + 1).collect();
            let values = decode::at_zero(&points, &rows.collect::<Option<Vec<_>>>()?, d);
            attempt.tried = true;
            Some((0..d).flat_map(|j| seed_bytes(&values, SEED * j)).collect())
        });
        let want = attempt.wanted || chosen && !attempt.charged;
        let Some(openings) = openings.filter(|_| want || !attempt.charged) else {
            return;
        };
        match self.signer.answer(group, &[number, &[u8::from(want)], &openings].concat()) {
            Ok(response) => {
                (attempt.charged, attempt.wanted) = (true, false);
                if want {
                    wire.send([coordinator], head.with(RESPONSE, head.about), response, io);
                }
            }
            Err(Abort::Budget) => {
                attempt.charged = true;
                wire.send([coordinator], head.with(GONE, 0), Vec::new(), io);
            }
            Err(_) => {}
        }
    }
}
