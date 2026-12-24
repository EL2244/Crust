//! A second form of the actor's rules, written as methods. The form that translates to Lean derives from it.
//! Both take the same random and hostile events, and must give the same results and states. The tests at the
//! end show the rules that this form takes from the crate or lacks.
#![allow(clippy::type_complexity, clippy::clone_on_copy)]

use super::{
    Chain, RECENT,
    gate::{Gate, Verdict},
    heard::Heard,
    needs::Needs,
    room::{Out, Room},
    shelf::{self, Delivery, Reply, Shelf},
    slots::Slots,
};
use crate::board::{
    Counted, Entry, Parties, Place, Post, Roots, Session, Stage, each, max_part, max_stored, only,
};
use crate::posts;
use crate::service::{Coming, identity, setup};
use crate::streams::{
    self, Asked, BLOCK, BUNDLE, CHUNK, HEAD, KEYS, Message, Name, PART, SHARD, Streams, TABLE, Wanted,
    max_fragment,
};
use bytes::Bytes;
use chain_core::committee::faults;
use commonware_codec::Encode;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, VecDeque},
    sync::Arc,
};
use varve::{Identity, Plan, Setup, Step, ext, hash, log, setup::MAX_PARTIES, wire::Digest};

type P = u8;
type Told = (u64, u64, Digest);
type Shown = (u16, u16, Digest);
const REPEAT: u64 = 8;
const PARKED: u64 = 256;

fn vouches(step: u8) -> bool {
    step == Step::Show as u8 || step == varve_keys::Step::Show as u8
}

fn listed(setup: &Setup, step: u8, j: u16, signed: &[u8]) -> bool {
    let mut one = Vec::new();
    log::entry(j, signed, &[], &mut one);
    log::read(setup.n, &setup.keys, &setup.sid, step, j, &one).is_ok_and(|read| read.len() == 1)
}

#[derive(Default)]
struct Seen {
    voters: BTreeMap<u16, u32>,
    lacks: Option<bool>,
    asked: bool,
}

struct Piece {
    bytes: Bytes,
    at: u64,
    fragment: Option<Bytes>,
}

#[derive(Clone)]
struct Party {
    j: u16,
    active: bool,
    round: u16,
    closed: VecDeque<(u16, Counted)>,
    vouch: Option<Bytes>,
}

struct Alt {
    me: P,
    length: u64,
    largest: usize,
    height: u64,
    session: Option<Session>,
    names: Arc<Vec<P>>,
    voters: Arc<Vec<P>>,
    named: BTreeMap<u64, Coming<P>>,
    ready: BTreeMap<u64, ()>,
    tables: BTreeMap<Digest, ()>,
    pool: Vec<Entry>,
    party: Option<Party>,
    seen: BTreeMap<Told, Seen>,
    told: BTreeMap<u16, u64>,
    early: BTreeMap<P, Vec<(Told, u32)>>,
    voted: VecDeque<(Digest, Arc<Vec<P>>)>,
    vouches: BTreeMap<(u8, u16), Bytes>,
    pieces: HashMap<Name, Piece>,
    streams: Streams<P>,
    open: HashMap<Name, (Parties, u16)>,
    bundles: BTreeMap<Shown, Option<bool>>,
    shards: BTreeMap<Name, Option<u32>>,
    arrived: Vec<(P, Name, Vec<u8>)>,
    parked: BTreeMap<P, BTreeMap<Name, (Asked, u64)>>,
    coding: BTreeMap<(P, u8), Name>,
    tried: BTreeMap<(P, Option<bool>), u64>,
    ticks: u64,
    news: bool,
    roots: usize,
    asks: Vec<Told>,
    sends: Vec<(P, Message)>,
    jobs: Vec<(P, Name, usize, u16, Bytes)>,
    decodes: Vec<(P, Name, u32, usize, u16, Vec<u8>)>,
    tests: Vec<(Shown, Bytes, Bytes, Parties, usize, u32)>,
}

impl Alt {
    /// Lets these readers draw a stream, once for each round in which its piece stands.
    fn grant(&mut self, name: Name, readers: Parties, round: u16) {
        let (all, last) = self.open.entry(name).or_insert((0, round));
        *all |= readers;
        if round > *last {
            *last = round;
            self.streams.renew(name);
        }
    }

    /// Drops all pieces but these.
    fn forget(&mut self, keep: impl Fn(Name, u64) -> bool) {
        self.pieces.retain(|name, piece| keep(*name, piece.at));
        let held = |name: Name| self.pieces.contains_key(&name);
        // A standing head may still be on its way, so its readers are noted again at the close.
        self.open.retain(|(kind, digest), _| held((kind & !SHARD, *digest)));
        self.streams.forget(held);
    }

    fn put(&mut self, name: Name, bytes: Bytes, at: u64) {
        let piece = self.pieces.entry(name).or_insert(Piece { bytes, at, fragment: None });
        piece.at = piece.at.max(at);
    }

    /// Notes that a voter holds a block, once for a view. Among f' + 1 voters one is honest, so the
    /// block has passed.
    fn on_have(&mut self, from: &P, key @ (view, height, _): Told, size: u32) {
        let length = self.length;
        if height / length == (self.height + 1) / length + 1 && self.names.contains(from) {
            let early = self.early.entry(from.clone()).or_default();
            return early.extend((early.len() < RECENT).then_some((key, size)));
        }
        let Some(k) = self.voters.iter().position(|voter| voter == from).map(|at| at as u16 + 1) else {
            return;
        };
        if height <= self.height
            || self.voters.len() < 4
            || height / length != (self.height + 1) / length
            || size as usize > self.largest
        {
            return;
        }
        let own = self.seen.iter().filter(|(_, seen)| seen.voters.contains_key(&k));
        let own: Vec<_> = own.map(|(key, _)| *key).collect();
        if self.told.get(&k).is_some_and(|last| *last >= view) {
            return;
        }
        self.told.insert(k, view);
        if own.len() >= RECENT
            && let Some(seen) = self.seen.get_mut(&own[0])
        {
            seen.voters.remove(&k);
            self.seen.retain(|_, seen| !seen.voters.is_empty());
        }
        let seen = self.seen.entry(key).or_default();
        seen.voters.insert(k, size);
        self.news |= seen.lacks == Some(true);
        if seen.voters.len() > faults(self.voters.len()) && !std::mem::replace(&mut seen.asked, true) {
            self.asks.push(key);
        }
    }

    /// The committee among which a piece is coded.
    fn committee(&self, name: Name) -> Option<(u64, Arc<Vec<P>>)> {
        if name.0 < TABLE {
            let session = self.session.as_ref()?;
            return Some((u64::from(session.round) + 1, self.names.clone()));
        }
        if name.0 == BLOCK {
            let voted = self.voted.iter().find(|(digest, _)| *digest == name.1);
            return Some((0, voted.map_or(&self.voters, |(_, voters)| voters).clone()));
        }
        let names = |roots: &Roots| if name.0 == TABLE { roots.table } else { roots.keys } == Some(name.1);
        let (epoch, coming) = self.named.iter().find(|(_, coming)| names(&coming.roots))?;
        Some((*epoch, coming.names.clone()))
    }

    /// Whether the peer may draw this stream.
    fn allowed(&self, peer: &P, name: Name) -> bool {
        if name.0 & !SHARD >= TABLE {
            return name.0 & SHARD != 0;
        }
        let readers = self.open.get(&name).map_or(0, |(readers, _)| *readers);
        readers != 0
            && self.names.iter().position(|name| name == peer).is_some_and(|at| readers >> at & 1 == 1)
    }

    /// Serves a request. One that may not be served yet waits for a while.
    fn on_want(&mut self, from: P, name @ (kind, digest): Name, asked: Asked, since: u64) {
        let piece = (kind & !SHARD, digest);
        if piece.0 > BLOCK {
            return;
        }
        if piece.0 == BLOCK && asked.1 > 0 && !self.pieces.contains_key(&piece) {
            // A length above all bounds ends the stream.
            return self.sends.push((from, Message::Chunk(name, u32::MAX, asked.0, Bytes::new())));
        }
        if asked.1 == 0 {
            self.parked.get_mut(&from).map(|names| names.remove(&name));
            return self.sends.push((from, Message::Chunk(name, 0, 0, Bytes::new())));
        }
        let place =
            |names: &[P], peer: &P| names.iter().position(|name| name == peer).map(|at| at as u16 + 1);
        let waiting = self.parked.get(&from).and_then(|names| Some(names.get(&name)?.0));
        let asked = self.streams.due(&from, name, waiting, asked);
        let allowed = self.allowed(&from, name);
        let held = self.pieces.get(&piece).filter(|_| allowed);
        // A request that waits for coding alone does not lapse.
        let codes = held.is_some_and(|held| kind != piece.0 && held.fragment.is_none());
        let ready =
            held.and_then(|held| if kind == piece.0 { Some(&held.bytes) } else { held.fragment.as_ref() });
        if let Some(bytes) = ready.cloned() {
            let chunks = self.streams.serve(&from, name, &bytes, asked);
            let drew = !chunks.is_empty();
            self.sends.extend(chunks.into_iter().map(|chunk| (from.clone(), chunk)));
            // A request that draws nothing may be ahead of the block that opens the stream anew.
            if drew {
                if let Some(names) = self.parked.get_mut(&from)
                    && streams::waits(waiting, asked, true).is_none()
                {
                    names.remove(&name);
                }
                return;
            }
        } else if let Some(bytes) = held.map(|held| held.bytes.clone())
            && let Some((_, names)) = self.committee(piece)
            && let Some(k) = place(&names, &self.me)
            && !self.coding.contains_key(&(from.clone(), streams::lane(piece)))
            && !self.coding.values().any(|name| *name == piece)
        {
            self.coding.insert((from.clone(), streams::lane(piece)), piece);
            self.jobs.push((from.clone(), piece, names.len(), k, bytes));
        }
        let named = || piece.0 != BLOCK && self.committee(piece).is_some();
        let known = || allowed && (self.pieces.contains_key(&piece) || named());
        if if piece.0 < TABLE { place(&self.names, &from).is_none() } else { !known() } {
            return;
        }
        let parked = self.parked.entry(from).or_default();
        let room = parked.len() < 2 * MAX_PARTIES + 4 || parked.contains_key(&name);
        if room && (codes || self.ticks < since + PARKED) {
            parked.extend(streams::waits(waiting, asked, false).map(|asked| (name, (asked, since))));
        }
    }

    /// Hands fragments to the shards of their pieces, one at a time for each piece.
    fn decode(&mut self) {
        for (peer, name, bytes) in std::mem::take(&mut self.arrived) {
            let Some((_, names)) = self.committee(name) else { continue };
            let Some(k) = names.iter().position(|other| *other == peer) else { continue };
            let Some(slot) = self.shards.get_mut(&name) else { continue };
            let Some(shards) = slot.take() else {
                self.arrived.push((peer, name, bytes));
                continue;
            };
            self.decodes.push((peer, name, shards, names.len(), k as u16 + 1, bytes));
        }
    }

    fn coded(&mut self, peer: P, name: Name, bytes: Bytes) {
        self.coding.remove(&(peer.clone(), streams::lane(name)));
        if let Some(piece) = self.pieces.get_mut(&name) {
            piece.fragment = Some(bytes);
        }
        // Only those go on who wait for this piece, each with one further piece.
        let shard = (name.0 | SHARD, name.1);
        let waiting =
            self.parked.iter().filter(|(other, names)| **other == peer || names.contains_key(&shard));
        for other in waiting.map(|(other, _)| other.clone()).collect::<Vec<_>>() {
            let free = |next: &&Name| {
                let piece = (next.0 & !SHARD, next.1);
                let busy = piece == name || self.coding.values().any(|coded| *coded == piece);
                let uncoded = self.pieces.get(&piece).is_some_and(|held| held.fragment.is_none());
                let same = next.0 & SHARD != 0 && streams::lane(piece) == streams::lane(name);
                same && !busy && uncoded && self.allowed(&other, **next)
            };
            let next = self.parked[&other].keys().find(free).copied();
            for wanted in [Some(shard), next].into_iter().flatten() {
                if let Some((asked, since)) =
                    self.parked.get_mut(&other).and_then(|names| names.remove(&wanted))
                {
                    self.on_want(other.clone(), wanted, asked, since);
                }
            }
        }
    }

    /// Keeps a party's first valid signature on a root of each kind.
    fn on_vouch(&mut self, from: &P, signed: Bytes) {
        let (Some(session), Some(at)) = (&self.session, self.names.iter().position(|name| name == from))
        else {
            return;
        };
        let (setup, j, step) = (&session.setup, at as u16 + 1, signed.get(4).copied().unwrap_or_default());
        let post = Post { step, size: signed.len() as u32, digest: [0; 48] };
        let (key, now) = ((from.clone(), None), self.ticks / REPEAT);
        let new =
            vouches(step) && !self.vouches.contains_key(&(step, j)) && self.tried.get(&key) != Some(&now);
        if new && posts::fits(setup, &post, &signed) {
            if listed(setup, step, j, &signed) {
                self.vouches.insert((step, j), signed);
                self.news = true;
            } else {
                self.tried.insert(key, now);
            }
        }
    }

    /// Pools the first valid entry for each place, from its signer. A root may come from any member.
    /// A peer that is an epoch or a phase apart sends entries that fail here, so none is blamed, and
    /// after a failed entry, or any tested root, no more of that kind is taken from it in the interval.
    fn on_entry(&mut self, from: P, entry: Entry) {
        let Some(session) = &self.session else { return };
        let signer = match entry.place() {
            Some((.., j)) => self.names.get(usize::from(j).wrapping_sub(1)) == Some(&from),
            None => self.names.contains(&from),
        };
        let (key, now) = ((from, Some(entry.place().is_none())), self.ticks / REPEAT);
        if !signer
            || !session.awaits(&entry)
            || self.pool.iter().any(|held| held.place() == entry.place())
            || self.tried.get(&key) == Some(&now)
        {
            return;
        }
        if entry.place().is_none() {
            self.tried.insert(key, now);
            self.roots += 1;
        } else if entry.authentic(&session.setup) {
            self.pool.push(entry);
            self.news = true;
        } else {
            self.tried.insert(key, now);
        }
    }

    /// The head of a post, if the node holds bytes that fit it.
    fn head(&self, setup: &Setup, post: &Post) -> Option<&Bytes> {
        let signed = &self.pieces.get(&(HEAD, post.digest))?.bytes;
        posts::fits(setup, post, signed).then_some(signed)
    }

    /// The part of a post for a reader, or the name of the piece that is missing. A head that does
    /// not fit and a part above the bound never come.
    fn part(&self, setup: &Setup, post: &Post, reader: u16) -> Result<Bytes, Option<Name>> {
        let Some(signed) = self.head(setup, post) else {
            let name = (HEAD, post.digest);
            return Err((!self.pieces.contains_key(&name)).then_some(name));
        };
        let Some(digest) = posts::part(signed, reader).filter(|d| *d != log::part_digest(&[])) else {
            return Ok(Bytes::new());
        };
        match self.pieces.get(&(PART, digest)) {
            Some(piece) if piece.bytes.len() <= max_part(setup, post.step) => Ok(piece.bytes.clone()),
            Some(_) => Err(None),
            None => Err(Some((PART, digest))),
        }
    }

    /// Whether a sender's bundle holds the parts that it owes. `None` while data is missing or under test.
    fn bundle(&mut self, session: &Session, sender: u16, at: &Place) -> Option<bool> {
        let (size, digest) = at.show?;
        let key = (session.round, sender, digest);
        if let Some(known) = self.bundles.get(&key) {
            return *known;
        }
        let signed = self.head(&session.setup, &at.post)?.clone();
        let bytes = self.pieces.get(&(BUNDLE, digest))?.bytes.clone();
        let (owed, most) = (at.owed, max_part(&session.setup, at.post.step));
        self.bundles.insert(key, None);
        self.tests.push((key, bytes, signed, owed, most, size));
        None
    }

    fn respond(&mut self, session: &Session, me: u16) -> Reply {
        let (setup, round, signature) = (&session.setup, session.round, Bytes::new());
        if !session.listed(me) || session.done() {
            return Reply::Nothing;
        }
        let (mut first, mut second, mut waits) = (0, 0, false);
        let places = (1..).zip(&session.posts).filter_map(|(j, at)| Some((j, at.as_ref()?)));
        let entry = match session.stage {
            Stage::Posts => return Reply::Nothing,
            Stage::Heads => {
                for (j, at) in places {
                    let part = self.part(setup, &at.post, me);
                    first |= if self.head(setup, &at.post).is_some() { only(j) } else { 0 };
                    second |= if part.is_ok() { only(j) } else { 0 };
                    waits |= matches!(part, Err(Some(_)));
                }
                Entry::Heads { round, reader: me, heads: first, parts: second & session.bound(), signature }
            }
            Stage::Shows => {
                let Some(at) = session.post(me).filter(|at| at.owed != 0) else { return Reply::Nothing };
                let parts = each(at.owed).map(|reader| self.part(setup, &at.post, reader));
                let Ok(parts) = parts.collect::<Result<Vec<_>, _>>() else { return Reply::Nothing };
                return Reply::Show(at.post, parts);
            }
            Stage::Bundles => {
                for (j, at) in places.filter(|(_, at)| at.show.is_some()) {
                    let valid = self.bundle(session, j, at);
                    first |= if valid == Some(true) { only(j) } else { 0 };
                    waits |= valid.is_none();
                }
                Entry::Bundles { round, reader: me, bundles: first, signature }
            }
        };
        Reply::Receipt(entry, waits)
    }

    /// The streams that the node needs now.
    fn wanted(&self) -> Wanted<P> {
        let mut wanted = Wanted::new();
        let mut want = |names: &[P], from: Parties, name: Name, order: u64, most: usize| {
            let peers = each(from).filter_map(|j| names.get(usize::from(j) - 1));
            for peer in peers.filter(|peer| **peer != self.me) {
                let slot = wanted.entry((peer.clone(), name)).or_insert((order, most));
                *slot = (slot.0.min(order), slot.1.max(most));
            }
        };
        for (epoch, Coming { setup, roots, names }) in &self.named {
            // Keys can be tested only with the table.
            let piece = match self.ready.contains_key(epoch) {
                false => roots.table.map(|root| (TABLE, root, max_stored(setup, roots.size))),
                true => roots.keys.map(|root| (KEYS, root, posts::max_keys(setup))),
            };
            if let Some((kind, root, most)) = piece.filter(|(kind, root, _)| {
                !self.pieces.contains_key(&(*kind, *root)) && !self.tables.contains_key(root)
            }) {
                want(names, Parties::MAX, (kind | SHARD, root), *epoch, max_fragment(setup.n, most));
            }
        }
        for ((view, _, digest), seen) in self.seen.iter().filter(|(_, seen)| seen.lacks == Some(true)) {
            for (k, size) in &seen.voters {
                let most = max_fragment(self.voters.len(), *size as usize);
                want(&self.voters, only(*k), (BLOCK | SHARD, *digest), !*view, most);
            }
        }
        let (Some(session), Some(party)) = (&self.session, &self.party) else { return wanted };
        let (setup, me) = (&session.setup, party.j);
        if !session.listed(me) {
            return wanted;
        }
        // What is missing of a post comes whole from its maker, and in fragments from these.
        let mut post = |round: u16, j: u16, post: &Post, heads: Parties, parts: Parties| {
            let Err(Some(name)) = self.part(setup, post, me) else { return };
            let (most, holders) = if name.0 == HEAD {
                (post.size as usize, heads)
            } else {
                (max_part(setup, post.step), parts)
            };
            want(&self.names, only(j), name, round.into(), most);
            if holders != 0 {
                want(
                    &self.names,
                    holders,
                    (name.0 | SHARD, name.1),
                    round.into(),
                    max_fragment(setup.n, most),
                );
            }
        };
        let active = party.active;
        for (round, counted) in party.closed.iter().filter(|(round, _)| active && *round >= party.round) {
            for (j, at) in (1..).zip(counted.iter()).filter_map(|(j, at)| Some((j, at.as_ref()?))) {
                post(*round, j, &at.post, at.heads, if at.owed & only(me) != 0 { at.bundles } else { 0 });
            }
        }
        for (j, at) in (1..).zip(&session.posts).filter_map(|(j, at)| Some((j, at.as_ref()?))) {
            post(session.round, j, &at.post, if session.stage > Stage::Heads { at.heads } else { 0 }, 0);
        }
        let pool = self.pool.clone();
        for entry in &pool {
            if let Entry::Post { round, sender, post: first, .. } = entry {
                post(*round, *sender, first, 0, 0);
            }
        }
        let shown = (1..).zip(&session.posts).filter_map(|(j, at)| Some((j, at.as_ref()?.show?)));
        let pooled = pool.iter().filter(|entry| session.admits(entry)).filter_map(|entry| match entry {
            Entry::Show { sender, size, digest, .. } => Some((*sender, (*size, *digest))),
            _ => None,
        });
        for (j, (size, digest)) in shown.chain(pooled) {
            if !self.pieces.contains_key(&(BUNDLE, digest)) {
                want(&self.names, only(j), (BUNDLE, digest), session.round.into(), size as usize);
            }
        }
        wanted
    }

    fn finalized(&mut self, session: &Session, height: u64) {
        // Pieces are served until the round after the next has closed, and kept while the member needs them.
        let Some(party) = &self.party else { return };
        let (me, active) = (party.j, party.active);
        let needed =
            u64::from(session.round.saturating_sub(2).min(if active { party.round } else { u16::MAX }));
        // What counts is kept from now on, also if it came in an earlier round under another post.
        for at in session.closed.iter().flat_map(|closed| closed.iter()).flatten() {
            let part = self.head(&session.setup, &at.post).and_then(|signed| posts::part(signed, me));
            for name in
                [Some((HEAD, at.post.digest)), part.map(|digest| (PART, digest))].into_iter().flatten()
            {
                if let Some(piece) = self.pieces.get_mut(&name) {
                    piece.at = piece.at.max(u64::from(session.round) - 1);
                }
            }
        }
        if session.since == height && session.stage == Stage::Posts {
            self.forget(|(kind, _), at| kind >= TABLE || at >= needed);
            self.bundles.clear();
        }
        // A head that stands goes in fragments to those who lack it, and an owed part to its reader.
        let standing = if session.stage > Stage::Heads { &session.posts[..] } else { &[] };
        for at in standing.iter().flatten() {
            self.grant((HEAD | SHARD, at.post.digest), session.participants & !at.heads, session.round);
        }
        for at in session.closed.iter().flat_map(|closed| closed.iter()).flatten() {
            self.grant((HEAD | SHARD, at.post.digest), session.participants & !at.heads, session.round - 1);
            let Some(signed) = self.head(&session.setup, &at.post).cloned() else { continue };
            for reader in each(at.owed) {
                if let Some(digest) = posts::part(&signed, reader) {
                    self.grant((PART | SHARD, digest), only(reader), session.round - 1);
                }
            }
        }
    }

    fn seek(&mut self, wanted: &Wanted<P>) {
        let coded =
            wanted.keys().filter(|(_, name)| name.0 & SHARD != 0).map(|(_, name)| (name.0 & !SHARD, name.1));
        let coded: BTreeSet<Name> = coded.collect();
        self.shards.retain(|name, _| coded.contains(name));
        for name in coded {
            self.shards.entry(name).or_insert_with(|| Some(0));
        }
    }

    fn go_on(&mut self, session: &Session, step: u8) -> Delivery {
        let party = self.party.as_mut().unwrap();
        let (setup, reader) = (&session.setup, party.j);
        let mut held = Vec::new();
        if vouches(step) {
            let root = party.vouch.as_ref().and_then(|vouch| posts::body(vouch));
            let same = self
                .vouches
                .range((step, 0)..(step + 1, 0))
                .filter(|(_, signed)| posts::body(signed) == root);
            held.extend(same.map(|((_, j), signed)| (*j, signed.clone(), Bytes::new())));
            if held.len() < setup.t {
                return Delivery::Waits;
            }
        } else {
            while party.closed.front().is_some_and(|(round, _)| *round < party.round) {
                party.closed.pop_front();
            }
            let Some((round, counted)) = party.closed.front().cloned() else { return Delivery::Waits };
            for (j, at) in (1..).zip(counted.iter()).filter_map(|(j, at)| Some((j, at.as_ref()?))) {
                // The receipt has waited for the other parts.
                let part = self.part(setup, &at.post, reader);
                match self.head(setup, &at.post) {
                    Some(signed) if part.is_ok() || at.owed & only(reader) == 0 => {
                        held.push((j, signed.clone(), part.unwrap_or_default()))
                    }
                    _ if session.round - round > 2 => return Delivery::Lapsed,
                    _ => return Delivery::Waits,
                }
            }
        }
        Delivery::Due(held)
    }

    fn voted(&mut self, voters: Arc<Vec<P>>, height: u64, view: u64, digest: Digest, bytes: Bytes) {
        if let Some(seen) = self.seen.get_mut(&(view, height, digest)) {
            (seen.lacks, seen.asked) = (Some(false), true);
        }
        if self.pieces.insert((BLOCK, digest), Piece { bytes, at: height, fragment: None }).is_none() {
            self.voted.push_back((digest, voters));
        }
        if self.voted.len() > RECENT
            && let Some((old, _)) = self.voted.pop_front()
        {
            self.pieces.remove(&(BLOCK, old));
            self.streams.renew((BLOCK | SHARD, old));
        }
    }

    fn held(&mut self, key: Told, held: bool) {
        if let Some(seen) = self.seen.get_mut(&key).filter(|seen| seen.asked && seen.lacks.is_none()) {
            seen.lacks = Some(!held);
            self.news |= !held;
        }
    }

    fn taken(&mut self, key: Told) -> Option<()> {
        self.seen.get_mut(&key)?.lacks = Some(false);
        Some(())
    }

    fn unbundled(&mut self, key: Shown, parts: Option<Vec<(Digest, Bytes)>>) {
        if let Some(known) = self.bundles.get_mut(&key) {
            (*known, self.news) = (Some(parts.is_some()), true);
            for (digest, part) in parts.into_iter().flatten() {
                self.put((PART, digest), part, key.0.into());
            }
        }
    }

    fn retry(&mut self) {
        for (peer, parked) in std::mem::take(&mut self.parked) {
            for (name, (asked, since)) in parked {
                self.on_want(peer.clone(), name, asked, since);
            }
        }
    }

    fn ended(&mut self, running: u64) {
        self.vouches.clear();
        self.parked.values_mut().for_each(|names| names.retain(|name, _| name.0 & !SHARD >= TABLE));
        self.bundles.clear();
        self.coding.retain(|_, piece| piece.0 >= TABLE);
        self.arrived.retain(|(_, name, _)| name.0 >= TABLE);
        self.told.clear();
        for (peer, told) in std::mem::take(&mut self.early) {
            told.into_iter().for_each(|(key, size)| self.on_have(&peer, key, size));
        }
        self.tried.clear();
        self.streams.close();
        self.forget(|(kind, _), at| kind == BLOCK || (kind >= TABLE && at >= running));
    }
}

struct Lib {
    chain: Chain<P>,
    heard: Heard<P>,
    gate: Gate<P>,
    shelf: Shelf<P>,
    slots: Slots<P, u32>,
    room: Room<P>,
    pool: Vec<Entry>,
    party: Option<Party>,
}

fn flat<T: Copy>(key: &(T, (T, Digest))) -> (T, T, Digest) {
    (key.0, key.1.0, key.1.1)
}

impl Lib {
    /// Whether both forms hold the same state.
    fn agrees(&self, alt: &Alt) -> bool {
        let (heard, shelf, slots, room) = (&self.heard, &self.shelf, &self.slots, &self.room);
        let seen = heard.seen.iter().map(|(key, s)| (flat(key), &s.voters, s.lacks, s.asked));
        let told =
            |told: &Vec<_>| told.iter().map(|(key, size)| (flat(key), *size)).collect::<Vec<(Told, u32)>>();
        let tried =
            alt.tried.iter().map(|((p, kind), at)| ((*p, kind.map_or(0, |root| 1 + root as u8)), *at));
        let piece = |(name, lib): (&Name, &shelf::Piece)| {
            alt.pieces
                .get(name)
                .is_some_and(|p| (&p.bytes, p.at, &p.fragment) == (&lib.data, lib.at, &lib.fragment))
        };
        seen.eq(alt.seen.iter().map(|(key, s)| (*key, &s.voters, s.lacks, s.asked)))
            && heard.early.iter().map(|(peer, all)| (*peer, told(all))).eq(alt.early.clone())
            && self.gate.tried.clone().into_iter().eq(tried)
            && shelf.pieces.len() == alt.pieces.len()
            && shelf.pieces.iter().all(piece)
            && shelf.open == alt.open.clone().into_iter().collect()
            && shelf.bundles.iter().map(|(key, known)| (flat(key), *known)).eq(alt.bundles.clone())
            && (&heard.told, &shelf.voted, &self.gate.vouches) == (&alt.told, &alt.voted, &alt.vouches)
            && slots.shards.iter().map(|(name, slot)| (*name, slot.1)).eq(alt.shards.clone())
            && (&self.pool, &slots.arrived) == (&alt.pool, &alt.arrived)
            && (&room.parked, &room.coding) == (&alt.parked, &alt.coding)
    }
}

/// A small generator, so that each run can be replayed from its number.
struct Coins(u64);

impl Coins {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn pick<T: Clone>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())].clone()
    }

    fn digest(&mut self) -> Digest {
        [self.below(6) as u8; 48]
    }

    fn set(&mut self) -> Parties {
        Parties::from(self.next() & self.next() >> 9 & 0x7f)
    }

    fn name(&mut self) -> Name {
        (self.pick(&[0, 1, 2, 3, 4, 5, 8, 8, 9, 9, 11, 12, 13, 13, 6, 128]), self.digest())
    }
}

fn sized(bytes: &[u8]) -> Vec<u8> {
    [&(bytes.len() as u32).to_le_bytes()[..], bytes].concat()
}

/// The head under digest k. Some name parts, one of them empty, and one is cut short.
fn head(k: u8) -> Bytes {
    let named = |j: u8| if j == k { log::part_digest(&[]) } else { [(j + k) % 6; 48] };
    let (step, count) = if k.is_multiple_of(2) { (Step::Deal as u8, 7) } else { (Step::State as u8, 0) };
    let head = [&[step, count][..], &(0..count).flat_map(named).collect::<Vec<_>>(), &[k; 9]].concat();
    let whole = [sized(&head), sized(&[k; 5])].concat();
    Bytes::from(whole).slice(usize::from(k == 5)..)
}

fn post(coins: &mut Coins) -> Post {
    let digest = coins.digest();
    let signed = head(digest[0]);
    Post { step: signed[4], size: signed.len() as u32 + coins.pick(&[0, 0, 0, 0, 1]), digest }
}

fn places(coins: &mut Coins) -> Vec<Option<Place>> {
    let place = |coins: &mut Coins| {
        let show = (coins.below(2) == 0).then(|| (coins.pick(&[20, 21]), coins.digest()));
        Place { post: post(coins), heads: coins.set(), owed: coins.set(), show, bundles: coins.set() }
    };
    (0..7).map(|_| (coins.below(4) > 0).then(|| place(coins))).collect()
}

fn session(coins: &mut Coins, setup: &Arc<Setup>, round: u16, height: u64) -> Session {
    let mut session = Session::open(setup.clone(), height - coins.below(2) as u64);
    (session.round, session.participants) = (round, 0x7f & !(coins.set() & coins.set()));
    session.stage = coins.pick(&[Stage::Posts, Stage::Heads, Stage::Shows, Stage::Bundles]);
    session.posts = places(coins);
    session.closed = (round > 1 && coins.below(2) == 0).then(|| Arc::new(places(coins)));
    session.roots.table = (coins.below(9) == 0).then(|| coins.digest());
    session
}

fn entry(coins: &mut Coins, setup: &Setup, keys: &[Identity], round: u16) -> Entry {
    let (round, j, signature) =
        (round + coins.pick(&[0, 0, 1, 2]), coins.below(9) as u16, Bytes::from(vec![1; 9]));
    let entry = match coins.below(5) {
        0 => Entry::Post { round, sender: j, post: post(coins), signature },
        1 => Entry::Heads { round, reader: j, heads: coins.set(), parts: 0, signature },
        2 => Entry::Show { round, sender: j, size: 20, digest: coins.digest(), signature },
        3 => Entry::Bundles { round, reader: j, bundles: 0, signature },
        _ => Entry::Root { root: coins.digest(), cover: Bytes::new(), proof: signature },
    };
    let key = keys.get(usize::from(j).wrapping_sub(1)).filter(|_| coins.below(3) > 0);
    key.and_then(|key| entry.clone().sign(setup, key, &[0; 32])).unwrap_or(entry)
}

/// Signatures of each party on two roots.
fn signatures(setup: &Setup, keys: &[Identity]) -> Vec<Bytes> {
    let sign = |(j, key): (u8, &Identity), root: u8| {
        let head = [&[Step::Show as u8, 0][..], &[root; 48]].concat();
        let id = hash::post(&setup.sid, j, &head);
        let signature = ext::sign(key.signing_key(), b"varve-seed/post", &id, &[0; 32]).unwrap();
        Bytes::from([sized(&head), sized(&signature)].concat())
    };
    (1..).zip(keys).flat_map(|one| [sign(one, 0), sign(one, 1)]).collect()
}

fn show(reply: &Reply) -> String {
    match reply {
        Reply::Nothing => String::new(),
        Reply::Receipt(entry, waits) => format!("{entry:?} {waits}"),
        Reply::Show(post, parts) => format!("{post:?} {parts:?}"),
    }
}

fn deliver(delivery: &Delivery) -> String {
    match delivery {
        Delivery::Waits => "waits".into(),
        Delivery::Lapsed => "lapsed".into(),
        Delivery::Due(held) => format!("{held:?}"),
    }
}

fn same(out: Out<P>, alt: &mut Alt) -> bool {
    let text = |sends: Vec<(P, Message)>| sends.iter().map(|(p, m)| (*p, m.encode())).collect::<Vec<_>>();
    let jobs: Vec<_> =
        out.jobs.into_iter().map(|job| (job.peer, job.piece, job.n, job.k, job.data)).collect();
    text(out.sends) == text(std::mem::take(&mut alt.sends)) && jobs == std::mem::take(&mut alt.jobs)
}

const LENGTH: u64 = 40;

/// Runs both forms on one sequence of events. It gives how often each kind of event had an effect, or the first step
/// at which it sees the forms differ. The second form sees a node with the name `me`.
fn run(
    seed: u64,
    (setup, keys, signed): &(Arc<Setup>, Vec<Identity>, Vec<Bytes>),
    me: P,
) -> Result<[usize; 21], usize> {
    let (mut coins, mut seen) = (Coins(seed), [0; 21]);
    let (names, voters) = (Arc::new(vec![3, 1, 4, 0, 5, 9, 2]), Arc::new(vec![0, 1, 2, 3, 7]));
    let chain = Chain {
        height: 1,
        session: None,
        names: names.clone(),
        voters: voters.clone(),
        named: BTreeMap::new(),
    };
    let (gate, shelf, slots, heard) = (Gate::new(), Shelf::new(), Slots::new(), Heard::new(LENGTH, 900));
    let mut lib = Lib { chain, heard, gate, shelf, slots, room: Room::new(0), pool: Vec::new(), party: None };
    let (named, ready, tables, pool, party, session_, seen_, told, early, voted, vouches_) =
        Default::default();
    let (pieces, open, bundles, shards, arrived, parked, coding, tried, asks, sends, jobs, decodes) =
        Default::default();
    #[rustfmt::skip]
    let mut alt = Alt {
        me, length: LENGTH, largest: 900, height: 1, session: session_, names, voters, named, ready, tables, pool, party,
        seen: seen_, told, early, voted, vouches: vouches_, pieces, streams: Streams::new(), open, bundles, shards, arrived,
        parked, coding, tried, ticks: 0, news: false, roots: 0, asks, sends, jobs, decodes, tests: Vec::new(),
    };
    let (mut round, mut view) = (1, 1);
    for step in 0..2500 {
        let (peer, name, now) = (coins.below(11) as u8, coins.name(), alt.ticks);
        let next = LENGTH - alt.height % LENGTH + 1;
        let height = alt.height + coins.pick(&[0, 1, 1, 1, 2, next, next, 2 * LENGTH]);
        let key = (view + coins.below(3) as u64, height, coins.pick(&[[7; 48], [7; 48], name.1]));
        let (kind, mut news, mut agree) = (coins.below(24), false, true);
        match kind {
            0..=3 => {
                let key = alt.seen.keys().next_back().copied().filter(|_| kind < 2).unwrap_or(key);
                let size = coins.pick(&[5, 900, 900, 901]);
                let (lib, ask) = lib.heard.have(&lib.chain, &peer, (key.0, (key.1, key.2)), size);
                alt.on_have(&peer, key, size);
                (news, agree) = (lib, std::mem::take(&mut alt.asks) == Vec::from_iter(ask.then_some(key)));
                seen[0] += usize::from(ask);
                view += u64::from(coins.below(5) == 0);
            }
            4 => {
                let asked = alt.seen.iter().filter(|(_, seen)| seen.asked || peer == 0);
                let key = asked.map(|(key, _)| *key).nth(coins.below(2)).unwrap_or(key);
                let (nested, held) = ((key.0, (key.1, key.2)), coins.below(3) == 0);
                if coins.below(4) == 0 {
                    let taken = lib.heard.taken(nested);
                    agree = taken == alt.taken(key).is_some();
                    seen[12] += usize::from(taken);
                } else {
                    news = lib.heard.held(nested, held);
                    alt.held(key, held);
                }
                seen[1] += usize::from(news);
            }
            5 => {
                let lacks = coins.pick(&[None, Some(true), Some(true)]);
                let told = alt.seen.iter().filter(|(_, seen)| seen.lacks == lacks).nth(usize::from(peer / 8));
                if let Some((_, told)) = told {
                    seen[if told.lacks.is_some() { 13 } else { 20 }] += 1;
                }
                let drawn = (key.0, key.1, [coins.below(90) as u8; 48]);
                let ((view, height, digest), bytes) =
                    (told.map_or(drawn, |(key, _)| *key), Bytes::from(vec![peer; 700]));
                lib.heard.voted((view, (height, digest)));
                lib.shelf.vote(alt.names.clone(), height, digest, bytes.clone());
                alt.voted(alt.names.clone(), height, view, digest, bytes);
            }
            6..=10 => {
                let asked = ((coins.below(3) * CHUNK) as u32, coins.pick(&[0, 1, 1, 2]), coins.pick(&[0, 1]));
                let (mut out, name) =
                    (Out::new(), if kind == 10 { (name.0, [coins.next() as u8; 48]) } else { name });
                lib.room.want(&mut lib.shelf, &lib.chain, (&peer, name), (asked, now, now), &mut out);
                alt.on_want(peer, name, asked, now);
                (seen[2], seen[3]) = (seen[2] + out.sends.len(), seen[3] + out.jobs.len());
                agree = same(out, &mut alt);
            }
            11 => {
                let coded = alt.coding.iter().nth(coins.below(3)).map(|((peer, _), piece)| (*peer, *piece));
                let ((peer, piece), bytes) = (coded.unwrap_or((peer, name)), Bytes::from(vec![9; CHUNK + 3]));
                let out = lib.room.made(
                    &mut lib.shelf,
                    &lib.chain,
                    (peer, piece, bytes.clone()),
                    (lib.room.turn, now),
                );
                alt.coded(peer, piece, bytes);
                seen[4] += out.sends.len();
                agree = same(out, &mut alt);
            }
            12 => {
                let out = lib.room.retry(&mut lib.shelf, &lib.chain, now);
                alt.retry();
                seen[14] += out.sends.len() + out.jobs.len();
                agree = same(out, &mut alt);
                let ticks = coins.pick(&[1, 1, 9, 130]);
                (0..ticks).for_each(|_| drop((lib.shelf.streams.tick(), alt.streams.tick())));
                alt.ticks += ticks;
            }
            13 | 14 => {
                let (name, at) = ((name.0 % 5, name.1), u64::from(round) + coins.below(2) as u64);
                let long = max_part(setup, Step::Deal as u8) + coins.below(2);
                let bytes =
                    if name.0 == HEAD { head(name.1[0]) } else { vec![1; coins.pick(&[20, long])].into() };
                let readers = coins.set();
                seen[15] += usize::from(!alt.pieces.contains_key(&name));
                lib.shelf.put(name, bytes.clone(), at);
                alt.put(name, bytes, at);
                if kind == 13 {
                    seen[16] += usize::from(alt.open.get(&name).is_some_and(|open| open.1 < round));
                    lib.shelf.grant(name, readers, round);
                    alt.grant(name, readers, round);
                }
            }
            15 | 16 => {
                // A final block.
                alt.height += 1;
                round += u16::from(coins.below(3) == 0);
                let ends = alt.height % LENGTH == LENGTH - 1;
                alt.session = (!ends).then(|| session(&mut coins, setup, round, alt.height));
                (lib.chain.height, lib.chain.session) = (alt.height, alt.session.clone());
                lib.heard.finalized(alt.height);
                alt.seen.retain(|(_, above, _), _| *above > lib.chain.height);
                alt.pool.retain(|entry| alt.session.as_ref().is_some_and(|session| session.awaits(entry)));
                lib.pool = alt.pool.clone();
                let Some(session) = alt.session.clone() else {
                    let running = (alt.height + 1) / LENGTH;
                    (alt.party, lib.party, round, view) = (None, None, 1, 1);
                    lib.gate.clear();
                    lib.room.close();
                    lib.slots.close();
                    let (news, asks) = lib.heard.begin(&lib.chain);
                    lib.shelf.streams.close();
                    lib.shelf.close(running);
                    alt.ended(running);
                    let asks: Vec<_> = asks.iter().map(flat).collect();
                    seen[5] += asks.len();
                    if asks != std::mem::take(&mut alt.asks) || news != std::mem::take(&mut alt.news) {
                        return Err(step);
                    }
                    continue;
                };
                let roots = Roots { table: Some(coins.digest()), size: 99, keys: Some(coins.digest()) };
                let coming = Coming {
                    setup: setup.clone(),
                    roots,
                    names: coins.pick(&[&alt.names, &alt.voters]).clone(),
                };
                let epoch = coins.below(3) as u64;
                alt.named.insert(epoch, coming.clone());
                lib.chain.named.insert(epoch, coming);
                alt.ready = (0..3).filter(|_| coins.below(2) == 0).map(|epoch| (epoch, ())).collect();
                alt.tables = (0..coins.below(2)).map(|_| (coins.digest(), ())).collect();
                let fresh = Party { j: 4, active: true, round: 0, closed: VecDeque::new(), vouch: None };
                let party = alt.party.get_or_insert(fresh);
                party.closed.extend(session.closed.clone().map(|posts| (session.round - 1, posts)));
                (party.active, party.round) =
                    (coins.below(5) > 0, round.saturating_sub(coins.below(4) as u16));
                party.vouch = (coins.below(3) > 0).then(|| coins.pick(signed));
                lib.party = Some(party.clone());
                lib.shelf.finalized(&session, alt.height, 4, party.active.then_some(party.round));
                alt.finalized(&session, alt.height);
            }
            17 => {
                let Some(session) = alt.session.clone() else { continue };
                let (reply, jobs) = lib.shelf.reply(&session, 4);
                let jobs: Vec<_> = jobs
                    .into_iter()
                    .map(|j| (flat(&j.key), j.bundle, j.signed, j.owed, j.most, j.size))
                    .collect();
                agree =
                    show(&reply) == show(&alt.respond(&session, 4)) && jobs == std::mem::take(&mut alt.tests);
                seen[6] += usize::from(!matches!(reply, Reply::Nothing)) + jobs.len();
            }
            18 => {
                let key = alt.bundles.keys().nth(coins.below(3)).copied().unwrap_or((round, 1, name.1));
                let parts = (coins.below(3) > 0).then(|| vec![(coins.digest(), Bytes::from(vec![2; 8]))]);
                news = lib.shelf.unbundled((key.0, (key.1, key.2)), lib.shelf.turn, parts.clone());
                alt.unbundled(key, parts);
                seen[17] += usize::from(news);
            }
            19 => {
                let mut needs = Needs::new(0, max_fragment);
                needs.roots(&lib.shelf, &lib.chain, &alt.ready, &alt.tables);
                needs.blocks(&lib.chain, &lib.heard);
                if let (Some(session), Some(party)) = (&lib.chain.session, &lib.party) {
                    let held = (&lib.shelf, &lib.chain.names[..], session);
                    needs.session(held, (4, party.active.then_some(party.round)), &party.closed, &lib.pool);
                }
                agree = needs.wanted == alt.wanted();
                seen[7] += needs.wanted.len();
                lib.slots.seek(&needs.wanted);
                alt.seek(&needs.wanted);
            }
            20 => {
                let name = alt.shards.keys().nth(coins.below(5)).copied().unwrap_or(name);
                if coins.below(3) == 0 {
                    lib.slots.back(name, lib.slots.shards.get(&name).map_or(0, |slot| slot.0), step as u32);
                    alt.shards.get_mut(&name).into_iter().for_each(|slot| *slot = Some(step as u32));
                } else {
                    lib.slots.arrive(peer, name, vec![peer]);
                    alt.arrived.push((peer, name, vec![peer]));
                }
                let jobs = lib.slots.decode(&lib.shelf, &lib.chain).into_iter();
                let jobs: Vec<_> = jobs.map(|j| (j.peer, j.name, j.shards, j.n, j.k, j.bytes)).collect();
                alt.decode();
                seen[8] += jobs.len();
                agree = jobs == std::mem::take(&mut alt.decodes)
                    && lib.slots.seeks(&name) == alt.shards.contains_key(&name);
            }
            21 => {
                for _ in 0..3 {
                    let at = coins.below(signed.len());
                    let peer = coins.pick(&[peer, alt.names[at / 2], alt.names[at / 2]]);
                    let bytes = signed[at].slice(..coins.pick(&[signed[at].len(), signed[at].len(), 60, 3]));
                    news |= lib.gate.vouch(&lib.chain, &peer, bytes.clone(), now / REPEAT);
                    alt.on_vouch(&peer, bytes);
                }
                seen[9] += usize::from(news);
            }
            22 => {
                let entry = entry(&mut coins, setup, keys, round);
                let signer =
                    entry.place().and_then(|(.., j)| alt.names.get(usize::from(j).wrapping_sub(1)).copied());
                let (peer, mut roots) =
                    (coins.pick(&[peer, signer.unwrap_or(peer), signer.unwrap_or(peer)]), 0);
                if lib.gate.admits(&lib.chain, &lib.pool, &peer, &entry, now / REPEAT) {
                    match lib.gate.judge(lib.chain.session.as_ref().unwrap(), &peer, &entry, now / REPEAT) {
                        Verdict::Tested => roots = 1,
                        Verdict::Pooled => (news, _) = (true, lib.pool.push(entry.clone())),
                        Verdict::Refused => {}
                    }
                }
                alt.on_entry(peer, entry);
                agree = roots == std::mem::take(&mut alt.roots);
                (seen[10], seen[18]) = (seen[10] + usize::from(news), seen[18] + roots);
            }
            _ => {
                let (Some(session), Some(party)) = (alt.session.clone(), &mut lib.party) else { continue };
                let step = coins.pick(&[Step::Show as u8, Step::Deal as u8]);
                let delivery = if vouches(step) {
                    lib.gate.quorum(step, &party.vouch, setup.t).map_or(Delivery::Waits, Delivery::Due)
                } else if let Some((round, counted)) = shelf::due(&mut party.closed, party.round) {
                    lib.shelf.deliver(setup, &counted, 4, session.round - round)
                } else {
                    Delivery::Waits
                };
                agree = deliver(&delivery) == deliver(&alt.go_on(&session, step))
                    && party.closed == alt.party.as_ref().unwrap().closed;
                seen[if vouches(step) { 11 } else { 19 }] +=
                    usize::from(!matches!(delivery, Delivery::Waits));
            }
        }
        if !agree || news != std::mem::take(&mut alt.news) || !lib.agrees(&alt) {
            return Err(step);
        }
    }
    Ok(seen)
}

fn committee() -> (Arc<Setup>, Vec<Identity>, Vec<Bytes>) {
    let (keys, listings): (Vec<_>, Vec<_>) = (0..7).map(|i| identity(&[i; 32])).unzip();
    let setup = Arc::new(setup(Plan { count: 1, ..Plan::plain(4) }, &[1; 48], 1, &listings).unwrap());
    let signed = signatures(&setup, &keys);
    (setup, keys, signed)
}

#[test]
fn both_forms_of_the_rules_agree() {
    let committee = committee();
    let runs = (0..80).map(|seed| run(seed, &committee, 0).unwrap_or_else(|step| panic!("{seed} {step}")));
    let seen = runs.fold([0; 21], |sum, one| std::array::from_fn(|i| sum[i] + one[i]));
    assert!(seen.iter().all(|count| *count >= 20), "{seen:?}");
}

#[test]
fn another_name_is_seen() {
    let committee = committee();
    assert!((0..30).all(|seed| run(seed, &committee, 1).is_err()));
}

fn chain(session: Option<Session>) -> Chain<P> {
    let names = Arc::new(vec![0, 1, 2, 3]);
    Chain { height: 1, session, names: names.clone(), voters: names, named: BTreeMap::new() }
}

#[test]
fn shards_come_back_to_their_own_slot_alone() {
    let (chain, shelf, mut slots) = (chain(None), Shelf::new(), Slots::<P, u32>::new());
    let (name, none) = ((BLOCK, [1; 48]), Wanted::new());
    let wanted = Wanted::from([((1, (BLOCK | SHARD, name.1)), (0, 9))]);
    let start = |slots: &mut Slots<P, u32>| {
        slots.arrive(1, name, vec![1]);
        slots.decode(&shelf, &chain).first().map(|job| job.slot)
    };
    slots.seek(&wanted);
    let first = start(&mut slots).unwrap();
    slots.seek(&none);
    slots.seek(&wanted);
    let second = start(&mut slots).unwrap();
    slots.back(name, first, 7);
    assert_eq!(start(&mut slots), None);
    slots.back(name, second, 8);
    assert_eq!(start(&mut slots), Some(second));
}

#[test]
fn a_test_of_a_bundle_counts_in_its_own_round_alone() {
    let (setup, mut shelf) = (committee().0, Shelf::<P>::new());
    let post = Post { step: Step::Deal as u8, size: head(0).len() as u32, digest: [0; 48] };
    let place = Place { post, heads: 0, owed: 2, show: Some((20, [1; 48])), bundles: 0 };
    let mut session = Session::open(setup, 5);
    let mut test = |shelf: &mut Shelf<P>| {
        (session.stage, session.posts[0]) = (Stage::Posts, None);
        shelf.finalized(&session, 5, 4, None);
        shelf.put((HEAD, post.digest), head(0), 1);
        shelf.put((BUNDLE, [1; 48]), vec![1; 20].into(), 1);
        (session.stage, session.posts[0]) = (Stage::Bundles, Some(place));
        shelf.reply(&session, 4).1.remove(0)
    };
    let (early, late) = (test(&mut shelf), test(&mut shelf));
    assert_eq!(early.key, late.key);
    assert!(!shelf.unbundled(early.key, early.turn, Some(Vec::new())));
    assert!(shelf.unbundled(late.key, late.turn, None));
}

#[test]
fn an_answer_counts_only_where_the_store_was_asked() {
    let (chain, mut heard, key) = (chain(None), Heard::new(LENGTH, 900), (1, (2, [1; 48])));
    assert_eq!(heard.have(&chain, &1, key, 5), (false, false));
    assert!(!heard.held(key, false));
    assert_eq!(heard.have(&chain, &2, key, 5), (false, true));
    assert!(heard.held(key, false));
}

#[test]
fn a_full_room_still_joins_a_request() {
    let (chain, mut shelf, mut room, mut out) = (chain(None), Shelf::new(), Room::new(0), Out::new());
    let name = |k: u16| (HEAD, std::array::from_fn(|i| k.to_le_bytes()[i % 2]));
    for k in 0..261 {
        room.want(&mut shelf, &chain, (&1, name(k)), ((0, 1, 0), 0, 0), &mut out);
    }
    room.want(&mut shelf, &chain, (&1, name(0)), ((CHUNK as u32, 1, 0), 0, 0), &mut out);
    assert_eq!((room.parked[&1].len(), room.parked[&1][&name(0)].0), (260, (0, 2, 0)));
}

#[test]
fn a_request_waits_for_256_ticks() {
    let (chain, mut shelf, mut room) = (chain(None), Shelf::new(), Room::new(0));
    room.want(&mut shelf, &chain, (&1, (HEAD, [1; 48])), ((0, 1, 0), 7, 7), &mut Out::new());
    let mut waits = |now| {
        room.retry(&mut shelf, &chain, now);
        room.parked[&1].len()
    };
    assert_eq!([waits(7 + PARKED - 1), waits(7 + PARKED)], [1, 0]);
}

#[test]
fn the_fragments_of_a_session_end_with_it() {
    let chain = chain(Some(Session::open(committee().0, 1)));
    let (mut shelf, mut room, mut slots) = (Shelf::new(), Room::new(0), Slots::<P, u32>::new());
    let (piece, shard) = ((HEAD, [1; 48]), (HEAD | SHARD, [1; 48]));
    let ask = |shelf: &mut Shelf<P>, room: &mut Room<P>| {
        shelf.put(piece, vec![1; 9].into(), 1);
        shelf.grant(shard, 2, 1);
        let mut out = Out::new();
        room.want(shelf, &chain, (&1, shard), ((0, 1, 0), 0, 0), &mut out);
        out.jobs.remove(0).turn
    };
    let early = ask(&mut shelf, &mut room);
    slots.arrive(1, piece, vec![1]);
    slots.arrive(1, (BLOCK, piece.1), vec![1]);
    room.close();
    slots.close();
    shelf.close(0);
    let late = ask(&mut shelf, &mut room);
    let mut coded = |turn| room.made(&mut shelf, &chain, (1, piece, vec![2].into()), (turn, 0)).sends.len();
    assert_eq!((coded(early), coded(late), slots.arrived.len()), (0, 1, 1));
}

#[test]
fn a_voter_has_room_for_64_announcements() {
    let (chain, mut heard) = (chain(None), Heard::new(LENGTH, 900));
    for view in 1..=70 {
        heard.have(&chain, &1, (view, (2, [1; 48])), 5);
        heard.have(&chain, &1, (view, (LENGTH, [1; 48])), 5);
    }
    let oldest = heard.seen.keys().next().map(|key| key.0);
    assert_eq!((heard.seen.len(), oldest, heard.early[&1].len()), (RECENT, Some(7), RECENT));
}

#[test]
fn a_bundle_passes_at_the_size_of_its_show_alone() {
    let signed = Bytes::from([&[0, 0, 0, 0, 2, 1][..], &log::part_digest(b"one")].concat());
    let bundle = Bytes::from(posts::bundle(&[Bytes::from_static(b"one")]));
    let test = |size| {
        let (key, bundle, signed) = ((1, (1, [0; 48])), bundle.clone(), signed.clone());
        shelf::Unbundle { key, turn: 0, bundle, signed, owed: 1, most: 3, size }.run().is_some()
    };
    assert_eq!([6, 7, 8].map(test), [false, true, false]);
}

/// A limit of the rules. A repeat that draws nothing waits at the holder while the first chunks end its stream, and
/// draws its chunks once a later round grants the name again.
#[test]
fn a_repeat_can_outlast_its_stream() {
    let (chain, mut shelf, mut room) = (chain(None), Shelf::<P>::new(), Room::new(0));
    let (mut reader, names) = (Streams::<P>::new(), [(HEAD, [1; 48]), (HEAD, [2; 48])]);
    for name in names {
        shelf.put(name, vec![7; 2 * CHUNK].into(), 1);
        shelf.grant(name, only(2), 1);
    }
    let hand = |shelf: &mut Shelf<P>, room: &mut Room<P>, asks: Vec<(P, Message)>, now| {
        let mut out = Out::new();
        for (_, ask) in asks {
            let Message::Want(name, at, count, again) = ask else { unreachable!() };
            room.want(shelf, &chain, (&1, name), ((at, count, again), now, now), &mut out);
        }
        out.sends
    };
    let wanted = names.iter().map(|name| ((0, *name), (0, 2 * CHUNK))).collect();
    let mut link = hand(&mut shelf, &mut room, reader.keep(wanted), 0);
    let repeats: Vec<_> = (0..4).flat_map(|_| reader.tick()).collect();
    link.extend(hand(&mut shelf, &mut room, repeats, 4));
    assert_eq!(room.parked[&1].len(), 1);
    let mut whole = 0;
    for (_, chunk) in link {
        let Message::Chunk(name, total, at, bytes) = chunk else { unreachable!() };
        let (asks, ended) = reader.take(&0, name, total as usize, at as usize, &bytes);
        assert!(asks.is_empty());
        whole += usize::from(ended.is_some());
    }
    assert_eq!(whole, 2);
    assert!(reader.keep(Wanted::new()).is_empty());
    names.into_iter().for_each(|name| shelf.grant(name, 0, 2));
    assert_eq!(room.retry(&mut shelf, &chain, 6).sends.len(), 2);
}
