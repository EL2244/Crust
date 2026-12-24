//! The data that a node holds, who may draw it, and what the node signs for.

use super::{Chain, RECENT, place};
use crate::board::{Counted, Entry, Parties, Place, Post, Roots, Session, Stage, max_part, only};
use crate::posts;
use crate::service::Coming;
use crate::streams::{BLOCK, BUNDLE, HEAD, Name, PART, SHARD, Streams, TABLE, get_or, remove_all};
use bytes::Bytes;
use std::{
    collections::{BTreeMap, VecDeque},
    sync::Arc,
};
use varve::{Setup, log, setup::MAX_PARTIES, wire::Digest};

/// The round, the sender and the digest of a show.
pub(crate) type Shown = (u16, (u16, Digest));

/// Data that a node holds.
pub(crate) struct Piece {
    pub data: Bytes,
    /// The round from which a piece of a session ages, or the epoch of a table or keys.
    pub(super) at: u64,
    /// The node's own fragment, once a peer has asked for it.
    pub(super) fragment: Option<Bytes>,
}

/// A bundle that is to be tested against the head of its sender.
pub(crate) struct Unbundle {
    pub key: Shown,
    pub turn: u64,
    pub bundle: Bytes,
    pub signed: Bytes,
    pub owed: Parties,
    pub most: usize,
    pub size: u32,
}

impl Unbundle {
    /// The parts in the bundle, if they are those that the sender owes.
    pub fn run(&self) -> Option<Vec<(Digest, Bytes)>> {
        if self.bundle.len() != self.size as usize {
            return None;
        }
        posts::unbundle(&self.bundle, &self.signed, self.owed, self.most)
    }
}

/// What a member has to send in the running stage.
pub(crate) enum Reply {
    Nothing,
    /// A receipt with no signature yet, and whether data is still missing.
    Receipt(Entry, bool),
    /// The parts that it owes, for a bundle.
    Show(Post, Vec<Bytes>),
}

/// What becomes of a closed round.
pub(crate) enum Delivery {
    Waits,
    /// The round after the next has closed, so no peer has to serve its data any more.
    Lapsed,
    /// The posts, each with its sender, head and part.
    Due(Vec<(u16, Bytes, Bytes)>),
}

/// Whether these roots name the table or the keys.
fn names(roots: &Roots, name: &Name) -> bool {
    match if name.0 == TABLE { roots.table } else { roots.keys } {
        Some(root) => root == name.1,
        None => false,
    }
}

fn coming<P>(named: &BTreeMap<u64, Coming<P>>, name: &Name) -> Option<(u64, Arc<Vec<P>>)> {
    let mut found = None;
    for (epoch, coming) in named.iter() {
        if found.is_none() && names(&coming.roots, name) {
            found = Some((*epoch, coming.names.clone()));
        }
    }
    found
}

/// Whether a piece stays: blocks do, tables and keys from an epoch on, and others from a round on.
fn stays(kind: u8, at: u64, round: Option<u64>, epoch: u64) -> bool {
    if kind >= TABLE {
        return kind == BLOCK || at >= epoch;
    }
    match round {
        Some(round) => at >= round,
        None => false,
    }
}

/// Whether the stage of heads has ended, so that the posts on the board stand.
pub(crate) fn stand(stage: Stage) -> bool {
    stage == Stage::Shows || stage == Stage::Bundles
}

/// The set that holds party j if the test holds.
fn when(test: bool, j: u16) -> Parties {
    if test { only(j) } else { 0 }
}

/// The oldest closed round that the member has not passed.
pub(crate) fn due(closed: &mut VecDeque<(u16, Counted)>, round: u16) -> Option<(u16, Counted)> {
    while !closed.is_empty() && closed[0].0 < round {
        closed.pop_front();
    }
    if closed.is_empty() { None } else { Some((closed[0].0, closed[0].1.clone())) }
}

pub(crate) struct Shelf<P> {
    pub(super) pieces: BTreeMap<Name, Piece>,
    /// Who may draw each piece of the session, whole or as a fragment, and the last round that said so.
    pub(super) open: BTreeMap<Name, (Parties, u16)>,
    /// The blocks for which the node has voted, with their voters, the oldest first.
    pub(super) voted: VecDeque<(Digest, Arc<Vec<P>>)>,
    /// The bundles of the running round that are under test, passed or failed, by sender.
    pub(super) bundles: BTreeMap<Shown, Option<bool>>,
    /// How often these were cleared.
    pub(super) turn: u64,
    pub streams: Streams<P>,
}

impl<P: Clone + Ord> Shelf<P> {
    pub fn new() -> Self {
        let (pieces, open, bundles) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        Shelf { pieces, open, voted: VecDeque::new(), bundles, turn: 0, streams: Streams::new() }
    }

    pub fn holds(&self, name: &Name) -> bool {
        self.pieces.contains_key(name)
    }

    pub fn data(&self, name: &Name) -> Option<Bytes> {
        match self.pieces.get(name) {
            Some(piece) => Some(piece.data.clone()),
            None => None,
        }
    }

    /// Lets these readers draw a stream, once for each round in which its piece stands.
    pub fn grant(&mut self, name: Name, readers: Parties, round: u16) {
        let (all, last) = get_or(&self.open, &name, (0, round));
        self.open.insert(name, (all | readers, last.max(round)));
        if round > last {
            self.streams.renew(name);
        }
    }

    fn aged(&self, round: Option<u64>, epoch: u64) -> Vec<Name> {
        let mut gone = Vec::new();
        for (name, piece) in self.pieces.iter() {
            if !stays(name.0, piece.at, round, epoch) {
                gone.push(*name);
            }
        }
        gone
    }

    fn closed(&self) -> Vec<Name> {
        let mut gone = Vec::new();
        for (name, _) in self.open.iter() {
            if !self.pieces.contains_key(&(name.0 & !SHARD, name.1)) {
                gone.push(*name);
            }
        }
        gone
    }

    /// Drops the pieces that do not stay.
    fn forget(&mut self, round: Option<u64>, epoch: u64) {
        let aged = self.aged(round, epoch);
        remove_all(&mut self.pieces, &aged);
        // A standing head may still be on its way, so its readers are noted again at the close.
        let closed = self.closed();
        remove_all(&mut self.open, &closed);
        let pieces = &self.pieces;
        self.streams.forget(|name| pieces.contains_key(&name));
    }

    /// Tests of bundles that have begun no longer count.
    fn turn_over(&mut self) {
        self.bundles.clear();
        self.turn += 1;
    }

    /// The session has ended, and this epoch begins.
    pub fn close(&mut self, epoch: u64) {
        self.forget(None, epoch);
        self.turn_over();
    }

    /// Keeps a piece from this round or epoch on, if the node holds it.
    fn renew(&mut self, name: &Name, at: u64) -> bool {
        match self.pieces.get_mut(name) {
            Some(piece) => {
                piece.at = piece.at.max(at);
                true
            }
            None => false,
        }
    }

    pub fn put(&mut self, name: Name, bytes: Bytes, at: u64) {
        if !self.renew(&name, at) {
            self.pieces.insert(name, Piece { data: bytes, at, fragment: None });
        }
    }

    /// The node votes for a block, and serves the newest ones.
    pub fn vote(&mut self, voters: Arc<Vec<P>>, height: u64, digest: Digest, bytes: Bytes) {
        if self.pieces.insert((BLOCK, digest), Piece { data: bytes, at: height, fragment: None }).is_none() {
            self.voted.push_back((digest, voters));
        }
        if self.voted.len() > RECENT
            && let Some((old, _)) = self.voted.pop_front()
        {
            self.pieces.remove(&(BLOCK, old));
            self.streams.renew((BLOCK | SHARD, old));
        }
    }

    pub fn fragment(&mut self, name: &Name, bytes: Bytes) {
        if let Some(piece) = self.pieces.get_mut(name) {
            piece.fragment = Some(bytes);
        }
    }

    pub fn uncoded(&self, name: &Name) -> bool {
        match self.pieces.get(name) {
            Some(piece) => piece.fragment.is_none(),
            None => false,
        }
    }

    /// The bytes of the piece that a stream names, and the bytes of the stream if they are made.
    pub fn offer(&self, name: Name) -> (Option<Bytes>, Option<Bytes>) {
        let Some(piece) = self.pieces.get(&(name.0 & !SHARD, name.1)) else { return (None, None) };
        let ready = if name.0 & SHARD == 0 { Some(piece.data.clone()) } else { piece.fragment.clone() };
        (Some(piece.data.clone()), ready)
    }

    fn voters(&self, digest: &Digest) -> Option<Arc<Vec<P>>> {
        let mut found = None;
        for i in 0..self.voted.len() {
            if found.is_none() && self.voted[i].0 == *digest {
                found = Some(self.voted[i].1.clone());
            }
        }
        found
    }

    /// The round or epoch from which a piece is kept, and the committee among which it is coded.
    pub fn committee(&self, chain: &Chain<P>, name: Name) -> Option<(u64, Arc<Vec<P>>)> {
        if name.0 < TABLE {
            return match &chain.session {
                Some(session) => Some((u64::from(session.round) + 1, chain.names.clone())),
                None => None,
            };
        }
        if name.0 == BLOCK {
            return match self.voters(&name.1) {
                Some(voters) => Some((0, voters)),
                None => Some((0, chain.voters.clone())),
            };
        }
        coming(&chain.named, &name)
    }

    /// Whether the node holds this table, keys or block, or the chain has named it.
    pub fn knows(&self, chain: &Chain<P>, piece: Name) -> bool {
        self.holds(&piece) || (piece.0 != BLOCK && self.committee(chain, piece).is_some())
    }

    /// Whether the peer may draw this stream.
    pub fn allowed(&self, chain: &Chain<P>, peer: &P, name: Name) -> bool {
        if name.0 & !SHARD >= TABLE {
            return name.0 & SHARD != 0;
        }
        let readers = get_or(&self.open, &name, (0, 0)).0;
        if readers == 0 {
            return false;
        }
        match place(&chain.names, peer) {
            Some(j) => readers & only(j) != 0,
            None => false,
        }
    }

    /// The head of a post, if the node holds bytes that fit it.
    pub fn head(&self, setup: &Setup, post: &Post) -> Option<Bytes> {
        let signed = self.data(&(HEAD, post.digest))?;
        if posts::fits(setup, post, &signed) { Some(signed) } else { None }
    }

    /// The part of a post for a reader, or the name of the piece that is missing. A head that does
    /// not fit and a part above the bound never come.
    pub fn part(&self, setup: &Setup, post: &Post, reader: u16) -> Result<Bytes, Option<Name>> {
        let Some(signed) = self.head(setup, post) else {
            let name = (HEAD, post.digest);
            return Err(if self.holds(&name) { None } else { Some(name) });
        };
        let Some(digest) = posts::part(&signed, reader) else { return Ok(Bytes::new()) };
        if digest == log::part_digest(&[]) {
            return Ok(Bytes::new());
        }
        match self.data(&(PART, digest)) {
            Some(bytes) if bytes.len() <= max_part(setup, post.step) => Ok(bytes),
            Some(_) => Err(None),
            None => Err(Some((PART, digest))),
        }
    }

    /// What counts is kept from its round on, also if it came in an earlier round under another post.
    fn count(&mut self, setup: &Setup, post: &Post, me: u16, round: u64) {
        self.renew(&(HEAD, post.digest), round);
        if let Some(signed) = self.head(setup, post)
            && let Some(digest) = posts::part(&signed, me)
        {
            self.renew(&(PART, digest), round);
        }
    }

    fn count_all(&mut self, setup: &Setup, counted: &[Option<Place>], me: u16, round: u16) {
        for i in 0..counted.len() {
            if let Some(at) = &counted[i] {
                self.count(setup, &at.post, me, u64::from(round));
            }
        }
    }

    /// A head that stands goes in fragments to those who lack it.
    fn grant_heads(&mut self, standing: &[Option<Place>], participants: Parties, round: u16) {
        for i in 0..standing.len() {
            if let Some(at) = &standing[i] {
                self.grant((HEAD | SHARD, at.post.digest), participants & !at.heads, round);
            }
        }
    }

    fn grant_part(&mut self, signed: &[u8], reader: u16, round: u16) {
        if let Some(digest) = posts::part(signed, reader) {
            self.grant((PART | SHARD, digest), only(reader), round);
        }
    }

    fn grant_parts(&mut self, signed: &[u8], owed: Parties, round: u16) {
        for reader in 1..MAX_PARTIES as u16 + 1 {
            if owed & only(reader) != 0 {
                self.grant_part(signed, reader, round);
            }
        }
    }

    /// An owed part goes in fragments to its reader.
    fn grant_counted(&mut self, setup: &Setup, at: &Place, participants: Parties, round: u16) {
        self.grant((HEAD | SHARD, at.post.digest), participants & !at.heads, round);
        if let Some(signed) = self.head(setup, &at.post) {
            self.grant_parts(&signed, at.owed, round);
        }
    }

    fn grant_all(&mut self, setup: &Setup, counted: &[Option<Place>], participants: Parties, round: u16) {
        for i in 0..counted.len() {
            if let Some(at) = &counted[i] {
                self.grant_counted(setup, at, participants, round);
            }
        }
    }

    /// A block is final. Pieces are kept and served at least until the round after the next has closed, and
    /// while the member, which is at work in the round `working`, needs them.
    pub fn finalized(&mut self, session: &Session, height: u64, me: u16, working: Option<u16>) {
        let setup: &Setup = &session.setup;
        if let Some(counted) = &session.closed {
            self.count_all(setup, counted, me, session.round - 1);
        }
        if session.since == height && session.stage == Stage::Posts {
            let oldest = session.round.saturating_sub(2);
            let needed = match working {
                Some(round) => oldest.min(round),
                None => oldest,
            };
            self.forget(Some(u64::from(needed)), 0);
            self.turn_over();
        }
        if stand(session.stage) {
            self.grant_heads(&session.posts, session.participants, session.round);
        }
        if let Some(counted) = &session.closed {
            self.grant_all(setup, counted, session.participants, session.round - 1);
        }
    }

    /// Whether a sender's bundle holds the parts that it owes. `None` while data is missing or under test.
    fn bundle(
        &mut self,
        setup: &Setup,
        (round, sender): (u16, u16),
        at: &Place,
        jobs: &mut Vec<Unbundle>,
    ) -> Option<bool> {
        let (size, digest) = at.show?;
        let key = (round, (sender, digest));
        if self.bundles.contains_key(&key) {
            return get_or(&self.bundles, &key, None);
        }
        let signed = self.head(setup, &at.post)?;
        let bundle = self.data(&(BUNDLE, digest))?;
        self.bundles.insert(key, None);
        let most = max_part(setup, at.post.step);
        jobs.push(Unbundle { key, turn: self.turn, bundle, signed, owed: at.owed, most, size });
        None
    }

    fn put_parts(&mut self, parts: Vec<(Digest, Bytes)>, round: u16) {
        for (digest, part) in parts {
            self.put((PART, digest), part, u64::from(round));
        }
    }

    /// The test of a bundle has ended. It counts only if the tests were not cleared since it began.
    pub fn unbundled(&mut self, key: Shown, turn: u64, parts: Option<Vec<(Digest, Bytes)>>) -> bool {
        if turn != self.turn || !self.bundles.contains_key(&key) {
            return false;
        }
        self.bundles.insert(key, Some(parts.is_some()));
        if let Some(parts) = parts {
            self.put_parts(parts, key.0);
        }
        true
    }

    /// Whether the node holds the head of a post and its own part, and whether one of them may still come.
    fn has(&self, setup: &Setup, post: &Post, me: u16) -> (bool, bool, bool) {
        let head = self.head(setup, post).is_some();
        match self.part(setup, post, me) {
            Ok(_) => (head, true, false),
            Err(missing) => (head, false, missing.is_some()),
        }
    }

    /// The senders whose heads the node holds, those whose parts it holds, and whether more may come.
    fn heads(&self, setup: &Setup, posts: &[Option<Place>], me: u16) -> (Parties, Parties, bool) {
        let (mut heads, mut parts, mut waits) = (0, 0, false);
        for i in 0..posts.len() {
            if let Some(at) = &posts[i] {
                let (head, part, missing) = self.has(setup, &at.post, me);
                heads |= when(head, i as u16 + 1);
                parts |= when(part, i as u16 + 1);
                waits = waits || missing;
            }
        }
        (heads, parts, waits)
    }

    /// Whether the bundle of party j has passed, and whether its test is still to come.
    fn shown(
        &mut self,
        setup: &Setup,
        key: (u16, u16),
        at: &Option<Place>,
        jobs: &mut Vec<Unbundle>,
    ) -> (bool, bool) {
        match at {
            Some(at) if at.show.is_some() => match self.bundle(setup, key, at, jobs) {
                Some(valid) => (valid, false),
                None => (false, true),
            },
            _ => (false, false),
        }
    }

    fn shows(
        &mut self,
        setup: &Setup,
        posts: &[Option<Place>],
        round: u16,
        jobs: &mut Vec<Unbundle>,
    ) -> (Parties, bool) {
        let (mut bundles, mut waits) = (0, false);
        for i in 0..posts.len() {
            let (valid, missing) = self.shown(setup, (round, i as u16 + 1), &posts[i], jobs);
            bundles |= when(valid, i as u16 + 1);
            waits = waits || missing;
        }
        (bundles, waits)
    }

    /// The parts that a post owes, if the node holds all of them.
    fn owed(&self, setup: &Setup, at: &Place) -> Option<Vec<Bytes>> {
        let (mut parts, mut whole) = (Vec::new(), true);
        for reader in 1..MAX_PARTIES as u16 + 1 {
            if whole && at.owed & only(reader) != 0 {
                match self.part(setup, &at.post, reader) {
                    Ok(part) => parts.push(part),
                    Err(_) => whole = false,
                }
            }
        }
        if whole { Some(parts) } else { None }
    }

    fn show(&self, session: &Session, me: u16) -> Reply {
        let Some(at) = session.post(me) else { return Reply::Nothing };
        if at.owed == 0 {
            return Reply::Nothing;
        }
        match self.owed(&session.setup, at) {
            Some(parts) => Reply::Show(at.post, parts),
            None => Reply::Nothing,
        }
    }

    /// The receipt or the show of the running stage, with the bundles that go to their tests.
    pub fn reply(&mut self, session: &Session, me: u16) -> (Reply, Vec<Unbundle>) {
        let (setup, round, mut jobs): (&Setup, _, _) = (&session.setup, session.round, Vec::new());
        if !session.listed(me) || session.done() {
            return (Reply::Nothing, jobs);
        }
        let signature = Bytes::new();
        let reply = match session.stage {
            Stage::Posts => Reply::Nothing,
            Stage::Heads => {
                let (heads, parts, waits) = self.heads(setup, &session.posts, me);
                let parts = parts & session.bound();
                Reply::Receipt(Entry::Heads { round, reader: me, heads, parts, signature }, waits)
            }
            Stage::Shows => self.show(session, me),
            Stage::Bundles => {
                let (bundles, waits) = self.shows(setup, &session.posts, round, &mut jobs);
                Reply::Receipt(Entry::Bundles { round, reader: me, bundles, signature }, waits)
            }
        };
        (reply, jobs)
    }

    /// The head of a counted post and the reader's part, which may be missing only if it is not owed.
    fn counted(&self, setup: &Setup, at: &Place, reader: u16) -> Option<(Bytes, Bytes)> {
        let signed = self.head(setup, &at.post)?;
        match self.part(setup, &at.post, reader) {
            Ok(part) => Some((signed, part)),
            // The receipt has waited for the other parts.
            Err(_) if at.owed & only(reader) == 0 => Some((signed, Bytes::new())),
            Err(_) => None,
        }
    }

    /// The posts that counted `age` rounds ago, once all heads and all owed parts are held.
    pub fn deliver(&self, setup: &Setup, counted: &[Option<Place>], reader: u16, age: u16) -> Delivery {
        let (mut held, mut whole) = (Vec::new(), true);
        for i in 0..counted.len() {
            if whole && let Some(at) = &counted[i] {
                match self.counted(setup, at, reader) {
                    Some((signed, part)) => held.push((i as u16 + 1, signed, part)),
                    None => whole = false,
                }
            }
        }
        if whole {
            Delivery::Due(held)
        } else if age > 2 {
            Delivery::Lapsed
        } else {
            Delivery::Waits
        }
    }
}
