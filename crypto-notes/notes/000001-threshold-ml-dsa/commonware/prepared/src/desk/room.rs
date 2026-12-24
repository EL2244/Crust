//! Requests of peers: which are served, which wait, and which pieces are coded.

use super::{Chain, place, shelf::Shelf};
use crate::streams::{self, Asked, BLOCK, Message, Name, SHARD, TABLE, keys, remove_all};
use bytes::Bytes;
use std::collections::BTreeMap;
use varve::setup::MAX_PARTIES;

/// The ticks for which a request waits for its answer.
const PARKED: u64 = 256;
/// The requests of one peer that may wait.
const ROOM: usize = 2 * MAX_PARTIES + 4;

/// The fragment of a piece for party k of n is to be made.
pub(crate) struct Code<P> {
    pub peer: P,
    pub piece: Name,
    pub n: usize,
    pub k: u16,
    pub data: Bytes,
    pub turn: u64,
}

/// What the actor is to do.
pub(crate) struct Out<P> {
    pub sends: Vec<(P, Message)>,
    pub jobs: Vec<Code<P>>,
}

impl<P> Out<P> {
    pub fn new() -> Self {
        Out { sends: Vec::new(), jobs: Vec::new() }
    }
}

type Parked = BTreeMap<Name, (Asked, u64)>;

pub(crate) struct Room<P> {
    me: P,
    /// Requests that had no answer yet, with their ticks, and the peers that wait for coding.
    pub(super) parked: BTreeMap<P, Parked>,
    pub(super) coding: BTreeMap<(P, u8), Name>,
    /// The sessions that have ended.
    pub(super) turn: u64,
    #[cfg(feature = "mocks")]
    pub cheat: Option<std::sync::Arc<dyn crate::mocks::Cheat>>,
}

/// Drops the requests for pieces of a session.
fn drop_session(names: &mut Parked) {
    let mut gone = Vec::new();
    for (name, _) in names.iter() {
        if name.0 & !SHARD < TABLE {
            gone.push(*name);
        }
    }
    remove_all(names, &gone);
}

fn send_all<P: Clone>(out: &mut Out<P>, peer: &P, chunks: Vec<Message>) {
    for chunk in chunks {
        out.sends.push((peer.clone(), chunk));
    }
}

/// The piece and the stream, for a peer that may draw it.
fn offer<P: Clone + Ord>(
    shelf: &Shelf<P>,
    chain: &Chain<P>,
    peer: &P,
    name: Name,
) -> (Option<Bytes>, Option<Bytes>) {
    if shelf.allowed(chain, peer, name) { shelf.offer(name) } else { (None, None) }
}

impl<P: Clone + Ord> Room<P> {
    pub fn new(me: P) -> Self {
        Room {
            me,
            parked: BTreeMap::new(),
            coding: BTreeMap::new(),
            turn: 0,
            #[cfg(feature = "mocks")]
            cheat: None,
        }
    }

    /// Takes a request out of the room.
    fn leave(&mut self, from: &P, name: &Name) -> Option<(Asked, u64)> {
        match self.parked.get_mut(from) {
            Some(names) => names.remove(name),
            None => None,
        }
    }

    fn waiting(&self, from: &P, name: &Name) -> Option<Asked> {
        match self.parked.get(from)?.get(name) {
            Some(parked) => Some(parked.0),
            None => None,
        }
    }

    fn codes(&self, piece: &Name) -> bool {
        let mut busy = false;
        for (_, coded) in self.coding.iter() {
            busy = busy || *coded == *piece;
        }
        busy
    }

    /// Starts the coding of a piece, one at a time for each peer and window.
    fn code(
        &mut self,
        (shelf, chain): (&Shelf<P>, &Chain<P>),
        from: &P,
        piece: Name,
        bytes: Bytes,
        out: &mut Out<P>,
    ) {
        let Some((_, names)) = shelf.committee(chain, piece) else { return };
        let Some(k) = place(&names, &self.me) else { return };
        let key = (from.clone(), streams::lane(piece));
        if !self.coding.contains_key(&key) && !self.codes(&piece) {
            self.coding.insert(key, piece);
            out.jobs.push(Code {
                peer: from.clone(),
                piece,
                n: names.len(),
                k,
                data: bytes,
                turn: self.turn,
            });
        }
    }

    fn park(&mut self, from: &P, name: Name, asked: Option<Asked>, since: u64, fresh: bool) {
        let mut parked = match self.parked.remove(from) {
            Some(parked) => parked,
            None => BTreeMap::new(),
        };
        if (parked.len() < ROOM || parked.contains_key(&name))
            && fresh
            && let Some(asked) = asked
        {
            parked.insert(name, (asked, since));
        }
        self.parked.insert(from.clone(), parked);
    }

    /// A party's request for a session's piece waits, and any for a fragment of a known table, keys or block.
    fn wait(
        &mut self,
        shelf: &Shelf<P>,
        chain: &Chain<P>,
        (from, name): (&P, Name),
        (asked, since, fresh): (Option<Asked>, u64, bool),
    ) {
        let piece = (name.0 & !SHARD, name.1);
        let stays = if piece.0 < TABLE {
            place(&chain.names, from).is_some()
        } else {
            shelf.allowed(chain, from, name) && shelf.knows(chain, piece)
        };
        if stays {
            self.park(from, name, asked, since, fresh);
        }
    }

    /// Sends the chunks that a request draws, and says whether there were any.
    fn serve(
        &mut self,
        shelf: &mut Shelf<P>,
        (from, name): (&P, Name),
        (waiting, asked): (Option<Asked>, Asked),
        bytes: Bytes,
        out: &mut Out<P>,
    ) -> bool {
        #[cfg(feature = "mocks")]
        let Some(bytes) = crate::mocks::serve(self.cheat.as_deref(), name, bytes) else {
            return true;
        };
        let chunks = shelf.streams.serve(from, name, &bytes, asked);
        if chunks.is_empty() {
            return false;
        }
        send_all(out, from, chunks);
        if streams::waits(waiting, asked, true).is_none() {
            self.leave(from, &name);
        }
        true
    }

    /// Serves a request that is not a withdrawal, or lets it wait.
    fn answer(
        &mut self,
        shelf: &mut Shelf<P>,
        chain: &Chain<P>,
        (from, name): (&P, Name),
        (new, since, now): (Asked, u64, u64),
        out: &mut Out<P>,
    ) {
        #[cfg(feature = "mocks")]
        if let Some(cheat) = &self.cheat {
            cheat.asked();
        }
        let waiting = self.waiting(from, &name);
        let asked = shelf.streams.due(from, name, waiting, new);
        let (joined, fresh) = (streams::waits(waiting, asked, false), now < since + PARKED);
        let (held, ready) = offer(shelf, chain, from, name);
        if let Some(bytes) = ready {
            // A request that draws nothing may be ahead of the block that opens the stream anew.
            if !self.serve(shelf, (from, name), (waiting, asked), bytes, out) {
                self.wait(shelf, chain, (from, name), (joined, since, fresh));
            }
        } else if let Some(bytes) = held {
            // A request that waits for coding alone does not lapse.
            self.code((shelf, chain), from, (name.0 & !SHARD, name.1), bytes, out);
            self.wait(shelf, chain, (from, name), (joined, since, true));
        } else {
            self.wait(shelf, chain, (from, name), (joined, since, fresh));
        }
    }

    /// Serves a request that came at the tick `since`. One that may not be served yet waits for a while.
    pub fn want(
        &mut self,
        shelf: &mut Shelf<P>,
        chain: &Chain<P>,
        (from, name): (&P, Name),
        (asked, since, now): (Asked, u64, u64),
        out: &mut Out<P>,
    ) {
        let piece = (name.0 & !SHARD, name.1);
        if piece.0 > BLOCK {
            return;
        }
        if asked.1 == 0 {
            self.leave(from, &name);
            out.sends.push((from.clone(), Message::Chunk(name, 0, 0, Bytes::new())));
        } else if piece.0 == BLOCK && !shelf.holds(&piece) {
            // A length above all bounds ends the stream.
            out.sends.push((from.clone(), Message::Chunk(name, u32::MAX, asked.0, Bytes::new())));
        } else {
            self.answer(shelf, chain, (from, name), (asked, since, now), out);
        }
    }

    /// Looks at a waiting request again.
    fn again(
        &mut self,
        shelf: &mut Shelf<P>,
        chain: &Chain<P>,
        (from, name): (&P, Name),
        now: u64,
        out: &mut Out<P>,
    ) {
        if let Some((asked, since)) = self.leave(from, &name) {
            self.want(shelf, chain, (from, name), (asked, since, now), out);
        }
    }

    /// This peer, if it has a room, and all who wait for this stream.
    fn waiters(&self, peer: &P, shard: &Name) -> Vec<P> {
        let mut out = Vec::new();
        for (other, names) in self.parked.iter() {
            if *other == *peer || names.contains_key(shard) {
                out.push(other.clone());
            }
        }
        out
    }

    /// Whether a waiting request is for a fragment in the window of `done` whose piece is held, not coded and
    /// not at work.
    fn free(&self, (shelf, chain): (&Shelf<P>, &Chain<P>), other: &P, done: Name, next: Name) -> bool {
        let piece = (next.0 & !SHARD, next.1);
        next.0 & SHARD != 0
            && streams::lane(piece) == streams::lane(done)
            && piece != done
            && !self.codes(&piece)
            && shelf.uncoded(&piece)
            && shelf.allowed(chain, other, next)
    }

    fn names(&self, other: &P) -> Vec<Name> {
        match self.parked.get(other) {
            Some(names) => keys(names),
            None => Vec::new(),
        }
    }

    fn next(&self, held: (&Shelf<P>, &Chain<P>), other: &P, done: Name) -> Option<Name> {
        let (names, mut next) = (self.names(other), None);
        for i in 0..names.len() {
            if next.is_none() && self.free(held, other, done, names[i]) {
                next = Some(names[i]);
            }
        }
        next
    }

    fn go_on(
        &mut self,
        shelf: &mut Shelf<P>,
        chain: &Chain<P>,
        (other, done): (&P, Name),
        now: u64,
        out: &mut Out<P>,
    ) {
        let next = self.next((shelf, chain), other, done);
        self.again(shelf, chain, (other, (done.0 | SHARD, done.1)), now, out);
        if let Some(next) = next {
            self.again(shelf, chain, (other, next), now, out);
        }
    }

    /// Only those go on who wait for this fragment, each with one further piece.
    fn coded(
        &mut self,
        shelf: &mut Shelf<P>,
        chain: &Chain<P>,
        (peer, piece, bytes): (P, Name, Bytes),
        now: u64,
    ) -> Out<P> {
        self.coding.remove(&(peer.clone(), streams::lane(piece)));
        shelf.fragment(&piece, bytes);
        let (waiters, mut out) = (self.waiters(&peer, &(piece.0 | SHARD, piece.1)), Out::new());
        for i in 0..waiters.len() {
            self.go_on(shelf, chain, (&waiters[i], piece), now, &mut out);
        }
        out
    }

    fn ended(&self, piece: &Name, turn: u64) -> bool {
        piece.0 < TABLE && turn != self.turn
    }

    /// The fragment of a piece is made. One for the committee of a session that has ended is dropped.
    pub fn made(
        &mut self,
        shelf: &mut Shelf<P>,
        chain: &Chain<P>,
        made: (P, Name, Bytes),
        (turn, now): (u64, u64),
    ) -> Out<P> {
        if self.ended(&made.1, turn) { Out::new() } else { self.coded(shelf, chain, made, now) }
    }

    fn retry_all(
        &mut self,
        shelf: &mut Shelf<P>,
        chain: &Chain<P>,
        (peer, names): (&P, &Parked),
        now: u64,
        out: &mut Out<P>,
    ) {
        for (name, parked) in names.iter() {
            self.want(shelf, chain, (peer, *name), (parked.0, parked.1, now), out);
        }
    }

    /// A block or a piece came, so all waiting requests are looked at again.
    pub fn retry(&mut self, shelf: &mut Shelf<P>, chain: &Chain<P>, now: u64) -> Out<P> {
        let (parked, mut out) = (std::mem::take(&mut self.parked), Out::new());
        for (peer, names) in parked.iter() {
            self.retry_all(shelf, chain, (peer, names), now, &mut out);
        }
        out
    }

    fn close_one(&mut self, peer: &P) {
        if let Some(names) = self.parked.get_mut(peer) {
            drop_session(names);
        }
    }

    fn close_all(&mut self) {
        let peers = keys(&self.parked);
        for i in 0..peers.len() {
            self.close_one(&peers[i]);
        }
    }

    /// The jobs of coding for pieces of a session.
    fn ending(&self) -> Vec<(P, u8)> {
        let mut gone = Vec::new();
        for (key, piece) in self.coding.iter() {
            if piece.0 < TABLE {
                gone.push((key.0.clone(), key.1));
            }
        }
        gone
    }

    /// The session has ended.
    pub fn close(&mut self) {
        let gone = self.ending();
        remove_all(&mut self.coding, &gone);
        self.turn += 1;
        self.close_all();
    }
}
