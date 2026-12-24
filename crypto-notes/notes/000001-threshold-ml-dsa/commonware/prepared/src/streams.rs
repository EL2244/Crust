//! The messages of sessions, and long data, which moves in streams between two nodes.
// These forms translate to Lean.
#![allow(
    clippy::for_kv_map,
    clippy::manual_map,
    clippy::manual_unwrap_or_default,
    clippy::manual_is_multiple_of
)]

use crate::board::Entry;
pub use crate::coding::{Shards, fragment, max_fragment};
use bytes::{BufMut, Bytes};
use commonware_codec::{Buf, EncodeSize, Error, Read, ReadExt, Write};
use std::collections::BTreeMap;
use varve::wire::{DIGEST, Digest};

/// The bytes of a chunk.
pub const CHUNK: usize = 64 * 1024;
/// The full chunks in a window, and the most chunks that one request is served.
pub const WINDOW: usize = 16;
/// The least and the most ticks until a request is repeated.
const WAIT: (u64, u64) = (4, 256);
/// The ticks in which a peer earns one window of repeats.
const REFILL: u64 = 16;
/// The bytes of repeats that a peer can save up.
const SAVED: u64 = 64 * CHUNK as u64;
/// The most marks in a lane. Above them a dropped stream frees its room at once.
const MARKS: usize = 1024;
/// The most bytes of a signature on a root, as a post.
const VOUCH: usize = 8 * 1024;

/// A message on the channel of the sessions.
pub enum Message {
    /// An entry for a leader to include. Its reader takes all the bytes that are left, so it stays last.
    Entry(Entry),
    /// A member's signature on a root.
    Vouch(Bytes),
    /// A request for a stream from this place on: the chunks, and how many of them may come again.
    /// With no chunks it withdraws the request, and a chunk of length 0 confirms this.
    Want(Name, u32, u8, u8),
    /// The name, the whole length, the place and the bytes.
    Chunk(Name, u32, u32, Bytes),
    /// The sender votes for the block with this height, view, digest and length.
    Have(u64, u64, Digest, u32),
}

/// The kind of data and its digest. One digest under two kinds names two pieces.
pub type Name = (u8, Digest);
/// The kind of a head.
pub const HEAD: u8 = 0;
/// The kind of a part.
pub const PART: u8 = 1;
/// The kind of a bundle of parts.
pub const BUNDLE: u8 = 2;
/// The kind of a table.
pub const TABLE: u8 = 3;
/// The kind of the keys of an epoch.
pub const KEYS: u8 = 4;
/// The kind of a block.
pub const BLOCK: u8 = 5;
/// Added to a kind, it names the sender's fragment of the piece.
pub const SHARD: u8 = 8;
/// Added to the kind in a chunk that is sent again.
pub const AGAIN: u8 = 128;

/// The most bytes of a message among n parties.
pub fn max_size(n: usize) -> usize {
    1 + crate::board::max_entry(n).max(DIGEST + 16 + CHUNK)
}

impl Write for Message {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Message::Entry(entry) => {
                0u8.write(buf);
                entry.write(buf);
            }
            Message::Vouch(signed) => {
                1u8.write(buf);
                signed.write(buf);
            }
            Message::Want(name, from, count, again) => (2u8, *name, *from, *count, *again).write(buf),
            Message::Chunk(name, total, from, bytes) => {
                (3u8, *name, *total, *from).write(buf);
                bytes.write(buf);
            }
            Message::Have(height, view, digest, size) => (4u8, *height, *view, *digest, *size).write(buf),
        }
    }
}

impl EncodeSize for Message {
    fn encode_size(&self) -> usize {
        1 + match self {
            Message::Entry(entry) => entry.encode_size(),
            Message::Vouch(signed) => signed.encode_size(),
            Message::Want(..) => DIGEST + 7,
            Message::Chunk(.., bytes) => DIGEST + 9 + bytes.encode_size(),
            Message::Have(..) => DIGEST + 20,
        }
    }
}

impl Read for Message {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        Ok(match u8::read(buf)? {
            0 => Message::Entry(Entry::read(buf)?),
            1 => Message::Vouch(Bytes::read_cfg(buf, &(..=VOUCH).into())?),
            2 => Message::Want(
                (u8::read(buf)?, Digest::read(buf)?),
                u32::read(buf)?,
                u8::read(buf)?,
                u8::read(buf)?,
            ),
            3 => Message::Chunk(
                (u8::read(buf)?, Digest::read(buf)?),
                u32::read(buf)?,
                u32::read(buf)?,
                Bytes::read_cfg(buf, &(..=CHUNK).into())?,
            ),
            4 => Message::Have(u64::read(buf)?, u64::read(buf)?, Digest::read(buf)?, u32::read(buf)?),
            tag => return Err(Error::InvalidEnum(tag)),
        })
    }
}

/// Checked shards of one piece, by the top of their tree.
pub(crate) struct Gathered<S>(BTreeMap<Digest, BTreeMap<u16, S>>);

impl<S> Default for Gathered<S> {
    fn default() -> Self {
        Gathered(BTreeMap::new())
    }
}

impl<S> Gathered<S> {
    /// Files party k's shard under its top, and gives all shards of that top once they are more than f.
    pub fn gather(&mut self, f: usize, k: u16, top: Digest, shard: S) -> Option<BTreeMap<u16, S>> {
        let mut under = match self.0.remove(&top) {
            Some(under) => under,
            None => BTreeMap::new(),
        };
        under.insert(k, shard);
        if under.len() > f {
            return Some(under);
        }
        self.0.insert(top, under);
        None
    }

    #[cfg(test)]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// The keys of a map, rising.
pub(crate) fn keys<K: Clone, V>(map: &BTreeMap<K, V>) -> Vec<K> {
    let mut out = Vec::new();
    for (key, _) in map.iter() {
        out.push(key.clone());
    }
    out
}

/// The value at a key, or else this one.
pub(crate) fn get_or<K: Ord, V: Copy>(map: &BTreeMap<K, V>, key: &K, other: V) -> V {
    match map.get(key) {
        Some(value) => *value,
        None => other,
    }
}

/// Removes these keys from a map.
pub(crate) fn remove_all<K: Ord, V>(map: &mut BTreeMap<K, V>, gone: &[K]) {
    for i in 0..gone.len() {
        map.remove(&gone[i]);
    }
}

/// Adds messages for one peer.
fn address<P: Clone>(out: &mut Vec<(P, Message)>, peer: &P, messages: Vec<Message>) {
    for message in messages {
        out.push((peer.clone(), message));
    }
}

/// One piece from one peer.
struct Stream {
    /// Lower ones go first.
    order: u64,
    most: usize,
    held: Vec<u8>,
    /// Chunks that came after a lost one, with the length that they name.
    ahead: BTreeMap<usize, (usize, Vec<u8>)>,
    /// The end of the requests that are open.
    open: Option<usize>,
    /// The place at which a gap has drawn a repeat.
    repeated: Option<usize>,
    /// The end of the last repeat, and of all that was asked for before it.
    again: (usize, usize),
    /// The end of all that was asked for.
    asked: usize,
    /// The ticks of the first request and of the last one.
    sent: (u64, u64),
    /// The tick from which the open requests wait.
    since: u64,
    /// The requests since the last chunk that found no answer.
    misses: u32,
    /// The tick of the last request that let chunks come again.
    leave: u64,
    /// The requests closed beside those of a stream whose leave is older.
    yields: bool,
    done: bool,
}

impl Stream {
    fn new() -> Self {
        Stream {
            order: 0,
            most: 0,
            held: Vec::new(),
            ahead: BTreeMap::new(),
            open: None,
            repeated: None,
            again: (0, 0),
            asked: 0,
            sent: (0, 0),
            since: 0,
            misses: 0,
            leave: 0,
            yields: false,
            done: false,
        }
    }

    fn flying(&self) -> usize {
        match self.open {
            Some(end) => end.min(self.most).saturating_sub(self.held.len()),
            None => 0,
        }
    }

    /// Whether bytes are left to ask for.
    fn waiting(&self) -> bool {
        match self.open {
            Some(end) => !self.done && end < self.most,
            None => !self.done,
        }
    }

    /// The next request, if a chunk fits, with the room and the repeats that are left.
    fn ask(&mut self, now: u64, room: usize, again: usize) -> Option<(Asked, usize, usize)> {
        let at = match self.open {
            Some(end) => end,
            None => self.held.len(),
        };
        let rest = self.most.saturating_sub(at);
        let count = if rest <= room { rest.div_ceil(CHUNK).max(1) } else { room / CHUNK };
        if count == 0 {
            return None;
        }
        // A request from the end of all earlier ones lets each chunk come again, as after a restart.
        let (mut twice, mut left) = (count, again);
        if at < self.asked && self.open.is_some() {
            twice = 0;
        } else if at < self.asked {
            // A stream that yields does not use up what may come again.
            twice = if self.yields && rest >= again { 0 } else { count.min(again.div_ceil(CHUNK)) };
            left = again.saturating_sub(rest.min(twice * CHUNK));
            self.again = (at + twice * CHUNK, self.asked);
        }
        let (end, first) = (at + count * CHUNK, if self.asked == 0 { now } else { self.sent.0 });
        (self.sent, self.since) = ((first, now), now);
        (self.leave, self.yields) = (if twice > 0 { now } else { self.leave }, false);
        (self.open, self.asked) = (Some(end), self.asked.max(end));
        Some(((at as u32, count as u8, twice as u8), room - rest.min(count * CHUNK), left))
    }

    /// Whether the wait of the open requests has ended.
    fn due(&self, wait: u64, now: u64) -> bool {
        self.open.is_some() && self.since + wait <= now
    }

    /// A chunk of a stream that was first asked for at this tick has come. A later request may stand behind it.
    fn renew(&mut self, first: u64, now: u64) {
        if first <= self.sent.1 {
            self.since = now;
        }
    }

    /// Adds the chunk that is next in place. One that does not fit ends the stream with nothing.
    fn add(&mut self, total: usize, bytes: &[u8]) -> bool {
        let next = self.held.len() + bytes.len();
        if total > self.most || next > total || (next < total && bytes.len() < CHUNK) {
            (self.done, self.held) = (true, Vec::new());
            return false;
        }
        self.held.extend_from_slice(bytes);
        (self.misses, self.done) = (0, next == total);
        true
    }

    /// Adds this chunk and those that have waited for it, and gives the whole stream once it has ended.
    fn append(&mut self, total: usize, bytes: &[u8]) -> Option<Vec<u8>> {
        let mut fits = self.add(total, bytes);
        let mut more = !self.done;
        while more {
            match self.ahead.remove(&self.held.len()) {
                Some((total, bytes)) => {
                    fits = self.add(total, &bytes);
                    more = !self.done;
                }
                None => more = false,
            }
        }
        if fits && self.done { Some(std::mem::take(&mut self.held)) } else { None }
    }

    /// The place of the first chunk that waits behind a gap.
    fn gap(&self) -> Option<usize> {
        match self.ahead.iter().next() {
            Some((at, _)) => Some(*at),
            None => None,
        }
    }

    /// Whether chunks are lost. Links keep their order. So a gap shows a loss, a fresh chunk shows that an earlier
    /// repeat is lost or held back, and after the end of a repeat nothing older is on its way. A chunk is `marked` as
    /// a repeat, and may be `old` while a withdrawal under its name is not confirmed.
    fn lost(&self, (marked, old): (bool, bool), total: usize, from: usize) -> bool {
        let (held, end) = (self.held.len(), self.again.0.min(total));
        let last = marked && from < end && end <= from + CHUNK && held < self.again.1;
        let drawn = self.repeated.is_some() && held < self.again.0 && (old || from < self.again.1);
        last || (!drawn && !self.ahead.is_empty())
    }

    /// Closes the open requests if they have ended or lost chunks, and gives the bytes that may come again.
    fn judge(&mut self, how: (bool, bool), total: usize, from: usize) -> usize {
        let held = self.held.len();
        if self.done {
            self.ahead.clear();
            self.open = None;
            return CHUNK;
        }
        if self.lost(how, total, from) {
            let end = match self.gap() {
                Some(at) => at,
                None => self.again.1,
            };
            (self.repeated, self.open) = (Some(held), None);
            return end - held;
        }
        // Each chunk frees room for the next.
        if let Some(end) = self.open
            && end <= held
        {
            self.open = None;
        }
        CHUNK
    }

    /// Takes a chunk that was asked for. It gives the bytes that may come again, and the whole stream at its end.
    fn take(
        &mut self,
        how: (bool, bool),
        total: usize,
        from: usize,
        bytes: &[u8],
    ) -> (usize, Option<Vec<u8>>) {
        let held = self.held.len();
        if from > held && from % CHUNK == 0 && from + bytes.len() <= self.most {
            self.ahead.insert(from, (total, bytes.to_vec()));
        }
        let whole = if from == held { self.append(total, bytes) } else { None };
        (self.judge(how, total, from), whole)
    }
}

/// The streams from one peer that share a window.
struct Lane {
    streams: BTreeMap<Name, Stream>,
    /// The bytes of withdrawn requests that may still be on their way, the words that are due, and the tick of the
    /// first request.
    stale: BTreeMap<Name, (usize, u32, u64)>,
    /// The tick of the last request or chunk.
    heard: u64,
    /// The tick of the last chunk, or of the last dropped request.
    came: u64,
    wait: u64,
    /// The tick at which a wait last ended.
    ended: u64,
}

impl Lane {
    fn new() -> Self {
        Lane { streams: BTreeMap::new(), stale: BTreeMap::new(), heard: 0, came: 0, wait: WAIT.0, ended: 0 }
    }

    /// The bytes that may be on their way.
    fn flying(&self) -> usize {
        let mut sum = 0usize;
        for (_, stream) in self.streams.iter() {
            sum = sum.saturating_add(stream.flying());
        }
        for (_, stale) in self.stale.iter() {
            sum = sum.saturating_add(stale.0);
        }
        sum
    }

    /// The streams with bytes left to ask for, in the order in which they get room.
    fn waiting(&self) -> Vec<((u64, u32), Name)> {
        let mut out = Vec::new();
        for (name, stream) in self.streams.iter() {
            if stream.waiting() {
                out.push(((stream.order, stream.misses), *name));
            }
        }
        out.sort_unstable();
        out
    }

    fn ask(&mut self, name: &Name, now: u64, room: usize, again: usize) -> Option<(Asked, usize, usize)> {
        match self.streams.get_mut(name) {
            Some(stream) => stream.ask(now, room, again),
            None => None,
        }
    }

    /// Fills the window with requests. About `again` bytes may be sent a second time.
    fn fill(&mut self, now: u64, window: usize, mut again: usize) -> Vec<Message> {
        let mut room = window.saturating_sub(self.flying());
        let waiting = self.waiting();
        let (mut out, mut i) = (Vec::new(), 0);
        while i < waiting.len() {
            let name = waiting[i].1;
            match self.ask(&name, now, room, again) {
                Some((asked, room_left, again_left)) => {
                    (room, again, self.heard) = (room_left, again_left, now);
                    out.push(Message::Want(name, asked.0, asked.1, asked.2));
                    i += 1;
                }
                None => i = waiting.len(),
            }
        }
        out
    }

    /// Notes a withdrawal under this name, with the bytes that may be on their way.
    fn mark(&mut self, name: Name, flying: usize, first: u64) {
        if self.stale.len() < MARKS || self.stale.contains_key(&name) {
            let (bytes, words, first) = get_or(&self.stale, &name, (0, 0, first));
            self.stale.insert(name, (bytes.saturating_add(flying), words.saturating_add(1), first));
        }
    }

    /// Drops a stream. If requests are open, their room stays taken, and they are to be withdrawn.
    fn drop_one(&mut self, name: Name) -> bool {
        let Some(stream) = self.streams.remove(&name) else { return false };
        if stream.open.is_none() {
            return false;
        }
        self.mark(name, stream.flying(), stream.sent.0);
        true
    }

    /// Drops the streams from this peer that are not wanted, and gives the withdrawals.
    fn prune<P: Clone + Ord>(&mut self, now: u64, peer: &P, wanted: &Wanted<P>) -> Vec<Message> {
        let (names, mut out) = (keys(&self.streams), Vec::new());
        for i in 0..names.len() {
            if !wanted.contains_key(&(peer.clone(), names[i])) && self.drop_one(names[i]) {
                self.came = now;
                out.push(Message::Want(names[i], 0, 0, 0));
            }
        }
        out
    }

    /// Opens a stream, or sets its order and bound anew.
    fn want(&mut self, name: Name, order: u64, most: usize) {
        let mut stream = match self.streams.remove(&name) {
            Some(stream) => stream,
            None => Stream::new(),
        };
        (stream.order, stream.most) = (order, most);
        self.streams.insert(name, stream);
    }

    /// The oldest leave among the streams whose wait has ended.
    fn least(&self, now: u64) -> u64 {
        let mut least = u64::MAX;
        for (_, stream) in self.streams.iter() {
            if stream.due(self.wait, now) {
                least = least.min(stream.leave);
            }
        }
        least
    }

    /// Closes the open requests of a stream if their wait has ended.
    fn miss(&mut self, name: &Name, (wait, now): (u64, u64), least: u64) -> bool {
        match self.streams.get_mut(name) {
            Some(stream) if stream.due(wait, now) => {
                (stream.open, stream.misses) = (None, stream.misses.saturating_add(1));
                stream.yields = stream.leave > least;
                true
            }
            _ => false,
        }
    }

    fn miss_all(&mut self, now: u64) -> Vec<Name> {
        let least = self.least(now);
        let (names, mut missed) = (keys(&self.streams), Vec::new());
        for i in 0..names.len() {
            if self.miss(&names[i], (self.wait, now), least) {
                missed.push(names[i]);
            }
        }
        missed
    }

    /// The tick of the first request of a stream with no open request.
    fn closed(&self, name: &Name) -> Option<u64> {
        match self.streams.get(name) {
            Some(stream) if stream.open.is_none() => Some(stream.sent.0),
            _ => None,
        }
    }

    /// What makes way is withdrawn, so that no more than a window waits at the holder.
    fn withdraw(&mut self, missed: &[Name]) -> Vec<Message> {
        let mut out = Vec::new();
        for i in 0..missed.len() {
            if let Some(first) = self.closed(&missed[i]) {
                self.mark(missed[i], 0, first);
                out.push(Message::Want(missed[i], 0, 0, 0));
            }
        }
        out
    }

    /// The tick from which the wait runs: that of the oldest open request, which chunks of newer streams do not put off.
    fn oldest(&self) -> u64 {
        let mut heard = self.heard;
        for (_, stream) in self.streams.iter() {
            if stream.open.is_some() {
                heard = heard.min(stream.since);
            }
        }
        heard
    }

    /// The tick at which the wait ends. `busy` is the tick of the last chunk from this peer.
    fn ends(&self, busy: u64) -> u64 {
        // Lanes share a link, so a lane waits for a while longer if other chunks come.
        let heard = self.oldest();
        let due = heard.max(busy.min(heard + REFILL)) + self.wait;
        // A whole wait lies between two ends. So below the cap, requests of different ticks are repeated together.
        due.max((self.ended + self.wait).min(heard + WAIT.1))
    }

    /// Repeats the requests if the wait has ended.
    fn tick(&mut self, now: u64, window: usize, busy: u64) -> Vec<Message> {
        if now < self.ends(busy) {
            return Vec::new();
        }
        // Only what has waited a whole wait closes, and marks go only a wait after `came`.
        let (missed, marks) = (self.miss_all(now), self.stale.len());
        if self.came + self.wait <= now {
            self.stale.clear();
        }
        if missed.is_empty() && self.stale.len() == marks {
            return Vec::new();
        }
        // The window may still be on its way, so only one chunk is to come twice.
        (self.wait, self.ended) = (WAIT.1.min(2 * self.wait), now);
        let mut requests = self.fill(now, window, CHUNK);
        let mut out = self.withdraw(&missed);
        out.append(&mut requests);
        out
    }

    fn renew_one(&mut self, name: &Name, first: u64, now: u64) {
        if let Some(stream) = self.streams.get_mut(name) {
            stream.renew(first, now);
        }
    }

    /// A chunk of a stream that was first asked for at this tick has come.
    fn renew(&mut self, first: u64, now: u64) {
        self.heard = now;
        let names = keys(&self.streams);
        for i in 0..names.len() {
            self.renew_one(&names[i], first, now);
        }
    }

    /// Notes that a chunk has come, counts it against the mark of a dropped stream, and says whether the mark has gone.
    fn note(&mut self, now: u64, name: Name, total: usize, len: usize) -> bool {
        self.came = now;
        let Some(stale) = self.stale.remove(&name) else { return false };
        let (bytes, words) = (stale.0.saturating_sub(len), if total == 0 { stale.1 - 1 } else { stale.1 });
        self.renew(stale.2, now);
        // If all bytes of a dropped stream have come, no word is needed. Those of one that made way are not counted.
        let gone = if total == 0 {
            words == 0
        } else {
            stale.0 > 0 && bytes == 0 && !self.streams.contains_key(&name)
        };
        if !gone {
            self.stale.insert(name, (bytes, words, stale.2));
        }
        gone
    }

    fn take(
        &mut self,
        (now, window): (u64, usize),
        (name, marked): (Name, bool),
        total: usize,
        from: usize,
        bytes: &[u8],
    ) -> (Vec<Message>, Option<Vec<u8>>) {
        let took = now - self.heard;
        let freed = self.note(now, name, total, bytes.len());
        if total == 0 {
            return (if freed { self.fill(now, window, CHUNK) } else { Vec::new() }, None);
        }
        let Some(mut stream) = self.streams.remove(&name) else {
            return (self.fill(now, window, CHUNK), None);
        };
        if stream.done || from >= stream.asked {
            self.streams.insert(name, stream);
            return (Vec::new(), None);
        }
        let first = stream.sent.0;
        self.renew(first, now);
        stream.renew(first, now);
        if from == stream.held.len() {
            self.wait = (WAIT.0 + 2 * took).max(self.wait * 3 / 4).min(WAIT.1);
        }
        let old = self.stale.contains_key(&name);
        let (again, whole) = stream.take((marked, old), total, from, bytes);
        self.streams.insert(name, stream);
        (self.fill(now, window, again), whole)
    }
}

/// Heads, parts and bundles share one window, and tables, keys and blocks have one each.
pub(crate) fn lane((kind, _): Name) -> u8 {
    (kind & !SHARD).max(BUNDLE)
}

/// The streams that a node needs: by peer and name, the order and the most bytes.
pub(crate) type Wanted<P> = BTreeMap<(P, Name), (u64, usize)>;

/// The place, the chunks, and how many of them may come again.
pub(crate) type Asked = (u32, u8, u8);

/// A request that goes on where a waiting one ends joins it.
fn join(waiting: Option<Asked>, new: Asked) -> Asked {
    match waiting {
        Some((at, count, again))
            if new.1 > 0 && at as usize + usize::from(count) * CHUNK == new.0 as usize =>
        {
            (at, count.saturating_add(new.1), again.saturating_add(new.2))
        }
        _ => new,
    }
}

/// What waits after a request. If it drew chunks, only an earlier request that it continues may still wait, and
/// only if that one may yet draw repeats.
pub(crate) fn waits(waiting: Option<Asked>, new: Asked, drew: bool) -> Option<Asked> {
    let joined = join(waiting, new);
    match waiting {
        _ if !drew => Some(joined),
        Some(earlier) if joined != new && earlier.2 > 0 => waiting,
        _ => None,
    }
}

/// All streams of a node, and what it has served.
pub(crate) struct Streams<P> {
    lanes: BTreeMap<(P, u8), Lane>,
    /// The end of what each peer has drawn of each stream.
    served: BTreeMap<(P, Name), usize>,
    /// The bytes of repeats that each peer has drawn, or has let lapse.
    spent: BTreeMap<P, u64>,
    /// The tick of the last chunk from each peer, in any lane.
    busy: BTreeMap<P, u64>,
    ticks: u64,
    /// The bytes of a window.
    pub window: usize,
}

impl<P: Clone + Ord> Streams<P> {
    pub fn new() -> Self {
        let (lanes, served, spent, busy) =
            (BTreeMap::new(), BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        Streams { lanes, served, spent, busy, ticks: 0, window: WINDOW * CHUNK }
    }

    fn prune(&mut self, key: &(P, u8), wanted: &Wanted<P>) -> Vec<Message> {
        match self.lanes.get_mut(key) {
            Some(lane) => lane.prune(self.ticks, &key.0, wanted),
            None => Vec::new(),
        }
    }

    fn want(&mut self, peer: P, name: Name, order: u64, most: usize) {
        let key = (peer, lane(name));
        let mut lane = match self.lanes.remove(&key) {
            Some(lane) => lane,
            None => Lane::new(),
        };
        lane.want(name, order, most);
        self.lanes.insert(key, lane);
    }

    fn fill(&mut self, key: &(P, u8)) -> Vec<Message> {
        match self.lanes.get_mut(key) {
            Some(lane) => lane.fill(self.ticks, self.window, CHUNK),
            None => Vec::new(),
        }
    }

    /// Keeps exactly these streams, and gives the requests to send now.
    pub fn keep(&mut self, wanted: Wanted<P>) -> Vec<(P, Message)> {
        let (before, mut out) = (keys(&self.lanes), Vec::new());
        for i in 0..before.len() {
            let withdrawn = self.prune(&before[i], &wanted);
            address(&mut out, &before[i].0, withdrawn);
        }
        for (key, bound) in wanted.iter() {
            self.want(key.0.clone(), key.1, bound.0, bound.1);
        }
        let after = keys(&self.lanes);
        for i in 0..after.len() {
            let requests = self.fill(&after[i]);
            address(&mut out, &after[i].0, requests);
        }
        out
    }

    fn repeat(&mut self, key: &(P, u8)) -> Vec<Message> {
        let busy = get_or(&self.busy, &key.0, 0);
        match self.lanes.get_mut(key) {
            Some(lane) => lane.tick(self.ticks, self.window, busy),
            None => Vec::new(),
        }
    }

    /// Repeats the requests whose wait has ended, behind the other streams of their round.
    pub fn tick(&mut self) -> Vec<(P, Message)> {
        self.ticks += 1;
        let (lanes, mut out) = (keys(&self.lanes), Vec::new());
        for i in 0..lanes.len() {
            let requests = self.repeat(&lanes[i]);
            address(&mut out, &lanes[i].0, requests);
        }
        out
    }

    /// Takes a chunk of at most [CHUNK] bytes. It gives the next requests to this peer, and the whole stream once it
    /// has ended.
    pub fn take(
        &mut self,
        peer: &P,
        (kind, digest): Name,
        total: usize,
        from: usize,
        bytes: &[u8],
    ) -> (Vec<Message>, Option<Vec<u8>>) {
        let name = (kind & !AGAIN, digest);
        let key = (peer.clone(), lane(name));
        let Some(mut lane) = self.lanes.remove(&key) else { return (Vec::new(), None) };
        self.busy.insert(peer.clone(), self.ticks);
        let taken = lane.take((self.ticks, self.window), (name, kind & AGAIN != 0), total, from, bytes);
        self.lanes.insert(key, lane);
        taken
    }

    /// The end of what the peer has drawn of this stream.
    fn mark(&self, peer: &P, name: Name) -> usize {
        get_or(&self.served, &(peer.clone(), name), 0)
    }

    /// The request to serve. It takes in a waiting one only if nothing of that one has been served.
    pub fn due(&self, peer: &P, name: Name, waiting: Option<Asked>, new: Asked) -> Asked {
        match waiting {
            Some(earlier) if earlier.0 as usize >= self.mark(peer, name) => join(waiting, new),
            _ => new,
        }
    }

    /// The chunks for a request. A peer draws each byte once, and repeats from its allowance.
    pub fn serve(
        &mut self,
        peer: &P,
        name: Name,
        bytes: &Bytes,
        (from, count, mut again): Asked,
    ) -> Vec<Message> {
        let earned = self.earned();
        let (mut mark, mut spent) = (self.mark(peer, name), earned.max(get_or(&self.spent, peer, 0)));
        let (mut out, mut at, mut left) = (Vec::new(), from as usize, WINDOW.min(usize::from(count)));
        while left > 0 && at < bytes.len() {
            let to = bytes.len().min(at + CHUNK);
            // A short chunk counts as a kibibyte.
            let cost = (to - at).max(1024) as u64;
            let fresh = at >= mark;
            if fresh || (again > 0 && spent + cost <= earned + SAVED) {
                let mut kind = name.0;
                if !fresh {
                    (again, spent, kind) = (again - 1, spent + cost, kind | AGAIN);
                }
                mark = mark.max(to);
                out.push(Message::Chunk((kind, name.1), bytes.len() as u32, at as u32, bytes.slice(at..to)));
            }
            (at, left) = (at + CHUNK, left - 1);
        }
        self.served.insert((peer.clone(), name), mark);
        self.spent.insert(peer.clone(), spent);
        out
    }

    /// Forgets what was served of pieces that are gone.
    pub fn forget(&mut self, held: impl Fn(Name) -> bool) {
        let mut gone = Vec::new();
        for (key, _) in self.served.iter() {
            if !held((key.1.0 & !SHARD, key.1.1)) {
                gone.push((key.0.clone(), key.1));
            }
        }
        remove_all(&mut self.served, &gone);
    }

    /// Lets each peer draw this stream anew.
    pub fn renew(&mut self, name: Name) {
        let mut gone = Vec::new();
        for (key, _) in self.served.iter() {
            if key.1 == name {
                gone.push((key.0.clone(), key.1));
            }
        }
        remove_all(&mut self.served, &gone);
    }

    /// Forgets the peers with no stream and no debt.
    pub fn close(&mut self) {
        let mut idle = Vec::new();
        for (key, lane) in self.lanes.iter() {
            if lane.streams.is_empty() {
                idle.push((key.0.clone(), key.1));
            }
        }
        remove_all(&mut self.lanes, &idle);
        self.busy.clear();
        let (earned, mut paid) = (self.earned(), Vec::new());
        for (peer, spent) in self.spent.iter() {
            if *spent <= earned {
                paid.push(peer.clone());
            }
        }
        remove_all(&mut self.spent, &paid);
    }

    fn earned(&self) -> u64 {
        self.ticks * (WINDOW * CHUNK) as u64 / REFILL
    }
}

#[cfg(test)]
#[path = "../tests/twin/streams.rs"]
mod twin;

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::VecDeque;

    const ONE: Name = (HEAD, [1; 48]);
    const TWO: Name = (PART, [2; 48]);

    fn data(chunks: usize) -> Bytes {
        (0..chunks * CHUNK + 5).map(|at| (at % 251) as u8).collect()
    }

    fn wanted(streams: &[(u8, Name, u64)], most: usize) -> Wanted<u8> {
        streams.iter().map(|(peer, name, order)| ((*peer, *name), (*order, most))).collect()
    }

    fn asked(requests: &[(u8, Message)]) -> Vec<(u8, Name, Asked)> {
        let ask = |(peer, request): &(u8, Message)| match request {
            Message::Want(name, at, count, again) => (*peer, *name, (*at, *count, *again)),
            _ => unreachable!(),
        };
        requests.iter().map(ask).collect()
    }

    /// The tick at which a reader holds the data of peer 0, and the chunks that this peer sent. Its
    /// link brings a chunk in each `pace` ticks, and drops the messages that `lost` names.
    fn fetch(bytes: &Bytes, pace: u64, lost: impl Fn(usize) -> bool) -> (u64, usize) {
        let (mut reader, mut holder) = (Streams::new(), Streams::new());
        let mut asks = reader.keep(wanted(&[(0, ONE, 0), (1, ONE, 0)], bytes.len()));
        let (mut link, mut sent, mut count) = (VecDeque::new(), 0, 0);
        for tick in 1..20_000 {
            for (_, name, ask) in asked(&std::mem::take(&mut asks)).into_iter().filter(|ask| ask.0 == 0) {
                count += 1;
                let served = (!lost(count)).then(|| holder.serve(&9, name, bytes, ask));
                for chunk in served.unwrap_or_default() {
                    (sent, count) = (sent + 1, count + 1);
                    link.extend((!lost(count)).then_some(chunk));
                }
            }
            for _ in 0..if pace == 0 { WINDOW } else { usize::from(tick % pace == 0) } {
                let Some(Message::Chunk(name, total, at, chunk)) = link.pop_front() else { break };
                let (requests, whole) = reader.take(&0, name, total as usize, at as usize, &chunk);
                if let Some(whole) = whole {
                    assert_eq!(whole, *bytes);
                    return (tick, sent);
                }
                asks.extend(requests.into_iter().map(|request| (0, request)));
            }
            asks.extend(reader.tick());
            holder.tick();
        }
        panic!("the stream does not end");
    }

    #[test]
    fn a_silent_peer_delays_no_other_stream() {
        assert_eq!(fetch(&data(40), 0, |_| false), (3, 41));
    }

    /// The link brings one chunk in a step, and a round trip takes two steps more.
    #[test]
    fn a_window_of_one_round_trip_keeps_the_link_busy() {
        let (mut reader, mut holder, bytes) = (Streams::new(), Streams::new(), data(9));
        reader.window = 3 * CHUNK;
        let names: Vec<_> = (0..6).map(|k| (0, (HEAD, [k; 48]), u64::from(k))).collect();
        let first = asked(&reader.keep(wanted(&names, 10 * CHUNK)));
        let (mut asks, mut link) = (VecDeque::from([(0, first)]), VecDeque::new());
        let ends = (0..200).position(|now| {
            while let Some((_, due)) = asks.pop_front_if(|(at, _)| *at + 2 <= now) {
                link.extend(due.into_iter().flat_map(|(_, name, ask)| holder.serve(&9, name, &bytes, ask)));
            }
            let Some(Message::Chunk(name, total, at, chunk)) = link.pop_front() else { return false };
            let (requests, whole) = reader.take(&0, name, total as usize, at as usize, &chunk);
            asks.push_back((now + 1, asked(&requests.into_iter().map(|one| (0, one)).collect::<Vec<_>>())));
            whole.is_some() && name == names[5].1
        });
        assert_eq!(ends, Some(61));
        let at = CHUNK as u32;
        assert_eq!(
            [(2 * at, 1, 1), (at, 1, 1)].map(|new| join(Some((0, 2, 0)), new)),
            [(0, 3, 1), (at, 1, 1)]
        );
    }

    #[test]
    fn a_fresh_request_spends_no_repeats_on_a_waiting_one() {
        let (mut holder, bytes, at) = (Streams::new(), data(40), CHUNK as u32);
        assert_eq!(holder.due(&9, TWO, Some((0, 7, 7)), (7 * at, 9, 9)), (0, 16, 16));
        holder.serve(&9, TWO, &bytes, (0, 16, 16));
        let (waiting, new) = (Some((at, 15, 0)), (16 * at, 16, 16));
        let due = holder.due(&9, TWO, waiting, new);
        let chunks = holder.serve(&9, TWO, &bytes, due);
        let fresh = |chunk: &&Message| matches!(chunk, Message::Chunk(name, ..) if *name == TWO);
        assert_eq!((chunks.len(), chunks.iter().filter(fresh).count()), (16, 16));
        assert_eq!(waits(waiting, new, true), None);
        assert_eq!(waits(Some((at, 15, 1)), new, true), Some((at, 15, 1)));
        assert_eq!(waits(waiting, new, false), Some((at, 31, 16)));
    }

    #[test]
    fn a_peer_that_never_confirms_leaves_few_marks() {
        for (filler, most) in [(600, 64 + WINDOW), (599, MARKS)] {
            let mut reader = Streams::new();
            let name = |k: u32| (BLOCK | SHARD, std::array::from_fn(|i| k.to_le_bytes()[i % 4]));
            for k in 1..=20_000u32 {
                // One block a view is drawn from this announcer, and decodes from the others.
                reader.keep(wanted(&[(0, name(k), 0)], 600));
                // The cheater sends filler under the name that was dropped last, once in three ticks.
                reader.take(&0, name(k - 1), 600, 0, &[0; 600][..filler]);
                (0..3).for_each(|_| drop(reader.tick()));
                if k % 2_000 == 0 {
                    reader.close();
                }
            }
            let stale = reader.lanes[&(0, BLOCK)].stale.len();
            assert!(stale <= most, "stale entries {stale}");
        }
    }

    /// An honest holder on a link that keeps its order and loses nothing. The reader drops a stream and wants it again
    /// while chunks of the first request are on their way.
    #[test]
    fn old_chunks_of_a_stream_that_opens_again_draw_one_repeat() {
        let (mut reader, mut holder, bytes) = (Streams::new(), Streams::new(), data(14));
        let one = wanted(&[(0, ONE, 0)], bytes.len());
        let (mut asks, mut link, mut sent) = (reader.keep(one.clone()), VecDeque::new(), 0);
        for step in 0..200 {
            if step == 7 {
                asks.extend(reader.keep(Wanted::new()));
                asks.extend(reader.keep(one.clone()));
            }
            for (_, name, ask) in asked(&std::mem::take(&mut asks)) {
                let chunks = holder.serve(&9, name, &bytes, ask);
                sent += chunks.len();
                link.extend(chunks);
                link.extend((ask.1 == 0).then(|| Message::Chunk(name, 0, 0, Bytes::new())));
            }
            let Some(Message::Chunk(name, total, at, chunk)) = link.pop_front() else { break };
            let requests = reader.take(&0, name, total as usize, at as usize, &chunk).0;
            asks.extend(requests.into_iter().map(|one| (0, one)));
        }
        assert!(reader.lanes[&(0, BUNDLE)].streams[&ONE].done && sent <= 40, "{sent} chunks");
    }

    fn asks(out: Vec<Message>) -> Vec<(u8, Name, Asked)> {
        asked(&out.into_iter().map(|one| (0, one)).collect::<Vec<_>>())
    }

    #[test]
    fn a_gap_whose_repeat_went_to_another_stream_draws_it_at_the_next_chunk() {
        let (mut reader, three) = (Streams::new(), (BUNDLE, [3; 48]));
        let mut streams = wanted(&[(0, ONE, 0), (0, TWO, 0)], 8 * CHUNK);
        reader.keep(streams.clone());
        streams.insert((0, three), (0, 16 * CHUNK));
        reader.keep(streams);
        while reader.tick().is_empty() {}
        // A late chunk puts the first stream in front, and the third one loses its first chunk.
        reader.take(&0, ONE, 8 * CHUNK, 0, &[7; CHUNK]);
        let mut take = |k: usize| asks(reader.take(&0, three, 16 * CHUNK, k * CHUNK, &[7; CHUNK]).0);
        assert!((1..3).flat_map(&mut take).any(|ask| ask.1 == three && ask.2.0 == 0 && ask.2.2 > 0));
    }

    /// The first request is lost. A newer short stream opens in each `gap` ticks, and is answered or dropped.
    #[test]
    fn newer_streams_do_not_put_off_a_lost_request() {
        for (gap, answered) in [(1, true), (3, true), (5, true), (3, false)] {
            let (mut reader, name) = (Streams::new(), |k: u64| (BLOCK | SHARD, [k as u8; 48]));
            reader.keep(wanted(&[(0, name(0), !0)], 600));
            let again = (1..200).find(|now| {
                let k = now / gap + 2;
                let mut out = reader.keep(wanted(&[(0, name(0), !0), (0, name(k), !k)], 600));
                reader.take(&0, name(if answered { k } else { k - 1 }), 560, 0, &[7; 560]);
                reader.take(&0, name(k - 1), 0, 0, &[]);
                out.extend(reader.tick());
                asked(&out).iter().any(|ask| ask.1 == name(0))
            });
            assert!(again.is_some_and(|ticks| ticks <= REFILL + 3 * WAIT.0), "{gap} {again:?}");
        }
    }

    /// Streams of this size open in the first ticks, one in each, on a link that is down until the tick `up`. It gives
    /// the ticks at which each stream is repeated, and the tick at which all are held.
    fn outage(streams: u8, size: usize, up: u64) -> (Vec<Vec<u64>>, u64) {
        let (mut reader, name) = (Streams::new(), |k: u8| (HEAD, [k; 48]));
        let (mut repeats, mut held) = (vec![Vec::new(); streams.into()], 0);
        for now in 1..999 {
            let open: Vec<_> = (0..streams.min(now as u8)).map(|k| (0, name(k), 0)).collect();
            let mut out =
                if now <= u64::from(streams) { reader.keep(wanted(&open, size)) } else { Vec::new() };
            let again = reader.tick();
            asked(&again).iter().for_each(|ask| repeats[usize::from(ask.1.1[0])].push(now));
            out.extend(again);
            while now >= up
                && let Some((_, Message::Want(one, ..))) = out.pop()
            {
                let (more, whole) = reader.take(&0, one, size, 0, &[7; CHUNK][..size]);
                out.extend(more.into_iter().map(|request| (0, request)));
                held += u8::from(whole.is_some());
            }
            if held == streams {
                return (repeats, now);
            }
        }
        panic!("the streams do not end");
    }

    #[test]
    fn lost_requests_of_different_ticks_are_repeated_together() {
        let alone = [4, 12, 28, 60, 124, 252, 508];
        assert_eq!(outage(1, 600, 300), (vec![alone.to_vec()], 508));
        let four = outage(4, 600, 300).0;
        assert!(four[0] == alone && four[1..].iter().all(|newer| *newer == alone[1..]), "{four:?}");
        for (streams, size) in [(2, 600), (7, 600), (16, CHUNK), (20, 600)] {
            assert_eq!(outage(streams, size, 40).1, 60, "{streams}");
        }
    }

    /// An older request stays unanswered, and a newer one is sent just after each of its repeats.
    #[test]
    fn a_newer_request_waits_for_the_next_end_of_a_wait_within_the_cap() {
        for (sent, repeated) in [(4, 12), (5, 28), (125, 381), (253, 509)] {
            let mut reader = Streams::new();
            reader.keep(wanted(&[(0, ONE, 0)], 9));
            (0..sent).for_each(|_| drop(reader.tick()));
            reader.keep(wanted(&[(0, ONE, 0), (0, TWO, 0)], 9));
            let again = (sent + 1..999).find(|_| asked(&reader.tick()).iter().any(|ask| ask.1 == TWO));
            assert_eq!(again, Some(repeated));
        }
    }

    /// Chunks of another lane come all the time.
    #[test]
    fn a_request_that_is_held_back_waits_within_the_cap() {
        let block = (BLOCK | SHARD, [9; 48]);
        let longest = (1..700).step_by(3).map(|sent| {
            let mut reader = Streams::new();
            let mut streams = wanted(&[(0, ONE, 0), (0, block, 0)], 9);
            reader.keep(streams.clone());
            let again = (1..999).find(|now| {
                let out = reader.tick();
                if *now == sent {
                    streams.insert((0, TWO), (0, 9));
                    reader.keep(streams.clone());
                }
                reader.take(&0, block, 9, 0, &[7; 9]);
                asked(&out).iter().any(|ask| ask.1 == TWO)
            });
            again.unwrap() - sent
        });
        assert_eq!(longest.max(), Some(WAIT.1 + REFILL));
    }

    /// Requests of an older round, or newer ones of the same round, wait at the holder. A served chunk is lost.
    #[test]
    fn requests_that_close_together_take_turns_at_the_repeat() {
        for (waiting, order, sent, lost, again) in
            [(1, 0, 0, 5, 28), (1, 1, 1, 0, 28), (3, 0, 0, 5, 124), (3, 1, 1, 0, 124), (9, 0, 0, 2, 1276)]
        {
            let (mut reader, mut holder, bytes) = (Streams::new(), Streams::new(), data(1).slice(..CHUNK));
            let mut streams = Wanted::new();
            let held = (0..2000).find(|now| {
                let mut out = if *now > 0 { reader.tick() } else { Vec::new() };
                holder.tick();
                if *now == sent {
                    streams.extend((0..waiting).map(|k| ((0, (HEAD | SHARD, [k; 48])), (order, CHUNK))));
                }
                if *now == lost {
                    streams.insert((0, TWO), (1, CHUNK));
                }
                out.extend(reader.keep(streams.clone()));
                let own = asked(&out).into_iter().filter(|ask| ask.1 == TWO);
                let chunks: Vec<_> = own.flat_map(|ask| holder.serve(&9, TWO, &bytes, ask.2)).collect();
                *now > lost + 5 && !chunks.is_empty()
            });
            assert_eq!(held, Some(again));
        }
    }

    /// The holder serves each request, and no chunk arrives. Sixteen streams of one chunk open in different ticks.
    #[test]
    fn a_link_that_stalls_carries_one_chunk_again_for_each_wait() {
        let (mut reader, mut holder, bytes) = (Streams::new(), Streams::new(), data(1).slice(..CHUNK));
        let mut again = Vec::new();
        for now in 1..256 {
            let open: Vec<_> = (0..now.min(16) as u8).map(|k| (0, (PART, [k; 48]), 0)).collect();
            let mut out = if now <= 16 { reader.keep(wanted(&open, CHUNK)) } else { Vec::new() };
            out.extend(reader.tick());
            holder.tick();
            for (_, name, ask) in asked(&out) {
                let chunks = holder.serve(&9, name, &bytes, ask);
                let marked =
                    |chunk: &&Message| matches!(chunk, Message::Chunk(name, ..) if name.0 & AGAIN != 0);
                again.extend(chunks.iter().filter(marked).map(|_| now));
            }
        }
        assert_eq!(again, [4, 12, 28, 60, 124, 252]);
    }

    #[test]
    fn a_name_with_a_mark_is_counted_at_the_cap() {
        let mut reader = Streams::new();
        let name = |k: u32| (PART, std::array::from_fn(|i| k.to_le_bytes()[i % 4]));
        (0..=MARKS as u32).chain([5]).for_each(|k| drop(reader.keep(wanted(&[(0, name(k), 0)], 9))));
        reader.keep(Wanted::new());
        let mark = reader.lanes[&(0, BUNDLE)].stale[&name(5)];
        assert_eq!((mark.0, mark.1), (18, 2));
    }

    /// Marks narrow the room to one chunk, so a repeat ends where the reader has come.
    #[test]
    fn an_empty_chunk_at_the_end_of_a_repeat_does_no_harm() {
        let (mut reader, len) = (Streams::new(), 2 * CHUNK + 1);
        for k in 0..15 {
            reader.keep(wanted(&[(0, (PART, [k + 9; 48]), 0)], CHUNK));
            reader.take(&0, (PART, [k + 8; 48]), 9, 0, &[]);
        }
        reader.keep(wanted(&[(0, ONE, 1)], len));
        while reader.tick().is_empty() {}
        (0..2).for_each(|k| drop(reader.take(&0, ONE, len, k * CHUNK, &[7; CHUNK])));
        reader.take(&0, (HEAD | AGAIN, ONE.1), len, 0, &[]);
    }

    /// The chunk of the first stream is lost, and two newer streams of a whole chunk are open at each tick.
    #[test]
    fn newer_streams_leave_the_repeat_to_a_lost_shard() {
        let (mut reader, name) = (Streams::new(), |k: u64| (BLOCK | SHARD, [k as u8; 48]));
        reader.keep(wanted(&[(0, name(0), !0)], CHUNK));
        let repeat = (1..60).find_map(|k| {
            let streams = [0, k, k + 1].map(|k| (0, name(k), !k));
            let mut out = reader.keep(wanted(&streams, CHUNK));
            reader.take(&0, name(k), CHUNK, 0, &[7; CHUNK]);
            out.extend(reader.tick());
            asked(&out).into_iter().find(|ask| ask.1 == name(0))
        });
        assert_eq!(repeat.map(|ask| ask.2), Some((0, 1, 1)));
    }

    #[test]
    fn a_request_that_waits_at_the_holder_closes_no_other_and_clears_no_mark() {
        let (mut reader, three) = (Streams::new(), (BUNDLE, [3; 48]));
        let mut streams = wanted(&[(0, ONE, 0)], 9);
        reader.keep(streams.clone());
        reader.tick();
        streams.extend([((0, TWO), (1, 99 * CHUNK)), ((0, three), (0, 9))]);
        reader.keep(streams.clone());
        streams.remove(&(0, three));
        reader.keep(streams);
        let first = (0..40).find_map(|k| {
            reader.take(&0, TWO, 99 * CHUNK, k * CHUNK, &[7; CHUNK]);
            let out = asked(&reader.tick());
            (!out.is_empty()).then_some(out)
        });
        assert_eq!(first, Some(vec![(0, ONE, (0, 1, 1))]));
        assert!(reader.lanes[&(0, BUNDLE)].stale.contains_key(&three));
    }

    #[test]
    fn chunks_under_a_mark_put_off_the_wait_of_later_requests() {
        let mut reader = Streams::new();
        reader.keep(wanted(&[(0, ONE, 0), (0, TWO, 0)], 99 * CHUNK));
        while reader.tick().is_empty() {}
        reader.keep(wanted(&[(0, TWO, 0)], 99 * CHUNK));
        for k in 0..16 {
            reader.take(&0, ONE, 99 * CHUNK, k * CHUNK, &[7; CHUNK]);
            assert!((0..3).all(|_| reader.tick().is_empty()), "{k}");
        }
    }

    /// A confirmation is lost, and two requests one tick apart get no answer.
    #[test]
    fn silence_frees_a_mark_whatever_the_reader_repeats() {
        let (mut reader, three, four) = (Streams::new(), (BUNDLE, [3; 48]), (BUNDLE, [4; 48]));
        reader.keep(wanted(&[(0, ONE, 0)], 14 * CHUNK));
        let mut streams = wanted(&[(0, TWO, 0)], CHUNK);
        reader.keep(streams.clone());
        reader.tick();
        streams.extend([((0, three), (0, CHUNK)), ((0, four), (1, CHUNK))]);
        reader.keep(streams);
        let asked_at = (2..5000).find(|_| asked(&reader.tick()).iter().any(|ask| ask.1 == four));
        assert_eq!(asked_at, Some(WAIT.0));
    }

    /// A request waits at the holder. Just before its wait ends, another stream is asked for and dropped.
    #[test]
    fn a_fresh_mark_outlasts_the_wait_of_an_older_request() {
        let mut reader = Streams::new();
        let mut streams = wanted(&[(0, ONE, 0)], 9);
        reader.keep(streams.clone());
        (1..WAIT.0).for_each(|_| drop(reader.tick()));
        streams.insert((0, TWO), (0, 15 * CHUNK));
        reader.keep(streams.clone());
        streams.remove(&(0, TWO));
        reader.keep(streams);
        assert_eq!(asked(&reader.tick()), [(0, ONE, (0, 1, 1))]);
        assert!(reader.lanes[&(0, BUNDLE)].stale.contains_key(&TWO));
    }

    /// On a slow link, late chunks come that no stream takes and no mark counts: those of a stream whose mark has gone,
    /// of a stream that has ended, and confirmations. The chunks under a newer mark may stand behind them.
    #[test]
    fn each_chunk_of_a_lane_keeps_its_marks() {
        let [waits, gone, ended, marked, next] = [1, 2, 3, 4, 5].map(|k| (PART, [k; 48]));
        let len = 15 * CHUNK;
        for late in [Some((gone, len)), Some((ended, 9)), Some((gone, 0)), None] {
            let mut reader = Streams::new();
            let with = |name: Option<Name>| {
                let mut streams = wanted(&[(0, waits, 0), (0, ended, 0)], 9);
                streams.extend(name.map(|name| ((0, name), (1, len))));
                streams
            };
            reader.keep(with(Some(gone)));
            reader.take(&0, ended, 9, 0, &[7; 9]);
            reader.keep(with(None));
            while !reader.lanes[&(0, BUNDLE)].stale.is_empty() {
                reader.tick();
            }
            reader.keep(with(Some(marked)));
            reader.keep(with(Some(next)));
            for _ in 0..30 {
                if let Some((name, total)) = late {
                    reader.take(&0, name, total, 0, &[7; 9][..total.min(9)]);
                }
                (0..2).for_each(|_| drop(reader.tick()));
            }
            assert_eq!(reader.lanes[&(0, BUNDLE)].stale.contains_key(&marked), late.is_some(), "{late:?}");
        }
    }

    #[test]
    fn a_late_chunk_of_a_stream_that_made_way_sets_the_wait() {
        let (mut reader, both) = (Streams::new(), wanted(&[(0, ONE, 0), (0, TWO, 0)], 99 * CHUNK));
        reader.keep(both);
        (0..59).for_each(|_| drop(reader.tick()));
        reader.take(&0, ONE, 99 * CHUNK, 0, &[7; CHUNK]);
        assert_eq!(reader.lanes[&(0, BUNDLE)].wait, WAIT.0 + 2 * (59 - 28));
    }

    #[test]
    fn a_gap_of_several_chunks_draws_one_repeat() {
        let mut reader = Streams::new();
        reader.keep(wanted(&[(0, ONE, 0)], 16 * CHUNK));
        let mut take =
            |k: usize| reader.take(&0, (HEAD | AGAIN, ONE.1), 16 * CHUNK, k * CHUNK, &[7; CHUNK]).0.len();
        assert_eq!([0, 3, 4, 1].map(&mut take), [0, 1, 0, 0]);
    }

    #[test]
    fn a_slow_link_carries_few_repeats() {
        for pace in [3, 5, 13, 29, 60, 120] {
            let (ticks, sent) = fetch(&data(40), pace, |_| false);
            assert!(sent <= 41 + 7 && ticks <= 48 * pace, "{pace} {ticks} {sent}");
        }
    }

    #[test]
    fn lost_messages_are_asked_for_again() {
        let (ticks, sent) = fetch(&data(40), 0, |count| count % 7 == 0);
        assert!(sent < 2 * 41 && ticks < 100, "{ticks} {sent}");
        fetch(&data(9), 0, |count| count < 12);
        // The first chunk is lost, then a whole tail.
        assert!(fetch(&data(9), 0, |count| count == 2).0 <= 3);
        assert!(fetch(&data(15), 0, |count| (3..18).contains(&count)).0 <= WAIT.0 + 4);
    }

    #[test]
    fn a_reader_that_starts_again_draws_at_the_pace_of_its_allowance() {
        let (mut reader, mut holder, bytes) = (Streams::new(), Streams::new(), data(160));
        (0..11).for_each(|k| drop(holder.serve(&9, ONE, &bytes, (16 * k * CHUNK as u32, 16, 0))));
        let mut asks = reader.keep(wanted(&[(0, ONE, 0)], bytes.len()));
        let ends = (0..200).position(|_| {
            let mut whole = false;
            for (_, name, ask) in asked(&std::mem::take(&mut asks)) {
                for chunk in holder.serve(&9, name, &bytes, ask) {
                    let Message::Chunk(name, total, at, chunk) = chunk else { unreachable!() };
                    let (requests, done) = reader.take(&0, name, total as usize, at as usize, &chunk);
                    asks.extend(requests.into_iter().map(|request| (0, request)));
                    whole |= done.is_some();
                }
            }
            asks.extend(reader.tick());
            holder.tick();
            whole
        });
        assert!(ends.is_some_and(|ticks| ticks < 110));
    }

    #[test]
    fn only_the_end_of_a_repeat_draws_the_missing_chunks() {
        let mut reader = Streams::new();
        reader.keep(wanted(&[(0, ONE, 0)], 16 * CHUNK));
        let mut take =
            |k: usize| reader.take(&0, (HEAD | AGAIN, ONE.1), 16 * CHUNK, k * CHUNK, &[7; CHUNK]).0.len();
        assert_eq!([0, 2, 3, 4, 5, 1, 6].map(&mut take), [0, 1, 0, 0, 0, 1, 0]);
    }

    #[test]
    fn a_dropped_stream_keeps_its_room_until_the_holder_confirms() {
        for confirmed in [true, false] {
            let mut reader = Streams::new();
            reader.keep(wanted(&[(0, ONE, 0)], 40 * CHUNK));
            assert_eq!(asked(&reader.keep(wanted(&[(0, TWO, 1)], 9))), [(0, ONE, (0, 0, 0))]);
            assert!(reader.take(&0, ONE, 40 * CHUNK, 0, &[7; 8]).0.is_empty());
            if confirmed {
                assert_eq!(reader.take(&0, ONE, 0, 0, &[]).0.len(), 1);
            }
            let later: Vec<_> = (0..WAIT.0 + 1).flat_map(|_| reader.tick()).collect();
            assert_eq!(asked(&later), [(0, TWO, (0, 1, 1))]);
        }
        // Each of its chunks frees room.
        let mut reader = Streams::new();
        reader.keep(wanted(&[(0, ONE, 0)], 40 * CHUNK));
        reader.keep(wanted(&[(0, TWO, 1)], 9));
        assert_eq!(reader.take(&0, ONE, 40 * CHUNK, 0, &[7; CHUNK]).0.len(), 1);
    }

    #[test]
    fn chunks_of_another_lane_put_off_a_repeat_for_a_while() {
        let (mut reader, table) = (Streams::new(), (TABLE | SHARD, [3; 48]));
        reader.keep(wanted(&[(0, ONE, 0), (0, table, 0)], 99 * CHUNK));
        let repeat = (0..99).position(|k| {
            reader.take(&0, ONE, 99 * CHUNK, k * CHUNK, &[7; CHUNK]);
            asked(&reader.tick()).iter().any(|ask| ask.1 == table)
        });
        assert_eq!(repeat, Some((REFILL + WAIT.0 - 1) as usize));
    }

    #[test]
    fn a_fresh_chunk_behind_a_lost_repeat_draws_it() {
        let (mut reader, len) = (Streams::new(), 40 * CHUNK);
        reader.keep(wanted(&[(0, ONE, 0)], len));
        let mut take = |kind: u8, k: usize| {
            let out = reader.take(&0, (kind, ONE.1), len, k * CHUNK, &[7; CHUNK]).0;
            let out: Vec<_> = out.into_iter().map(|one| (0, one)).collect();
            asked(&out).iter().map(|ask| (ask.2.0 as usize / CHUNK, ask.2.1, ask.2.2)).collect::<Vec<_>>()
        };
        // Chunks 1 and 2 are lost, and chunk 3 draws both again.
        assert_eq!(take(HEAD, 0), [(16, 1, 1)]);
        assert_eq!(take(HEAD, 3), [(1, 16, 2)]);
        (4..=16).for_each(|k| assert_eq!(take(HEAD, k), []));
        // The repeat of chunk 1 comes, that of chunk 2 is lost, and fresh chunk 17 follows it.
        assert_eq!(take(HEAD | AGAIN, 1), [(17, 1, 1)]);
        let after = take(HEAD, 17);
        let wait = (1..300).find(|_| !reader.tick().is_empty());
        assert!(
            after.first().is_some_and(|ask| ask.0 == 2),
            "asked {after:?}, next request after {wait:?} ticks"
        );
    }

    #[test]
    fn a_loss_inside_a_repeat_of_a_short_piece_is_seen_at_once() {
        let mut seen = Vec::new();
        for (most, misses) in [(10, 1), (16, 1), (10, 5), (16, 5)] {
            let mut reader = Streams::new();
            reader.keep(wanted(&[(0, ONE, 0)], most * CHUNK));
            reader.take(&0, ONE, 10 * CHUNK, 0, &[7; CHUNK]);
            for _ in 0..misses {
                while reader.tick().is_empty() {}
            }
            let mut at_once = 0;
            for k in [1, 2, 4, 5, 6, 7, 8, 9] {
                let asks = reader.take(&0, (HEAD | AGAIN, ONE.1), 10 * CHUNK, k * CHUNK, &[7; CHUNK]).0;
                at_once += usize::from(k > 3 && !asks.is_empty());
            }
            let ticks = if at_once > 0 { 0 } else { (1..999).find(|_| !reader.tick().is_empty()).unwrap() };
            seen.push((most, misses, ticks));
        }
        assert!(
            seen.iter().all(|one| one.2 == 0),
            "(bound, misses, ticks until chunk 3 is asked for) {seen:?}"
        );
    }

    #[test]
    fn a_stream_that_opens_again_draws_one_chunk_twice() {
        let mut reader = Streams::new();
        let both = wanted(&[(0, ONE, 1), (0, TWO, 2)], 16 * CHUNK);
        reader.keep(both.clone());
        (0..WAIT.0).for_each(|_| drop(reader.tick()));
        reader.lanes.values_mut().for_each(|lane| lane.streams.retain(|name, _| *name == ONE));
        assert_eq!(asked(&reader.keep(wanted(&[(0, ONE, 1)], 16 * CHUNK))), []);
        // An extension draws nothing twice.
        let streams = reader.lanes.values_mut().flat_map(|lane| lane.streams.values_mut());
        streams.for_each(|one| one.open = Some(8 * CHUNK));
        assert_eq!(
            asked(&reader.keep(wanted(&[(0, ONE, 1)], 16 * CHUNK))),
            [(0, ONE, (8 * CHUNK as u32, 8, 0))]
        );
        reader.lanes.values_mut().flat_map(|lane| lane.streams.values_mut()).for_each(|one| one.open = None);
        assert_eq!(asked(&reader.keep(wanted(&[(0, ONE, 1)], 16 * CHUNK))), [(0, ONE, (0, 16, 1))]);
    }

    #[test]
    fn an_older_stream_gets_freed_room_first() {
        let (mut reader, three) = (Streams::new(), (BUNDLE, [3; 48]));
        let mut streams = wanted(&[(0, TWO, 1), (0, three, 2)], 40 * CHUNK);
        streams.insert((0, ONE), (0, 8 * CHUNK));
        assert_eq!(asked(&reader.keep(streams)), [(0, ONE, (0, 8, 8)), (0, TWO, (0, 8, 8))]);
        reader.take(&0, TWO, 40 * CHUNK, 0, &[7; CHUNK]);
        let next = reader.take(&0, ONE, 3, 0, &[7; 3]).0.into_iter().map(|request| (0, request));
        assert_eq!(asked(&next.collect::<Vec<_>>()), [(0, TWO, (9 * CHUNK as u32, 8, 8))]);
    }

    #[test]
    fn older_rounds_go_first_and_a_stalled_stream_makes_way_in_its_round() {
        let mut reader = Streams::new();
        let table = (TABLE | SHARD, [3; 48]);
        let first = reader.keep(wanted(&[(0, ONE, 2), (0, TWO, 1), (0, table, 9)], 99 * CHUNK));
        assert_eq!(asked(&first), [(0, TWO, (0, 16, 16)), (0, table, (0, 16, 16))]);
        let mut other = Streams::new();
        other.keep(wanted(&[(0, ONE, 2), (0, TWO, 1)], 99 * CHUNK));
        assert_eq!(
            asked(&(0..WAIT.0).flat_map(|_| other.tick()).collect::<Vec<_>>()),
            [(0, TWO, (0, 16, 1))]
        );
        reader.keep(wanted(&[(0, ONE, 1), (0, TWO, 1), (0, table, 9)], 99 * CHUNK));
        let later: Vec<_> = (0..WAIT.0).flat_map(|_| reader.tick()).collect();
        assert_eq!(asked(&later), [(0, TWO, (0, 0, 0)), (0, ONE, (0, 16, 16)), (0, table, (0, 16, 1))]);
        // The late answer is still taken.
        assert_eq!(reader.take(&0, TWO, 3, 0, &[7; 3]).1, Some(vec![7; 3]));
        assert_eq!(reader.take(&0, TWO, 3, 0, &[7; 3]).1, None);
        let waits: Vec<_> =
            (1..=1200).filter(|_| asked(&reader.tick()).iter().any(|ask| ask.1 == ONE)).collect();
        assert_eq!(waits, [6, 18, 42, 90, 186, 378, 634, 890, 1146]);
        let moved = asked(&reader.keep(wanted(&[(0, TWO, 1), (1, ONE, 1)], 9)));
        assert_eq!(moved, [(0, ONE, (0, 0, 0)), (0, table, (0, 0, 0)), (1, ONE, (0, 1, 1))]);
    }

    #[test]
    fn short_streams_share_a_window() {
        let names: Vec<_> = (0..100).map(|k| (0, (HEAD | SHARD, [k; 48]), 0)).collect();
        let mut reader = Streams::new();
        assert_eq!(reader.keep(wanted(&names, CHUNK / 4)).len(), 64);
        assert_eq!(reader.keep(wanted(&names, CHUNK / 4)).len(), 0);
        assert_eq!(reader.take(&0, names[7].1, 9, 0, &[1; 9]).0.len(), 1);
        let mut again = asked(&(0..WAIT.0).flat_map(|_| reader.tick()).collect::<Vec<_>>());
        again.retain(|ask| ask.2.1 > 0);
        assert_eq!((again.len(), again[0].1), (64, names[65].1));
        assert_eq!(again.iter().filter(|ask| ask.2.2 == 1).count(), 35 + 4);
        let mut reader = Streams::new();
        let mixed = reader.keep(wanted(&[(0, ONE, 0), (0, TWO, 1), (0, names[0].1, 2)], 8 * CHUNK + 1));
        assert_eq!(asked(&mixed), [(0, ONE, (0, 9, 9)), (0, TWO, (0, 7, 7))]);
    }

    #[test]
    fn chunks_out_of_place_or_above_the_bound_are_not_held() {
        let full = vec![1; CHUNK];
        for (peer, name, total, at, len, goes_on) in [
            (0, ONE, 5 * CHUNK, 0, CHUNK, true),
            (1, ONE, 5 * CHUNK, 0, CHUNK, true),
            (0, TWO, 5 * CHUNK, 0, CHUNK, true),
            (0, ONE, 5 * CHUNK, CHUNK, CHUNK, true),
            (0, ONE, 5 * CHUNK + 1, 0, CHUNK, false),
            (0, ONE, 9, 0, 10, false),
            (0, ONE, 5 * CHUNK, 0, CHUNK - 1, false),
        ] {
            let mut reader = Streams::new();
            reader.keep(wanted(&[(0, ONE, 0)], 5 * CHUNK));
            let (asks, whole) = reader.take(&peer, name, total, at, &full[..len]);
            assert_eq!((asks.len(), whole), (at / CHUNK, None));
            let stream = &reader.lanes[&(0, BUNDLE)].streams[&ONE];
            let taken = (peer, name, at, goes_on) == (0, ONE, 0, true);
            assert_eq!((stream.held.len(), stream.done), (if taken { CHUNK } else { 0 }, !goes_on));
        }
        let mut reader = Streams::new();
        reader.keep(wanted(&[(0, ONE, 0), (0, TWO, 1)], 99 * CHUNK));
        assert_eq!(reader.take(&0, TWO, 3, 0, &[7; 3]).1, None);
    }

    #[test]
    fn each_peer_has_its_own_allowance() {
        let (mut holder, bytes) = (Streams::new(), data(100));
        let draw = |holder: &mut Streams<u8>, peer, at| {
            holder.serve(&peer, ONE, &bytes, (at * CHUNK as u32, 4, 9)).len()
        };
        assert_eq!(holder.serve(&3, ONE, &bytes, (0, 2, 0)).len(), 2);
        assert_eq!(holder.serve(&3, ONE, &bytes, (0, 4, 1)).len(), 3);
        assert_eq!((0..26).map(|k| draw(&mut holder, 1, 4 * k)).sum::<usize>(), 101);
        assert_eq!((0..26).map(|k| draw(&mut holder, 1, 4 * k)).sum::<usize>(), 64);
        assert_eq!((0..26).map(|k| draw(&mut holder, 2, 4 * k)).sum::<usize>(), 101);
        assert_eq!(draw(&mut holder, 2, 0), 4);
        (0..REFILL).for_each(|_| drop(holder.tick()));
        assert_eq!([0; 5].map(|at| draw(&mut holder, 1, at)), [4, 4, 4, 4, 0]);
        (0..100 * REFILL).for_each(|_| drop(holder.tick()));
        assert_eq!((0..26).map(|k| draw(&mut holder, 1, 4 * k)).sum::<usize>(), 64);
        holder.close();
        assert_eq!(draw(&mut holder, 1, 0), 0);
        holder.forget(|_| false);
        assert_eq!((0..26).map(|k| draw(&mut holder, 1, 4 * k)).sum::<usize>(), 101);
        holder.renew(TWO);
        assert_eq!(draw(&mut holder, 1, 0), 0);
        holder.renew(ONE);
        assert_eq!((0..26).map(|k| draw(&mut holder, 1, 4 * k)).sum::<usize>(), 101);
    }

    #[test]
    fn a_confirmation_with_no_mark_ends_no_stream() {
        let mut reader = Streams::new();
        reader.keep(wanted(&[(0, ONE, 0)], 9));
        let (asks, whole) = reader.take(&0, ONE, 0, 0, &[]);
        assert!(asks.is_empty() && whole.is_none());
        assert_eq!(reader.take(&0, ONE, 3, 0, &[7; 3]).1, Some(vec![7; 3]));
    }

    #[test]
    fn chunks_behind_a_gap_lie_in_place_and_within_the_bound() {
        for (at, len, kept) in
            [(CHUNK, CHUNK, 1), (CHUNK + 1, CHUNK, 0), (2 * CHUNK, 9, 1), (2 * CHUNK, 10, 0)]
        {
            let mut reader = Streams::new();
            reader.keep(wanted(&[(0, ONE, 0)], 2 * CHUNK + 9));
            reader.take(&0, ONE, 2 * CHUNK + 9, at, &[7; CHUNK][..len]);
            assert_eq!(reader.lanes[&(0, BUNDLE)].streams[&ONE].ahead.len(), kept, "{at} {len}");
        }
    }

    #[test]
    fn a_mark_stays_while_its_stream_is_kept_and_grows_at_the_cap() {
        let (mut reader, one) = (Streams::new(), wanted(&[(0, ONE, 0)], 9));
        [&one, &Wanted::new(), &one].into_iter().for_each(|now| drop(reader.keep(now.clone())));
        reader.take(&0, ONE, 99, CHUNK, &[7; 9]);
        assert_eq!(reader.lanes[&(0, BUNDLE)].stale[&ONE], (0, 1, 0));
        let name = |k: usize| (PART, std::array::from_fn(|i| k.to_le_bytes()[i % 8]));
        (0..=MARKS).for_each(|k| drop(reader.keep(wanted(&[(0, name(k), 0)], 9))));
        reader.keep(one);
        reader.keep(Wanted::new());
        let stale = &reader.lanes[&(0, BUNDLE)].stale;
        assert_eq!((stale.len(), stale[&ONE]), (MARKS, (18, 3, 0)));
    }

    #[test]
    fn a_holder_counts_short_chunks_serves_one_window_and_forgets_by_piece() {
        let (mut holder, short, shard) = (Streams::new(), data(0), (HEAD | SHARD, ONE.1));
        let repeats = (0..5000).map(|_| holder.serve(&1, TWO, &short, (0, 1, 1)).len()).sum::<usize>();
        assert_eq!(repeats, 1 + SAVED as usize / 1024);
        assert_eq!(holder.serve(&2, shard, &data(40), (0, 255, 0)).len(), WINDOW);
        holder.forget(|name| name == ONE);
        assert_eq!(holder.serve(&2, shard, &data(40), (0, 1, 0)).len(), 0);
    }

    #[test]
    fn f_plus_one_true_shards_give_the_piece() {
        let (piece, other, mut shards) = (data(1), data(2), Shards::default());
        assert!(fragment(7, 1, &piece).len() <= max_fragment(7, piece.len()));
        assert_eq!(shards.take(7, 6, fragment(7, 6, &other)), Some(None));
        assert_eq!(shards.take(7, 7, fragment(7, 7, &other)), Some(None));
        assert_eq!(shards.take(7, 1, fragment(7, 1, &piece)), Some(None));
        assert_eq!(shards.take(7, 1, fragment(7, 1, &piece)), Some(None));
        assert_eq!(shards.take(7, 2, fragment(7, 3, &piece)), None);
        for at in [0, 60, 9000] {
            let mut spoiled = fragment(7, 2, &piece).to_vec();
            spoiled[at] ^= 1;
            assert_eq!(shards.take(7, 2, spoiled.into()), None);
        }
        assert_eq!(shards.take(7, 2, Bytes::from_static(&[0; 47])), None);
        assert_eq!(shards.take(7, 5, fragment(7, 5, &piece)), Some(None));
        assert_eq!(shards.take(7, 3, fragment(7, 3, &piece)), Some(Some(piece.to_vec())));
    }
}
