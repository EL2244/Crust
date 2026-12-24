//! Messages of the preparation. Long ones travel in pieces, at a bounded pace, so that they do not hold up consensus.

use bytes::Bytes;
use freshet::prepare::shape::{ECHO_LEN, KEM_LEN, KEY_BODY_LEN, SEED, SEED_LEN, SPOT_TESTS, VIEW};
use freshet::prepare::{Group, Shape};
use freshet::table::{ENTRY_LEN, number};
use freshet::{PK_LEN, SIG_LEN};
use mldsa::Xof;
use std::collections::{BTreeMap, VecDeque};
use zeroize::Zeroize;

/// Bytes of a piece.
pub const PIECE: usize = 32 * 1024;
/// Bytes before the data of a piece.
pub const HEAD: usize = 27;
/// The longest message on the channel.
pub const MAX_MESSAGE: usize = HEAD + PIECE;

/// Bytes of the digest of a front or a file.
pub const DIGEST: usize = 48;
pub(super) const FRONT: &[u8] = b"freshet/front";
pub(crate) const FILE: &[u8] = b"freshet/file";

pub(crate) fn digest(label: &[u8], bytes: &[u8]) -> [u8; DIGEST] {
    let mut out = [0; DIGEST];
    Xof::labelled(label).with(bytes).finish().squeeze(&mut out);
    out
}

/// The requests of the coordinator, in their order. A reply has the kind of its request plus [`REPLY`].
pub const INVITE: u8 = 0;
pub const JOIN: u8 = 1;
pub const DEAL: u8 = 2;
pub const LIST: u8 = 3;
pub const CHECK: u8 = 4;
pub const ECHO: u8 = 5;
pub const SPARES: u8 = 6;
pub const SHOW: u8 = 7;
pub const PLAN: u8 = 8;
pub const OPEN: u8 = 9;
pub const TABLE: u8 = 10;
/// The repair of parcels that did not arrive: to the dealer, back, and on to the receiver.
pub const FETCH: u8 = 11;
pub const RELAY: u8 = 12;
pub const REPLY: u8 = 16;
pub const SUPPLY: u8 = REPLY + FETCH;
/// From member to member.
pub const PARCEL: u8 = 32;
pub const COLUMN: u8 = 33;
pub const CARD: u8 = 34;
pub const RETIRE: u8 = 35;

/// What a message is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Head {
    /// The first bytes of the domain of the term.
    pub term: [u8; 8],
    /// The epoch that the session serves.
    pub epoch: u64,
    pub attempt: u8,
    pub kind: u8,
    /// The member whose parcel is repaired.
    pub about: u8,
}

impl Head {
    fn piece(&self, body: &[u8], at: usize) -> Vec<u8> {
        let mut out = self.term.to_vec();
        out.extend_from_slice(&self.epoch.to_be_bytes());
        out.extend_from_slice(&[self.attempt, self.kind, self.about]);
        out.extend_from_slice(&(body.len() as u32).to_be_bytes());
        out.extend_from_slice(&(at as u32).to_be_bytes());
        out.extend_from_slice(&body[at..body.len().min(at + PIECE)]);
        out
    }

    /// The head, the whole length, the place and the data, if they form a piece.
    pub fn read(message: &[u8]) -> Option<(Head, usize, usize, &[u8])> {
        if message.len() < HEAD {
            return None;
        }
        let mut term = [0; 8];
        term.copy_from_slice(&message[..8]);
        let (attempt, kind, about) = (message[16], message[17], message[18]);
        let head = Head { term, epoch: number(message, 8, 8), attempt, kind, about };
        let (total, at) = (number(message, 19, 4) as usize, number(message, 23, 4) as usize);
        let data = &message[HEAD..];
        let whole =
            at % PIECE == 0 && data.len() == total.checked_sub(at)?.min(PIECE) && (at < total || at == 0);
        if whole { Some((head, total, at, data)) } else { None }
    }
}

/// The bytes of values mod q, at 23 bits each.
fn packed(values: usize) -> usize {
    (23 * values).div_ceil(8)
}

/// The greatest length of a message of this kind.
pub fn longest(group: &Group, shape: &Shape, kind: u8) -> usize {
    let (n, d) = (group.setting.n, group.setting.f + 1);
    let parcel = KEM_LEN + packed(shape.low(group) + shape.high(group));
    match kind {
        JOIN => 64 * n,
        LIST => DIGEST * n,
        DEAL => n * (1 + group.shown_join_len()),
        ECHO | SPARES | OPEN => ECHO_LEN * (n + 1),
        PLAN => KEY_BODY_LEN * shape.keys() + 2 * n,
        TABLE => SEED_LEN * d * shape.keys() + ENTRY_LEN * shape.views,
        RELAY | PARCEL => shape.front_len(group) + parcel,
        SUPPLY => parcel,
        COLUMN => packed(VIEW * shape.views) + ECHO_LEN,
        CARD => 64 + shape.encode().len() + PK_LEN * shape.keys() + group.setting.list_len(group.setting.t),
        kind if kind < REPLY => n,
        kind => match kind - REPLY {
            JOIN => KEM_LEN * n + SIG_LEN,
            DEAL => shape.front_len(group) + shape.listed_at(group, shape.lots(group)),
            CHECK => n + (d - 1) * (64 + parcel),
            SPARES => packed(n * (shape.opened() + SPOT_TESTS)),
            SHOW => n * shape.showing_len(group),
            OPEN => packed(SEED * (d * shape.keys() + n)),
            _ => SIG_LEN.max(ECHO_LEN * n),
        },
    }
}

/// A long message that is arriving. Pieces may come in any order, and only what came takes room.
struct Partial {
    head: Head,
    total: usize,
    pieces: BTreeMap<usize, Vec<u8>>,
}

impl Partial {
    fn join(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.total);
        for piece in self.pieces.values() {
            out.extend_from_slice(piece);
        }
        out
    }
}

/// The messages that arrive from one peer, one for each kind and member that it is about.
#[derive(Default)]
pub struct Arrivals(BTreeMap<u64, Partial>);

impl Arrivals {
    /// What has come of this message. What came of another one of its kind is dropped.
    fn partial(&mut self, key: u64, head: Head, total: usize) -> Partial {
        if let Some(partial) = self.0.remove(&key)
            && partial.head == head
            && partial.total == total
        {
            return partial;
        }
        Partial { head, total, pieces: BTreeMap::new() }
    }

    /// A whole message, once its last piece is in. The caller has bounded the length, and which heads it takes.
    pub fn take(&mut self, head: Head, total: usize, at: usize, data: &[u8]) -> Option<Vec<u8>> {
        if total == data.len() {
            return Some(data.to_vec());
        }
        let key = 256 * u64::from(head.kind) + u64::from(head.about);
        let mut partial = self.partial(key, head, total);
        partial.pieces.insert(at, data.to_vec());
        if partial.pieces.len() == total.div_ceil(PIECE) {
            return Some(partial.join());
        }
        self.0.insert(key, partial);
        None
    }
}

/// The messages for one member, each with the place of its next piece.
type Queue = VecDeque<(Head, Bytes, usize)>;

/// What waits to be sent, for each member.
#[derive(Default)]
pub struct Pipe {
    out: Vec<Queue>,
    credit: u64,
    pumped: u64,
    next: usize,
    /// For each member, the time of the first refusal in a row.
    refused: Vec<Option<u64>>,
}

fn sift(queue: &mut Queue, keep: &impl Fn(&Head) -> bool) {
    for _ in 0..queue.len() {
        if let Some(message) = queue.pop_front()
            && keep(&message.0)
        {
            queue.push_back(message);
        }
    }
}

fn waiting(queue: &Queue) -> usize {
    let mut bytes = 0;
    for k in 0..queue.len() {
        bytes += queue[k].1.len() - queue[k].2;
    }
    bytes
}

impl Pipe {
    pub fn put(&mut self, to: usize, head: Head, body: Bytes) {
        while self.out.len() <= to {
            self.out.push(VecDeque::new());
            self.refused.push(None);
        }
        self.out[to].push_back((head, body, 0));
    }

    fn retain(&mut self, keep: impl Fn(&Head) -> bool) {
        for to in 0..self.out.len() {
            sift(&mut self.out[to], &keep);
            if self.out[to].is_empty() {
                self.refused[to] = None;
            }
        }
    }

    /// Drops the messages of a run, and keeps cards and calls to retire.
    pub fn drop_run(&mut self) {
        self.retain(|head| head.kind >= CARD);
    }

    /// Drops the calls to retire.
    pub fn drop_calls(&mut self) {
        self.retain(|head| head.kind != RETIRE);
    }

    pub fn clear(&mut self) {
        self.retain(|_| false);
    }

    #[cfg(test)]
    pub(crate) fn keep(&mut self, keep: impl Fn(&Head) -> bool) {
        self.retain(keep);
    }

    pub fn is_empty(&self) -> bool {
        let mut empty = true;
        for to in 0..self.out.len() {
            empty = empty && self.out[to].is_empty();
        }
        empty
    }

    /// The bytes that wait.
    pub fn backlog(&self) -> usize {
        let mut bytes = 0;
        for to in 0..self.out.len() {
            bytes += waiting(&self.out[to]);
        }
        bytes
    }

    /// The next piece for this member.
    fn piece(&self, to: usize) -> Option<Vec<u8>> {
        let (head, body, at) = self.out[to].front()?;
        Some(head.piece(body, *at))
    }

    /// The piece of these bytes has left.
    fn sent(&mut self, to: usize, bytes: u64) {
        self.credit -= bytes;
        self.refused[to] = None;
        if let Some((head, body, at)) = self.out[to].pop_front()
            && at + PIECE < body.len()
        {
            self.out[to].push_front((head, body, at + PIECE));
        }
    }

    /// The network has refused the piece.
    fn refuse(&mut self, to: usize, now: u64, wait: u64) {
        let first = self.refused[to].unwrap_or(now);
        self.refused[to] = Some(first);
        if now > first + wait {
            self.out[to].clear();
            self.refused[to] = None;
        }
    }

    /// The turn of one member. It tells whether a piece left, or None if the credit does not cover the piece, which
    /// is then wiped.
    fn turn(
        &mut self,
        to: usize,
        now: u64,
        wait: u64,
        send: &mut impl FnMut(usize, Vec<u8>) -> bool,
    ) -> Option<bool> {
        let Some(mut piece) = self.piece(to) else { return Some(false) };
        let bytes = piece.len() as u64;
        if bytes > self.credit {
            piece.zeroize();
            return None;
        }
        let left = send(to, piece);
        if left {
            self.sent(to, bytes);
        } else {
            self.refuse(to, now, wait);
        }
        Some(left)
    }

    /// Sends pieces in turn, within `rate` bytes per millisecond. A piece that the network refuses waits, and all for
    /// that member goes after `wait` milliseconds of refusals.
    pub fn pump(&mut self, now: u64, rate: u64, wait: u64, mut send: impl FnMut(usize, Vec<u8>) -> bool) {
        self.drive(now, rate, wait, &mut send);
    }

    fn drive(&mut self, now: u64, rate: u64, wait: u64, send: &mut impl FnMut(usize, Vec<u8>) -> bool) {
        let gained = rate.saturating_mul(now.saturating_sub(self.pumped));
        let most = rate.saturating_mul(4).saturating_add(MAX_MESSAGE as u64);
        (self.credit, self.pumped) = (self.credit.saturating_add(gained).min(most), now);
        let mut idle = 0;
        while idle < self.out.len() {
            let to = self.next % self.out.len();
            let turn = self.turn(to, now, wait, send);
            idle = after(turn, idle, self.out.len());
            if turn.is_some() {
                self.next = to + 1;
            }
        }
    }
}

/// The count of members in a row that sent nothing. It is set to all when the credit is spent.
fn after(turn: Option<bool>, idle: usize, all: usize) -> usize {
    match turn {
        Some(true) => 0,
        Some(false) => idle + 1,
        None => all,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pieces_join_in_any_order_and_leave_at_the_rate() {
        let head = Head { term: [1; 8], epoch: 2, attempt: 3, kind: PARCEL, about: 0 };
        let body: Bytes = (0..3 * PIECE + 5).map(|i| (i % 251) as u8).collect();
        let (mut pipe, mut sent) = (Pipe::default(), Vec::new());
        pipe.put(1, head, body.clone());
        for now in 1..=40 {
            pipe.pump(now, 3000, 0, |_, piece| {
                sent.push((now, piece));
                true
            });
        }
        assert!(pipe.is_empty());
        assert_eq!(sent.iter().map(|s| s.0).collect::<Vec<_>>(), [11, 22, 33, 33]);
        let feed = |order: &[usize]| {
            let mut arrivals = Arrivals::default();
            let mut take = |i: &usize| {
                let (head, total, at, data) = Head::read(&sent[*i].1).unwrap();
                arrivals.take(head, total, at, data)
            };
            order.iter().filter_map(&mut take).last()
        };
        assert_eq!(feed(&[3, 1, 1, 0, 2]), Some(body.to_vec()));
        assert_eq!(feed(&[0, 1, 3]), None);
        let mut arrivals = Arrivals::default();
        let long = vec![1; PIECE + 1];
        let firsts = [PARCEL, COLUMN, CARD].map(|kind| (kind, 0)).into_iter();
        let whole =
            firsts.chain([PARCEL, COLUMN, CARD].map(|kind| (kind, PIECE))).filter_map(|(kind, at)| {
                arrivals.take(Head { kind, ..head }, long.len(), at, &long[at..long.len().min(at + PIECE)])
            });
        assert_eq!(whole.count(), 3);
        assert!(Head::read(&sent[0].1[..HEAD + 9]).is_none() && Head::read(&sent[3].1[..HEAD - 1]).is_none());
    }

    #[test]
    fn a_refusal_ends_with_its_queue() {
        let head = Head { term: [1; 8], epoch: 2, attempt: 3, kind: PARCEL, about: 0 };
        let mut pipe = Pipe::default();
        pipe.put(0, head, Bytes::from_static(&[1]));
        pipe.pump(1, 3000, 50, |_, _| false);
        pipe.clear();
        pipe.put(0, head, Bytes::from_static(&[2]));
        pipe.pump(100, 3000, 50, |_, _| false);
        assert!(!pipe.is_empty());
        pipe.pump(151, 3000, 50, |_, _| false);
        assert!(pipe.is_empty());
    }

    #[test]
    fn a_short_piece_of_a_long_message_takes_little_room() {
        let head = Head { term: [1; 8], epoch: 2, attempt: 3, kind: PARCEL, about: 0 };
        let mut arrivals = Arrivals::default();
        for pieces in [1000, 1001] {
            assert_eq!(arrivals.take(head, pieces * PIECE + 1, pieces * PIECE, &[7]), None);
        }
        let held = arrivals.0.values().flat_map(|partial| partial.pieces.values()).map(Vec::capacity);
        assert!(held.sum::<usize>() < PIECE);
    }
}
