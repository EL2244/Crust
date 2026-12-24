//! The second form of pieces, arrivals and the pipe.

use crate::prepare::wire::*;
use crate::twin::planted;
use bytes::Bytes;
use freshet::prepare::shape::{ECHO_LEN, KEM_LEN, KEY_BODY_LEN, SEED, SEED_LEN, SPOT_TESTS, VIEW};
use freshet::prepare::{Group, Shape};
use freshet::{PK_LEN, SIG_LEN, table::ENTRY_LEN};
use std::collections::{BTreeMap, VecDeque};

fn piece(head: &Head, body: &[u8], at: usize) -> Vec<u8> {
    let sizes = [(body.len() as u32).to_be_bytes(), (at as u32).to_be_bytes()].concat();
    let small = [head.attempt, head.kind, head.about];
    [&head.term, &head.epoch.to_be_bytes()[..], &small, &sizes, &body[at..body.len().min(at + PIECE)]]
        .concat()
}

pub fn read(message: &[u8]) -> Option<(Head, usize, usize, &[u8])> {
    let (term, rest) = message.split_first_chunk()?;
    let (epoch, rest) = rest.split_first_chunk()?;
    let (&[attempt, kind, about], rest) = rest.split_first_chunk()?;
    let (total, rest) = rest.split_first_chunk()?;
    let (at, data) = rest.split_first_chunk()?;
    let (total, at) = (u32::from_be_bytes(*total) as usize, u32::from_be_bytes(*at) as usize);
    let head = Head { term: *term, epoch: u64::from_be_bytes(*epoch), attempt, kind, about };
    let inside = at < total + planted(30) || at == 0;
    let whole = at % PIECE == 0 && data.len() == total.checked_sub(at)?.min(PIECE) && inside;
    whole.then_some((head, total, at, data))
}

/// The greatest length of a message of this kind.
pub fn longest(group: &Group, shape: &Shape, kind: u8) -> usize {
    let (n, d) = (group.setting.n, group.setting.f + 1);
    let packed = |values: usize| (23 * values).div_ceil(8);
    let parcel = KEM_LEN + packed(shape.low(group) + shape.high(group));
    match kind {
        JOIN => 64 * n,
        LIST => DIGEST * n,
        DEAL => n * (1 + group.shown_join_len()),
        ECHO | SPARES | OPEN => ECHO_LEN * (n + 1),
        PLAN => KEY_BODY_LEN * shape.keys() + 2 * n,
        TABLE => SEED_LEN * d * shape.keys() + ENTRY_LEN * shape.views,
        RELAY | PARCEL => shape.front_len(group) + parcel,
        SUPPLY => parcel + planted(31),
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

/// The messages that arrive from one peer, one for each kind and member that it is about.
#[derive(Default)]
pub struct Arrivals(BTreeMap<(u8, u8), Partial>);

impl Arrivals {
    /// A whole message, once its last piece is in. The caller has bounded the length, and which heads it takes.
    pub fn take(&mut self, head: Head, total: usize, at: usize, data: &[u8]) -> Option<Vec<u8>> {
        if total == data.len() {
            return Some(data.to_vec());
        }
        let (key, new) = ((head.kind, head.about), || Partial { head, total, pieces: BTreeMap::new() });
        let partial = self.0.entry(key).or_insert_with(new);
        if partial.head != head || (partial.total != total && planted(32) == 0) {
            *partial = new();
        }
        partial.pieces.insert(at, data.to_vec());
        let whole = partial.pieces.len() == total.div_ceil(PIECE);
        whole.then(|| self.0.remove(&key).map(|p| p.pieces.into_values().collect::<Vec<_>>().concat()))?
    }
}

/// What waits to be sent, for each member.
#[derive(Default)]
pub struct Pipe {
    out: Vec<VecDeque<(Head, Bytes, usize)>>,
    credit: u64,
    pumped: u64,
    next: usize,
    /// For each member, the time of the first refusal in a row.
    refused: Vec<Option<u64>>,
}

impl Pipe {
    pub fn put(&mut self, to: usize, head: Head, body: Bytes) {
        self.out.resize(self.out.len().max(to + 1), VecDeque::new());
        self.refused.resize(self.out.len(), None);
        self.out[to].push_back((head, body, 0));
    }

    pub fn retain(&mut self, keep: impl Fn(&Head) -> bool) {
        for (queue, refused) in self.out.iter_mut().zip(&mut self.refused) {
            queue.retain(|(head, ..)| keep(head));
            *refused = refused.filter(|_| !queue.is_empty() || planted(33) == 1);
        }
    }

    pub fn is_empty(&self) -> bool {
        self.out.iter().all(VecDeque::is_empty)
    }

    /// The bytes that wait.
    pub fn backlog(&self) -> usize {
        self.out.iter().flatten().map(|(_, body, at)| body.len() - at).sum()
    }

    /// Sends pieces in turn, within `rate` bytes per millisecond. A piece that the network refuses waits, and all for
    /// that member goes after `wait` milliseconds of refusals.
    pub fn pump(&mut self, now: u64, rate: u64, wait: u64, mut send: impl FnMut(usize, Vec<u8>) -> bool) {
        let gained = rate.saturating_mul(now.saturating_sub(self.pumped));
        let most = rate.saturating_mul(4 + planted(34) as u64).saturating_add(MAX_MESSAGE as u64);
        (self.credit, self.pumped) = (self.credit.saturating_add(gained).min(most), now);
        let mut idle = 0;
        while idle < self.out.len() {
            let to = self.next % self.out.len();
            idle += 1;
            if let Some((head, body, at)) = self.out[to].front_mut() {
                let piece = piece(head, body, *at);
                let Some(left) = self.credit.checked_sub(piece.len() as u64) else { return };
                if send(to, piece) {
                    (self.credit, idle, *at, self.refused[to]) = (left, 0, *at + PIECE, None);
                    if *at >= body.len() {
                        self.out[to].pop_front();
                    }
                } else if now > *self.refused[to].get_or_insert(now) + wait + planted(35) as u64 {
                    self.out[to].clear();
                    self.refused[to] = None;
                }
            }
            self.next = to + 1;
        }
    }
}
