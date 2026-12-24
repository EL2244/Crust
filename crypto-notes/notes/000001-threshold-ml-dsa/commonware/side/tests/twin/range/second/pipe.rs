//! Long messages travel in pieces, at a bounded pace, so that they do not hold up consensus.

use crate::signer::Coins;
use crate::view::Io;
use crate::wire::Message;
use std::collections::VecDeque;
use std::sync::Arc;

/// Bytes of a piece.
const PIECE: usize = 63 * 1024;
/// Milliseconds between two pieces for one peer.
const GAP: u64 = 12;

/// Milliseconds that this many bytes take to one peer.
pub fn duration(bytes: usize) -> u64 {
    (bytes / PIECE) as u64 * GAP
}

/// What a message is about.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Head {
    pub coordinator: usize,
    pub serial: u64,
    pub kind: u64,
    pub about: u64,
}

impl Head {
    pub fn with(self, kind: u64, about: u64) -> Self {
        Self { kind, about, ..self }
    }

    fn piece(self, total: usize, offset: usize, body: Vec<u8>) -> Message {
        let Self { serial, kind, about, .. } = self;
        let (coordinator, total, offset) = (self.coordinator as u64, total as u64, offset as u64);
        Message::Piece { coordinator, serial, kind, about, total, offset, body }
    }
}

#[derive(Clone, Default)]
struct Peer {
    out: VecDeque<(Head, Arc<Vec<u8>>, usize)>,
    free: u64,
    /// The one long message that is arriving.
    partial: Option<(Head, u64, Vec<u8>)>,
}

pub struct Pipe {
    peers: Vec<Peer>,
    most: [usize; 64],
    pumped: u64,
    credit: u64,
    slot: usize,
}

impl Pipe {
    /// A pipe to `n` members, with the greatest length of a message of each kind.
    pub fn new(n: usize, most: [usize; 64]) -> Self {
        Self { peers: vec![Peer::default(); n], most, pumped: 0, credit: 0, slot: 0 }
    }

    pub fn send(
        &mut self,
        to: impl IntoIterator<Item = usize>,
        head: Head,
        body: Vec<u8>,
        io: &mut Io<impl Coins>,
    ) {
        if body.len() <= PIECE / 8 {
            return io.send(&to.into_iter().collect::<Vec<_>>(), head.piece(body.len(), 0, body));
        }
        let body = Arc::new(body);
        for to in to {
            if io.me == Some(to) {
                io.send(&[to], head.piece(body.len(), 0, body.to_vec()));
            } else {
                self.peers[to].out.push_back((head, body.clone(), 0));
            }
        }
    }

    /// Drops what waits to be sent for a session.
    pub fn cancel(&mut self, coordinator: usize, serial: u64) {
        let other = |head: &Head| (head.coordinator, head.serial) != (coordinator, serial);
        self.peers.iter_mut().for_each(|peer| peer.out.retain(|(head, ..)| other(head)));
    }

    pub fn deadline(&self) -> Option<u64> {
        self.peers.iter().any(|peer| !peer.out.is_empty()).then_some(self.pumped + 2)
    }

    /// Sends pieces in turn, within `pace` bytes a millisecond.
    pub fn pump(&mut self, pace: u64, io: &mut Io<impl Coins>) {
        let gained = pace * io.now.saturating_sub(self.pumped);
        (self.credit, self.pumped) = ((self.credit + gained).min(pace * 10 + PIECE as u64), io.now);
        let (n, first) = (self.peers.len(), self.slot);
        for to in (0..n).map(|k| (first + k) % n) {
            let peer = &mut self.peers[to];
            let Some((head, body, offset)) = peer.out.front_mut().filter(|_| io.now >= peer.free) else {
                continue;
            };
            let end = body.len().min(*offset + PIECE);
            let Some(credit) = self.credit.checked_sub((end - *offset) as u64) else {
                return;
            };
            io.send(&[to], head.piece(body.len(), *offset, body[*offset..end].to_vec()));
            (self.credit, self.slot, *offset, peer.free) = (credit, to + 1, end, io.now + GAP);
            if end == body.len() {
                peer.out.pop_front();
            }
        }
    }

    /// A whole message, once its last piece is in.
    pub fn take(&mut self, from: usize, message: Message) -> Option<(Head, Vec<u8>)> {
        let Message::Piece { coordinator, serial, kind, about, total, offset, body } = message else {
            return None;
        };
        let head = Head { coordinator: coordinator as usize, serial, kind, about };
        if head.coordinator >= self.peers.len() || total > *self.most.get(kind as usize)? as u64 {
            return None;
        }
        if offset == 0 && total == body.len() as u64 {
            return Some((head, body));
        }
        let partial = &mut self.peers[from].partial;
        if offset == 0 {
            *partial = Some((head, total, Vec::new()));
        }
        let (_, _, bytes) =
            partial.as_mut().filter(|(h, t, bytes)| (*h, *t, bytes.len() as u64) == (head, total, offset))?;
        bytes.extend_from_slice(&body);
        if (bytes.len() as u64) < total {
            return None;
        }
        partial.take().map(|(head, _, bytes)| (head, bytes)).filter(|(_, bytes)| bytes.len() as u64 == total)
    }
}
