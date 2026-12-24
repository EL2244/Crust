//! Long messages travel in pieces, at a bounded pace, so that they do not hold up consensus.

use crate::signer::Coins;
use crate::view::Io;
use crate::wire::Message;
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
        Self { coordinator: self.coordinator, serial: self.serial, kind, about }
    }

    fn piece(self, total: usize, offset: usize, body: Vec<u8>) -> Message {
        let Self { serial, kind, about, .. } = self;
        let (coordinator, total, offset) = (self.coordinator as u64, total as u64, offset as u64);
        Message::Piece { coordinator, serial, kind, about, total, offset, body }
    }
}

/// A long message, of which the bytes before `offset` have left.
struct Queued {
    head: Head,
    body: Arc<Vec<u8>>,
    offset: usize,
}

/// A long message that is arriving.
struct Partial {
    head: Head,
    total: u64,
    bytes: Vec<u8>,
}

struct Peer {
    out: Vec<Queued>,
    free: u64,
    partial: Option<Partial>,
}

pub struct Pipe {
    peers: Vec<Peer>,
    most: [usize; 64],
    pumped: u64,
    credit: u64,
    slot: usize,
}

impl Peer {
    fn cancel(&mut self, coordinator: usize, serial: u64) {
        for queued in std::mem::take(&mut self.out) {
            if queued.head.coordinator != coordinator || queued.head.serial != serial {
                self.out.push(queued);
            }
        }
    }

    /// The first message has left up to `end`, and the next piece may leave at the time `free`.
    fn sent(&mut self, end: usize, free: u64) {
        self.free = free;
        if end == self.out[0].body.len() {
            self.out.remove(0);
        } else {
            self.out[0].offset = end;
        }
    }

    /// Adds a piece to the message that is arriving, if it is the next one.
    fn join(&mut self, head: Head, total: u64, offset: u64, body: &[u8]) -> Option<(Head, Vec<u8>)> {
        if offset == 0 {
            self.partial = Some(Partial { head, total, bytes: Vec::new() });
        }
        let mut partial = self.partial.take()?;
        if partial.head != head || partial.total != total || partial.bytes.len() as u64 != offset {
            self.partial = Some(partial);
            return None;
        }
        partial.bytes.extend_from_slice(body);
        if (partial.bytes.len() as u64) < total {
            self.partial = Some(partial);
            return None;
        }
        if partial.bytes.len() as u64 == total { Some((head, partial.bytes)) } else { None }
    }
}

impl Pipe {
    /// A pipe to `n` members, with the greatest length of a message of each kind.
    pub fn new(n: usize, most: [usize; 64]) -> Self {
        let mut peers = Vec::new();
        for _ in 0..n {
            peers.push(Peer { out: Vec::new(), free: 0, partial: None });
        }
        Self { peers, most, pumped: 0, credit: 0, slot: 0 }
    }

    pub fn send(&mut self, to: &[usize], head: Head, body: Vec<u8>, io: &mut Io<impl Coins>) {
        if body.len() <= PIECE / 8 {
            return io.send(to, head.piece(body.len(), 0, body));
        }
        let body = Arc::new(body);
        for i in 0..to.len() {
            self.queue(to[i], head, &body, io);
        }
    }

    fn queue(&mut self, to: usize, head: Head, body: &Arc<Vec<u8>>, io: &mut Io<impl Coins>) {
        if io.me == Some(to) {
            io.send(&[to], head.piece(body.len(), 0, body.to_vec()));
        } else {
            self.peers[to].out.push(Queued { head, body: body.clone(), offset: 0 });
        }
    }

    /// Drops what waits to be sent for a session.
    pub fn cancel(&mut self, coordinator: usize, serial: u64) {
        for i in 0..self.peers.len() {
            self.peers[i].cancel(coordinator, serial);
        }
    }

    pub fn deadline(&self) -> Option<u64> {
        let mut waits = false;
        for i in 0..self.peers.len() {
            waits |= !self.peers[i].out.is_empty();
        }
        if waits { Some(self.pumped + 2) } else { None }
    }

    /// Sends pieces in turn, within `pace` bytes a millisecond.
    pub fn pump(&mut self, pace: u64, io: &mut Io<impl Coins>) {
        let gained = pace * io.now.saturating_sub(self.pumped);
        (self.credit, self.pumped) = ((self.credit + gained).min(pace * 10 + PIECE as u64), io.now);
        let (n, first) = (self.peers.len(), self.slot);
        let mut funded = true;
        for k in 0..n {
            if funded {
                funded = self.feed((first + k) % n, io);
            }
        }
    }

    /// Sends the next piece for one peer, if one is due. It is false if the credit does not cover the piece.
    fn feed(&mut self, to: usize, io: &mut Io<impl Coins>) -> bool {
        if io.now < self.peers[to].free || self.peers[to].out.is_empty() {
            return true;
        }
        let queued = &self.peers[to].out[0];
        let (total, offset) = (queued.body.len(), queued.offset);
        let end = total.min(offset + PIECE);
        if self.credit < (end - offset) as u64 {
            return false;
        }
        io.send(&[to], queued.head.piece(total, offset, queued.body[offset..end].to_vec()));
        (self.credit, self.slot) = (self.credit - (end - offset) as u64, to + 1);
        self.peers[to].sent(end, io.now + GAP);
        true
    }

    /// A whole message, once its last piece is in.
    pub fn take(&mut self, from: usize, message: Message) -> Option<(Head, Vec<u8>)> {
        let Message::Piece { coordinator, serial, kind, about, total, offset, body } = message else {
            return None;
        };
        let head = Head { coordinator: coordinator as usize, serial, kind, about };
        if head.coordinator >= self.peers.len()
            || kind >= 64
            || total > self.most.as_slice()[kind as usize] as u64
        {
            return None;
        }
        if offset == 0 && total == body.len() as u64 {
            return Some((head, body));
        }
        self.peers[from].join(head, total, offset, &body)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_message_is_whole_in_order_and_within_the_length_of_its_kind() {
        let head = Head { coordinator: 1, serial: 2, kind: 3, about: 4 };
        let mut pipe = Pipe::new(4, std::array::from_fn(|kind| 10 * kind));
        let mut take =
            |total, offset, length| pipe.take(0, head.piece(total, offset, vec![0; length])).is_some();
        assert!(take(30, 0, 30) && !take(31, 0, 31));
        assert!(!take(30, 0, 10) && !take(30, 20, 10) && !take(30, 10, 10) && take(30, 20, 10));
        assert!(!take(30, 0, 10) && !take(30, 10, 21));
    }
}
