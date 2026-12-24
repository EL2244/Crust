//! What the protocols need from a network: channels between the parties of one session.
//!
//! A deployment implements [`Link`] and hands the protocols a [`Net`], which also meters their costs.

#[cfg(feature = "cheat")]
pub mod adversary;
pub mod cheat;
mod clock;
mod error;
pub mod memory;
pub mod meter;

pub use error::{Error, Result, ensure};
pub use meter::Meter;

use std::time::Duration;

/// A private, authenticated, ordered message channel to one peer, for one session.
///
/// Each message carries the sender's causal `depth`, which is used only to count rounds. A link that
/// has no use for that count can drop it and return 0.
pub trait Link: Send {
    /// Sends one message. Must not wait for the peer to call `recv`, so that two parties can both
    /// send before they receive. If a link limits what it queues, a session that needs more fails.
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()>;

    /// Receives one message, which must be exactly as long as `message`, and returns its depth.
    fn recv(&mut self, message: &mut [u8]) -> Result<u32>;

    /// The bytes that a message of `length` bytes takes, with framing and authentication tags.
    fn wire_length(&self, length: usize) -> usize {
        length
    }
}

/// One party's channels to all the others. Parties are numbered from 0 within the session.
pub struct Net {
    me: usize,
    links: Vec<Option<Box<dyn Link>>>,
    name: [u8; 32],
    meter: Meter,
}

impl Net {
    /// `links[j]` leads to party `j`; the only `None` marks this party. The meter counts the CPU
    /// time of the calling thread.
    ///
    /// `members` starts the session's [`name`](Self::name). It must list the parties in order, by the
    /// identities that the links authenticate, and may hold further context. Party numbers are not enough:
    /// parties with different lists could then share a session, in which corrupt parties relay, and so read,
    /// what honest ones send each other. An honest majority on every list does not prevent this.
    pub fn new(links: Vec<Option<Box<dyn Link>>>, members: &[u8]) -> Self {
        Self::with_cpu_clock(links, members, clock::thread_cpu_time)
    }

    /// [`new`](Self::new) with another measure of CPU time.
    pub fn with_cpu_clock(
        links: Vec<Option<Box<dyn Link>>>,
        members: &[u8],
        cpu_clock: fn() -> Duration,
    ) -> Self {
        assert_eq!(links.iter().filter(|link| link.is_none()).count(), 1);
        let me = links.iter().position(Option::is_none).expect("counted above");
        let mut net = Self { me, links, name: [0; 32], meter: Meter::new(cpu_clock) };
        net.bind(members);
        net
    }

    /// Adds `context`, which all parties must give alike, to the [`name`](Self::name) of the session.
    pub fn bind(&mut self, context: &[u8]) {
        self.name = tf_core::shake::tagged_hash("tf-net session name", &[&self.name, context]).bytes();
    }

    /// A digest of the members and of everything bound since. Parties must compare it before they use a
    /// secret.
    pub fn name(&self) -> [u8; 32] {
        self.name
    }

    /// This party's number.
    pub fn me(&self) -> usize {
        self.me
    }

    /// The number of parties, including this one.
    pub fn parties(&self) -> usize {
        self.links.len()
    }

    /// The other parties, in increasing order.
    pub fn peers(&self) -> impl Iterator<Item = usize> + Clone + use<> {
        let me = self.me;
        (0..self.parties()).filter(move |&party| party != me)
    }

    /// The running costs of this party.
    pub fn meter(&mut self) -> &mut Meter {
        &mut self.meter
    }

    /// Sends one message.
    pub fn send(&mut self, to: usize, message: &[u8]) -> Result<()> {
        let link = self.links[to].as_mut().expect("no link to oneself");
        let depth = self.meter.record_send(link.wire_length(message.len()));
        link.send(depth, message)
    }

    /// Receives one message. The receiver always fixes the length; any other is an error.
    pub fn recv_into(&mut self, from: usize, message: &mut [u8]) -> Result<()> {
        let link = self.links[from].as_mut().expect("no link to oneself");
        let depth = link.recv(message)?;
        self.meter.record_recv(link.wire_length(message.len()), depth);
        Ok(())
    }

    /// Receives one message of `length` bytes.
    pub fn recv(&mut self, from: usize, length: usize) -> Result<Vec<u8>> {
        let mut message = vec![0; length];
        self.recv_into(from, &mut message)?;
        Ok(message)
    }

    /// Sends `message` to everyone and returns every party's message, this party's included.
    /// This is not a broadcast: a corrupt party can tell different peers different things.
    pub fn exchange(&mut self, message: &[u8]) -> Result<Vec<Vec<u8>>> {
        for peer in self.peers() {
            self.send(peer, message)?;
        }
        (0..self.parties())
            .map(
                |party| if party == self.me { Ok(message.to_vec()) } else { self.recv(party, message.len()) },
            )
            .collect()
    }
}

impl Drop for Net {
    /// A link may linger until its peer has read everything. Closing them all at once keeps that from
    /// hiding this party's departure from another peer, for whom the first one may be waiting.
    fn drop(&mut self) {
        std::thread::scope(|scope| {
            let threads: Vec<_> =
                self.links.drain(..).flatten().map(|link| scope.spawn(|| drop(link))).collect();
            // Dropping a handle would detach its thread, which in glibc races with the thread's exit.
            threads.into_iter().for_each(|thread| thread.join().expect("closing a link does not panic"));
        });
    }
}
