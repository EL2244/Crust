//! Settings, what a node knows of the chain, and what it puts out.

use crate::alt::card::{Terms, coordinator, generation};
use crate::alt::signer::Seed;
use crate::alt::wire::{Form, Message};
use chain_core::{
    Digest,
    committee::{faults, quorum},
};
use rand_core::CryptoRng;
use std::collections::VecDeque;
use zeroize::Zeroizing;

/// What the root key signs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rooting {
    /// Batches of cards.
    Cards,
    /// The turn that opened the running term.
    Turns,
}

/// Settings. All members share `signers`, `slots`, `window` and `rooting`. Times are in milliseconds.
#[derive(Clone, Debug)]
pub struct Config {
    /// The number of signers of a key in a committee of N, above f and at most N - f.
    pub signers: fn(usize) -> usize,
    /// Slots of each coordinator in a generation.
    pub slots: u64,
    /// How many slots before the end of a generation the next key is made.
    pub ahead: u64,
    /// Offers that a member makes to a coordinator in one of its slots.
    pub offers: u32,
    /// Attempts that a member approves on one header.
    pub attempts: u32,
    /// Runs that a member keeps for a coordinator.
    pub runs: usize,
    /// The wait after which a round is late.
    pub wait: u64,
    /// The longest life of a run.
    pub life: u64,
    /// Whether members send their openings to each other, which saves one delay.
    pub direct: bool,
    /// Whether the endorsements of batches are kept as certificates for clients.
    pub endorse: bool,
    /// Whether a coordinator sends each signature to all members.
    pub spread: bool,
    /// What the root signs, where there is one.
    pub rooting: Rooting,
    /// Heights in a window of the root.
    pub window: u64,
    /// How long a card waits for others to join its batch.
    pub gather: u64,
    /// The wait after which a round of the root is late.
    pub root_wait: u64,
    /// Settings of range keys.
    pub ranges: Ranges,
}

/// Settings of range keys. All members share `shift` and `spares`.
#[derive(Clone, Debug)]
pub struct Ranges {
    /// Heights in the shift in which a member may start to make a key.
    pub shift: u64,
    /// Keys that a member helps a coordinator to make for one generation.
    pub keys: u32,
    /// Spare lots of a dealer, for nonces and for the key.
    pub spares: (usize, usize),
    /// Bytes of dealings that a member sends in a millisecond.
    pub pace: u64,
}

/// The least set with an honest member: f + 1, and two at least.
pub fn least_signers(n: usize) -> usize {
    (faults(n) + 1).max(2)
}

impl Config {
    /// Whether the settings fit a committee of `n`.
    pub fn fits(&self, n: usize) -> bool {
        let signers = (self.signers)(n);
        let positive = self.slots > 1 && self.window > 0 && self.ranges.shift > 0;
        faults(n) < signers && signers <= quorum(n) && positive && self.runs > 4 && self.ahead < self.slots
    }
}

impl Default for Config {
    fn default() -> Self {
        Self {
            signers: least_signers,
            slots: 448,
            ahead: 2,
            offers: 2,
            attempts: 4,
            runs: 6,
            wait: 500,
            life: 3_600_000,
            direct: true,
            endorse: false,
            spread: true,
            rooting: Rooting::Cards,
            window: 300,
            gather: 1_000,
            root_wait: 2_000,
            ranges: Ranges { shift: 64, keys: 3, spares: (48, 15), pace: 25_000 },
        }
    }
}

/// What the node hands to the network and to the application.
#[derive(Clone, Debug)]
pub enum Out {
    /// A message for the peers with these digests of their identities.
    Send(Vec<Digest>, Message),
    /// A card whose certificate has passed.
    Card { form: Form, digest: Digest, card: Vec<u8>, certificate: Vec<u8> },
    /// A signature on a final header that has passed.
    Signed { height: u64, header: Digest, card: Digest, signature: Vec<u8> },
    /// The root's signature on the turn with this digest.
    Turn { header: Digest, signature: Vec<u8> },
    /// The node is no member and holds no share of the root key, so it may stop. A node that has not
    /// joined yet gets this too.
    Released,
}

/// The chain as one node sees it in one term.
pub struct View {
    pub config: Config,
    pub domain: Digest,
    pub n: usize,
    pub signers: usize,
    /// The height of the turn that opened the term.
    pub opened: u64,
    /// The newest final height. After a restart or a late entry it can start above the height of the turn.
    pub top: u64,
    /// The final headers of the newest two slots of each member.
    finals: VecDeque<(u64, Digest)>,
}

impl View {
    pub fn new(config: Config, domain: Digest, n: usize, opened: u64, top: u64) -> Self {
        let signers = (config.signers)(n);
        Self { config, domain, n, signers, opened, top, finals: VecDeque::new() }
    }

    /// Takes a final header above all before.
    pub fn push(&mut self, height: u64, header: Digest) {
        self.top = height;
        self.finals.push_back((height, header));
        while self.finals.front().is_some_and(|(h, _)| h + 2 * (self.n as u64) <= height) {
            self.finals.pop_front();
        }
    }

    /// Whether this header is final, and recent enough to be signed.
    pub fn holds(&self, height: u64, header: &Digest) -> bool {
        self.header(height).as_ref() == Some(header)
    }

    /// The final header of this height, if it is recent enough to be signed.
    pub fn header(&self, height: u64) -> Option<Digest> {
        Some(self.finals[self.finals.binary_search_by_key(&height, |(h, _)| *h).ok()?].1)
    }

    /// A number that grows by one at each slot of `member`.
    pub fn slot(&self, member: usize) -> u64 {
        (self.top + (self.n - member) as u64) / self.n as u64
    }

    /// The next height that `member` coordinates.
    pub fn next_slot(&self, member: usize) -> u64 {
        self.slot(member) * self.n as u64 + member as u64
    }

    pub fn generation(&self, height: u64) -> u64 {
        generation(self.n, self.config.slots, height)
    }

    /// The lowest generation that still has a header to sign.
    pub fn oldest(&self) -> u64 {
        self.generation((self.top + 1).saturating_sub(2 * self.n as u64))
    }

    /// Whether a key of `from` with these terms may be made now.
    pub fn admits(&self, from: usize, terms: &Terms) -> bool {
        terms.domain == self.domain
            && terms.coordinator == from
            && terms.generation >= self.oldest()
            && terms.generation <= self.generation(self.top + 1) + 1
    }

    /// The root's window, and the member who coordinates it.
    pub fn window(&self) -> (u64, usize) {
        let window = self.top / self.config.window;
        (window, coordinator(self.n, window))
    }
}

/// The effects of one event. Messages to the node itself stay inside.
pub struct Io<'a> {
    pub me: Option<usize>,
    peers: Vec<Digest>,
    pub now: u64,
    pub out: Vec<Out>,
    pub own: VecDeque<Message>,
    rng: &'a mut dyn CryptoRng,
}

impl<'a> Io<'a> {
    pub fn new(me: &Digest, peers: Vec<Digest>, now: u64, rng: &'a mut dyn CryptoRng) -> Self {
        Self {
            me: peers.iter().position(|peer| peer == me),
            peers,
            now,
            out: Vec::new(),
            own: VecDeque::new(),
            rng,
        }
    }

    pub fn send(&mut self, to: impl IntoIterator<Item = usize>, message: Message) {
        let (own, others): (Vec<usize>, Vec<usize>) = to.into_iter().partition(|i| Some(*i) == self.me);
        if !own.is_empty() {
            self.own.push_back(message.clone());
        }
        if !others.is_empty() {
            self.out.push(Out::Send(
                others.iter().filter_map(|i| self.peers.get(*i).copied()).collect(),
                message,
            ));
        }
    }

    /// Sends to all members and all other holders of the root key.
    pub fn send_all(&mut self, message: Message) {
        self.send(0..self.peers.len(), message);
    }

    /// The numbers of the peers have changed.
    pub fn renumber(&mut self, me: &Digest, peers: Vec<Digest>) {
        (self.me, self.peers) = (peers.iter().position(|peer| peer == me), peers);
        self.own.retain(|_| self.me.is_some());
    }

    pub fn seed(&mut self) -> Zeroizing<Seed> {
        let mut seed = Zeroizing::new([0; 64]);
        self.rng.fill_bytes(&mut *seed);
        seed
    }

    pub fn serial(&mut self) -> u64 {
        self.rng.next_u64()
    }
}

/// A budget that is filled again when a counter of the chain grows.
#[derive(Clone, Default)]
pub struct Budget {
    at: Option<u64>,
    left: u32,
}

impl Budget {
    /// Whether a unit is left at `counter`, of `full`.
    pub fn has(&mut self, counter: u64, full: u32) -> bool {
        if self.at.is_none_or(|at| at < counter) {
            *self = Self { at: Some(counter), left: full };
        }
        self.left > 0
    }

    /// The units that are left.
    pub fn left(&self) -> u32 {
        self.left
    }

    /// Takes a unit, if one is left.
    pub fn take(&mut self, counter: u64, full: u32) -> bool {
        let has = self.has(counter, full);
        self.left -= u32::from(has);
        has
    }
}
