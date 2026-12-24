//! Nodes on a scripted chain and a network of fixed delays, with no runtime.
#![allow(dead_code, clippy::type_complexity)]

use chain_core::header::Header;
use chain_core::{Digest, NONE};
use chain_scheme::{Party, Plain, Shake48, VoteKey, VoteSecret, Voters};
use chain_side::mocks::IdealRoot;
use chain_side::nilas::{Nilas, Setup};
use chain_side::signer::{Job, Progress, Root};
use chain_side::wire::{Form, Message};
use chain_side::{Config, Done, Node, Out, Scheme, card};
use commonware_cryptography::{Hasher, Signer, ed25519};
use commonware_utils::ordered::Map;
use rand::{Rng, SeedableRng, rngs::StdRng};
use std::collections::BTreeMap;
use std::time::{Duration, Instant};
use zeroize::Zeroizing;

pub type Member = Party<ed25519::PublicKey, Plain>;
/// What a faulty member does to a message that it would send at a time: it changes or drops it.
pub type Fault = Box<dyn FnMut(u64, usize, Message) -> Option<Message>>;

enum Event {
    Deliver { to: usize, from: usize, bytes: Vec<u8> },
    Final { to: usize, height: u64 },
    Tick { to: usize },
    Done { to: usize, life: u64, done: Done },
    Found { to: usize, life: u64, done: Done },
}

/// A signature that a node has reported.
#[derive(Clone)]
pub struct Signed {
    pub at: u64,
    pub micros: u64,
    pub node: usize,
    pub height: u64,
    pub header: Digest,
    pub card: Digest,
    pub signature: Vec<u8>,
}

pub struct World<R: Root = IdealRoot, S: Scheme = Nilas> {
    /// The number of machines, and those that are members, in the order of the committee.
    pub n: usize,
    pub members: Vec<usize>,
    pub ids: Vec<Digest>,
    pub released: Vec<usize>,
    pub opened: u64,
    pub config: Config,
    pub now: u64,
    /// One-way delay and time between blocks, in milliseconds.
    pub delay: u64,
    pub block: u64,
    /// How much later than the first each node sees a block final.
    pub lag: Vec<u64>,
    pub parties: Vec<Member>,
    pub secrets: Vec<VoteSecret<Plain>>,
    pub nodes: Vec<Option<Node<S, Member, R>>>,
    pub faults: BTreeMap<usize, Fault>,
    pub chain: Vec<Header>,
    pub final_at: Vec<u64>,
    pub root_key: Option<Vec<u8>>,
    pub signed: Vec<Signed>,
    pub cards: BTreeMap<(Digest, Form), (u64, Vec<u8>, Vec<u8>)>,
    pub turns: Vec<(usize, Digest, Vec<u8>)>,
    /// Bytes that each machine has sent, in all and for the root, and the time that it has worked.
    pub sent: Vec<u64>,
    pub sent_root: Vec<u64>,
    pub worked: Vec<Duration>,
    /// Bytes a microsecond on each uplink. With a rate, work and sending take time.
    pub rate: Option<u64>,
    /// A machine whose messages are changed at random on the wire.
    pub garbled: Option<usize>,
    /// The time of each long computation with no rate, in ms.
    pub slow: Vec<u64>,
    pub refusals: u64,
    /// The replays that roots have run.
    pub replays: u64,
    /// Whether a session by hand goes on without the replies that are missing.
    pub patient: bool,
    /// A message that a session by hand sends before a round.
    pub between: Option<Box<dyn FnMut() -> Option<(usize, Message)>>>,
    /// The machines that a run leaves out of its counts.
    pub corrupt: Vec<usize>,
    /// A header that these machines take as final in place of the true one.
    pub fooled: Option<(Header, Vec<usize>)>,
    /// Time, sender and kind of each step of range keys in a session of member 0.
    pub seen: Vec<(u64, usize, u64)>,
    /// The newest session of each coordinator.
    pub sessions: BTreeMap<u64, u64>,
    micros: u64,
    busy: Vec<u64>,
    /// Whether a machine's second core works, and how often the machine has started.
    working: Vec<bool>,
    lives: Vec<u64>,
    uplink: Vec<u64>,
    /// Replies to a node that the test plays by hand.
    pub inbox: Vec<(usize, Message)>,
    pub rng: StdRng,
    queue: BTreeMap<(u64, u64), Event>,
    count: u64,
}

/// The identity keys of `n` machines in ascending order.
pub fn identities(n: usize) -> Vec<ed25519::PublicKey> {
    let mut ids: Vec<_> = (0..n as u64).map(|i| ed25519::PrivateKey::from_seed(i).public_key()).collect();
    ids.sort();
    ids
}

/// Fresh vote keys for `members`, the header that names them, and a party for each machine.
fn party(
    rng: &mut StdRng,
    n: usize,
    members: &[usize],
    parent: Option<&Header>,
) -> (Header, Vec<Member>, Vec<VoteSecret<Plain>>) {
    let ids = identities(n);
    let draw = |_| {
        let mut seed = [0; 32];
        rng.fill_bytes(&mut seed);
        VoteSecret::from_seed(&seed)
    };
    let secrets: Vec<VoteSecret<Plain>> = (0..n).map(draw).collect();
    let listed = members.iter().map(|i| (ids[*i].clone(), secrets[*i].public().clone()));
    let listed: Map<_, VoteKey> = Map::from_iter_dedup(listed);
    let next = Voters::<_, Plain>::new(NONE, &listed).unwrap().committee().digest();
    let header = Header { next, ..parent.map_or_else(genesis, |parent| child(parent, b"")) };
    let voters = Voters::new(header.digest(), &listed).unwrap();
    let party = |(id, secret): (_, &VoteSecret<Plain>)| {
        Party::signer(voters.clone(), id, secret.clone()).unwrap_or_else(|| Party::verifier(voters.clone()))
    };
    (header, ids.iter().zip(&secrets).map(party).collect(), secrets)
}

fn genesis() -> Header {
    Header { height: 0, parent: NONE, domain: NONE, next: NONE, body: Shake48::hash(&[b"launch"]).0 }
}

/// The header above `parent` with this body.
pub fn child(parent: &Header, body: &[u8]) -> Header {
    Header {
        height: parent.height + 1,
        parent: parent.digest(),
        domain: chain_core::header::domain_after(parent),
        next: NONE,
        body: Shake48::hash(&[body]).0,
    }
}

impl<S: Scheme<Setup = Setup>> World<IdealRoot, S> {
    /// A world with no root.
    pub fn plain(n: usize, config: Config, seed: u64) -> Self {
        Self::new(n, config, seed, (0..n).map(|_| None).collect())
    }

    /// A world with the stand-in root, which needs a quorum through five rounds.
    pub fn rooted(n: usize, config: Config, seed: u64) -> Self {
        let parts = IdealRoot::deal(&[7; 32], n, chain_core::committee::quorum(n), 5, 1000);
        Self::new(n, config, seed, parts.into_iter().map(Some).collect())
    }
}

impl<R: Root, S: Scheme<Setup = Setup>> World<R, S> {
    /// One machine for each part. The first `first` machines are the members at launch.
    pub fn new(first: usize, config: Config, seed: u64, parts: Vec<Option<R>>) -> Self {
        let (mut rng, n) = (StdRng::seed_from_u64(seed), parts.len());
        let members: Vec<usize> = (0..first).collect();
        let (header, parties, secrets) = party(&mut rng, n, &members, None);
        let mut world = Self {
            n,
            members,
            ids: identities(n).iter().map(|id| chain_core::hash::identity(id.as_ref())).collect(),
            released: Vec::new(),
            opened: 0,
            config,
            now: 0,
            delay: 50,
            block: 130,
            lag: vec![0; n],
            parties,
            secrets,
            nodes: (0..n).map(|_| None).collect(),
            faults: BTreeMap::new(),
            chain: vec![header],
            final_at: vec![0],
            root_key: parts.iter().flatten().next().map(|part| part.public()),
            signed: Vec::new(),
            cards: BTreeMap::new(),
            turns: Vec::new(),
            sent: vec![0; n],
            sent_root: vec![0; n],
            worked: vec![Duration::ZERO; n],
            rate: None,
            garbled: None,
            slow: vec![1; n],
            refusals: 0,
            replays: 0,
            patient: false,
            between: None,
            corrupt: Vec::new(),
            fooled: None,
            seen: Vec::new(),
            sessions: BTreeMap::new(),
            micros: 0,
            busy: vec![0; n],
            working: vec![false; n],
            lives: vec![0; n],
            uplink: vec![0; n],
            inbox: Vec::new(),
            rng,
            queue: BTreeMap::new(),
            count: 0,
        };
        for (i, part) in parts.into_iter().enumerate() {
            world.boot(i, part);
            world.push(0, Event::Tick { to: i });
        }
        world
    }

    /// Node `i` starts with this part of the root.
    pub fn boot(&mut self, i: usize, part: Option<R>) {
        let mut lasting = Zeroizing::new([0; 64]);
        self.rng.fill_bytes(&mut *lasting);
        let setup = Setup::new([1; 32], &lasting);
        let height = self.chain.len() as u64 - 1;
        let (config, party, key) = (self.config.clone(), self.parties[i].clone(), self.root_key.clone());
        let node =
            Node::new(config, &setup, party, self.ids[i], self.opened, height, part, key, &mut self.rng);
        self.nodes[i] = node.ok();
        (self.working[i], self.lives[i]) = (false, self.lives[i] + 1);
    }

    /// Node `i` loses its memory.
    pub fn restart(&mut self, i: usize) {
        let part = self.nodes[i].take().and_then(Node::close);
        self.boot(i, part);
    }

    /// The next block is a turn to these members, with fresh vote keys. All nodes pass it at once.
    pub fn turn(&mut self, members: &[usize]) {
        let (header, parties, secrets) = party(&mut self.rng, self.n, members, self.chain.last());
        (self.members, self.opened) = (members.to_vec(), header.height);
        self.secrets.iter().for_each(VoteSecret::erase);
        self.chain.push(header);
        self.final_at.push(self.now);
        (self.parties, self.secrets) = (parties, secrets);
        (0..self.n).for_each(|i| self.restart(i));
    }

    pub fn domain(&self) -> Digest {
        *self.parties[0].voters().domain()
    }

    fn push(&mut self, at: u64, event: Event) {
        self.count += 1;
        self.queue.insert((at, self.count), event);
    }

    /// Sends a message in the name of `from`.
    pub fn inject(&mut self, from: usize, to: usize, message: &Message) {
        let mut bytes = message.encode(&self.domain());
        if self.garbled == Some(from) {
            let (at, byte) = (self.rng.next_u64() as usize % bytes.len(), self.rng.next_u32() as u8);
            match self.rng.next_u32() % 8 {
                0 => bytes[at] ^= byte | 1,
                1 => bytes[at.min(8 + at % 30)] = byte,
                2 => bytes.truncate(at),
                3 => bytes.extend(std::iter::repeat_n(byte, at % 100)),
                4 => bytes[8] = byte % 24,
                5 => bytes.iter_mut().skip(9 + 8 * (at % 4)).take(8).for_each(|b| *b = 255 * (byte & 1)),
                _ => {}
            }
        }
        if let Some(rate) = self.rate {
            self.uplink[from] = self.uplink[from].max(self.micros) + bytes.len() as u64 / rate;
        }
        let leaves = self.uplink[from].max(self.micros);
        self.push(leaves + 1000 * self.delay, Event::Deliver { to, from, bytes });
    }

    fn emit(&mut self, from: usize, out: Vec<Out>) {
        for item in out {
            match item {
                Out::Send(to, message) => {
                    for id in to {
                        let to = self.ids.iter().position(|known| *known == id).unwrap();
                        let message = match self.faults.get_mut(&from) {
                            Some(fault) => fault(self.now, to, message.clone()),
                            None => Some(message.clone()),
                        };
                        if let Some(message) = message {
                            let bytes = message.encode(&self.domain());
                            self.sent[from] += bytes.len() as u64;
                            self.sent_root[from] += if matches!(bytes[8], 8 | 11..=14 | 16..=20 | 22 | 23) {
                                bytes.len() as u64
                            } else {
                                0
                            };
                            self.refusals += u64::from(matches!(message, Message::Refuse { .. }));
                            if let Message::Piece { coordinator: 0, kind, .. } = message {
                                self.seen.push((self.now, from, kind));
                            }
                            if let Message::Piece { coordinator, serial, kind: 1, .. } = message {
                                self.sessions.insert(coordinator, serial);
                            }
                            self.inject(from, to, &message);
                        }
                    }
                }
                Out::Card { form, digest, card, certificate } => {
                    let (committee, domain) = (self.parties[0].voters().committee(), self.domain());
                    let signers = self.config.signers.of(committee.size());
                    assert!(match form {
                        Form::Vouched => {
                            card::vouched(committee, &domain, signers, &card, &certificate)
                                || card::shared(committee, &domain, &card, &certificate)
                        }
                        Form::Endorsed => card::endorsed(committee, &domain, &card, &certificate),
                        Form::Rooted => card::rooted(self.root_key.as_ref().unwrap(), &card, &certificate),
                    });
                    self.cards.entry((digest, form)).or_insert((self.now, card, certificate));
                }
                Out::Signed { height, header, card, signature } => {
                    self.signed.push(Signed {
                        at: self.now,
                        micros: self.micros,
                        node: from,
                        height,
                        header,
                        card,
                        signature,
                    });
                }
                Out::Turn { header, signature } => self.turns.push((from, header, signature)),
                Out::Released => self.released.push(from),
            }
        }
    }

    /// Plays the coordinator `from` of a session of the root by hand, and gives its end.
    pub fn session(&mut self, from: usize, part: &mut R, window: u64, ask: &Message, job: &Job) -> Progress {
        (0..self.n).filter(|to| *to != from).for_each(|to| self.inject(from, to, ask));
        let mut progress = part.start(job, &[], &[1; 64]);
        let others = part.others().into_iter().map(|id| self.ids.iter().position(|i| *i == id).unwrap());
        let peers: Vec<usize> = self.members.iter().copied().chain(others).collect();
        let own = peers.iter().position(|peer| *peer == from).unwrap();
        for step in 0.. {
            let Progress::Send(requests) = progress else { break };
            self.inbox.clear();
            if let Some((to, message)) = self.between.as_mut().and_then(|between| between()) {
                self.inject(from, to, &message);
            }
            for (to, body) in requests {
                if to != own {
                    self.inject(from, peers[to], &Message::RootRequest { window, body });
                } else if let Some(body) = part.serve(own, &body, job, &[step; 64]) {
                    self.inbox.push((from, Message::RootReply { window, body }));
                }
            }
            self.wait(2 * self.delay + 10);
            progress = Progress::Wait;
            for (sender, message) in std::mem::take(&mut self.inbox) {
                if let (Message::RootReply { body, .. }, Progress::Wait) = (message, &progress) {
                    let place = peers.iter().position(|peer| *peer == sender).unwrap();
                    progress = part.take(place, &body, &[step; 64]);
                }
            }
            if self.patient && matches!(progress, Progress::Wait) {
                progress = part.late(&[step; 64]);
            }
            if let Progress::Replay(work) = progress {
                progress = part.found(work.run(), &[step; 64]);
            }
        }
        progress
    }

    /// Lets `ms` pass with no new block.
    pub fn wait(&mut self, ms: u64) {
        let end = 1000 * (self.now + ms);
        while let Some(entry) = self.queue.first_entry().filter(|entry| entry.key().0 <= end) {
            let ((micros, _), event) = entry.remove_entry();
            let (Event::Deliver { to, .. }
            | Event::Final { to, .. }
            | Event::Tick { to }
            | Event::Done { to, .. }
            | Event::Found { to, .. }) = event;
            if micros < self.busy[to] {
                self.push(self.busy[to], event);
                continue;
            }
            let now = micros / 1000;
            (self.now, self.micros) = (now, micros);
            if let Event::Tick { .. } = event {
                self.push(micros + 10_000, Event::Tick { to });
            }
            let Some(node) = &mut self.nodes[to] else {
                if let Event::Deliver { from, bytes, .. } = event {
                    self.inbox.extend(Message::decode(&self.domain(), &bytes).map(|message| (from, message)));
                }
                continue;
            };
            let began = Instant::now();
            let out = match event {
                Event::Deliver { from, bytes, .. } => {
                    node.message(&self.ids[from], &bytes, now, &mut self.rng)
                }
                Event::Final { height, .. } => {
                    let fooled =
                        self.fooled.as_ref().filter(|(h, who)| h.height == height && who.contains(&to));
                    let header = fooled.map_or(&self.chain[height as usize], |(header, _)| header);
                    node.finalized(height, header.digest(), &header.domain, now, &mut self.rng)
                }
                Event::Tick { .. } => node.tick(now, &mut self.rng),
                Event::Done { life, .. } | Event::Found { life, .. } if life != self.lives[to] => continue,
                Event::Found { done, .. } => node.found(done, now, &mut self.rng),
                Event::Done { done, .. } => {
                    self.working[to] = false;
                    node.done(done, now, &mut self.rng)
                }
            };
            let worked = began.elapsed();
            self.worked[to] += worked;
            if self.rate.is_some() {
                self.micros += worked.as_micros() as u64;
                self.busy[to] = self.micros;
            }
            self.emit(to, out);
            if let Some(work) = self.nodes[to].as_mut().and_then(Node::replay) {
                let began = Instant::now();
                let (done, worked) = (work.run(), began.elapsed());
                self.worked[to] += worked;
                self.replays += 1;
                let takes =
                    if self.rate.is_some() { worked.as_micros() as u64 } else { 1000 * self.slow[to] };
                self.push(self.micros + takes, Event::Found { to, life: self.lives[to], done });
            }
            if let Some(work) = self.nodes[to].as_mut().filter(|_| !self.working[to]).and_then(Node::work) {
                let began = Instant::now();
                let (done, worked) = (work.run(), began.elapsed());
                self.worked[to] += worked;
                self.working[to] = true;
                let takes =
                    if self.rate.is_some() { worked.as_micros() as u64 } else { 1000 * self.slow[to] };
                self.push(self.micros + takes, Event::Done { to, life: self.lives[to], done });
            }
        }
        (self.now, self.micros) = (end / 1000, end);
    }

    /// Makes `count` blocks final.
    pub fn run(&mut self, count: u64) {
        for _ in 0..count {
            self.wait(self.block);
            let header = child(self.chain.last().unwrap(), b"");
            for to in 0..self.n {
                self.push(1000 * (self.now + self.lag[to]), Event::Final { to, height: header.height });
            }
            self.chain.push(header);
            self.final_at.push(self.now);
        }
    }

    /// The first report of a signature on each height.
    pub fn first(&self) -> BTreeMap<u64, &Signed> {
        let mut first = BTreeMap::new();
        for signed in &self.signed {
            first.entry(signed.height).or_insert(signed);
        }
        first
    }

    /// For each height from `from` to `to`, the time from finality to the first signature on it or on a
    /// descendant.
    pub fn covered(&self, from: u64, to: u64) -> Vec<Option<u64>> {
        let first = self.first();
        let cover = |h: u64| first.range(h..).map(|(_, signed)| signed.at).min();
        (from..=to).map(|h| Some(cover(h)? - self.final_at[h as usize])).collect()
    }

    /// The number of keys that were made.
    pub fn keys(&self) -> usize {
        self.cards.keys().filter(|(_, form)| *form == Form::Vouched).count()
    }

    /// Each reported signature passes, on the final header of its height.
    pub fn assert_true(&self) {
        for signed in &self.signed {
            let header = &self.chain[signed.height as usize];
            assert_eq!(signed.header, header.digest());
            let (_, (_, card, _)) = self.cards.iter().find(|((card, _), _)| *card == signed.card).unwrap();
            assert!(card::signed(self.config.slots, card, header, &signed.signature));
        }
    }
}
