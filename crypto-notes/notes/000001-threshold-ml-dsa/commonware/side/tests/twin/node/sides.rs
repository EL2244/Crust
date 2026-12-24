//! Signers, voters and roots for the comparison, written once for both forms of the node.

use chain_core::committee::Committee;
use chain_core::header::Header;
use chain_core::{Digest, KEY, SIGNATURE, hash};
use chain_scheme::{Backend, Plain};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64};

/// A number that depends on all parts.
pub fn mix(parts: &[&[u8]]) -> u64 {
    let mut all = Vec::new();
    for part in parts {
        all.extend_from_slice(&(part.len() as u32).to_be_bytes());
        all.extend_from_slice(part);
    }
    u64::from_be_bytes(hash::data(&all)[..8].try_into().unwrap())
}

type Pair = Rc<(<Plain as Backend>::Secret, [u8; KEY])>;

/// The stock key of a seed.
pub fn stock(seed: &[u8; 32]) -> Pair {
    thread_local!(static MADE: RefCell<BTreeMap<[u8; 32], Pair>> = const { RefCell::new(BTreeMap::new()) });
    MADE.with(|made| made.borrow_mut().entry(*seed).or_insert_with(|| Rc::new(Plain::generate(seed))).clone())
}

/// The stand-in for the signature of a member's vote key.
pub fn vote(domain: &Digest, member: usize, body: &[u8]) -> Vec<u8> {
    let digest = hash::data(&[domain, &member.to_be_bytes()[..], body].concat());
    digest.iter().copied().cycle().take(SIGNATURE).collect()
}

/// A vote key that signs by a hash.
#[derive(Clone)]
pub struct Toy {
    pub committee: Committee,
    pub domain: Digest,
    pub place: Option<usize>,
    pub erased: Arc<AtomicBool>,
    pub mark: &'static AtomicBool,
}

/// The settings, as numbers.
#[derive(Clone, Debug)]
pub struct Settings {
    /// 0 for the least number of signers, 1 for a quorum, and else this number less 2.
    pub signers: usize,
    pub numbers: [u64; 10],
    pub flags: [bool; 4],
}

/// What a node put out.
#[derive(PartialEq, Debug)]
pub enum Put {
    Send(Vec<Digest>, Vec<u8>),
    Other(&'static str, String),
}

/// The kind of root of a world.
#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    None,
    Ideal,
    Scripted,
}

thread_local! {
    /// How often a failing signer has blamed the lowest signer of a key, and how often another.
    pub static BLAMED: Cell<[u64; 2]> = const { Cell::new([0; 2]) };
}

/// What a client's checks take beside a card and a proof.
pub struct Asked {
    pub header: Header,
    pub signers: usize,
    pub slots: u64,
}

/// A digest of all calls that changed a scripted root.
pub type Mood = Arc<AtomicU64>;

macro_rules! side {
    ($name:ident, $api:path, $ask:item, $toy_ask:item, $mark:item, $signers:item, $work:item, $run:item) => {
        pub mod $name {
            use super::sides::*;
            use api::card::{self, Card};
            use api::signer::{Ask, Job, Progress, Root, Said, Seed, Short, Step, Upkeep, Voter};
            use api::wire::Message;
            use chain_core::committee::{Committee, quorum};
            use chain_core::{Digest, hash};
            use chain_scheme::{Backend, Plain};
            use rand::rngs::StdRng;
            use std::sync::atomic::Ordering::SeqCst;
            use $api as api;

            impl Voter for Toy {
                fn committee(&self) -> &Committee {
                    &self.committee
                }
                fn domain(&self) -> &Digest {
                    &self.domain
                }
                fn me(&self) -> Option<usize> {
                    self.place.filter(|_| !self.erased.load(SeqCst))
                }
                fn sign(&self, body: &[u8]) -> Option<Vec<u8>> {
                    Some(vote(&self.domain, Voter::me(self)?, body))
                }
                fn verify(&self, member: usize, body: &[u8], signature: &[u8]) -> bool {
                    member < self.committee.size() && vote(&self.domain, member, body) == signature
                }
                $mark
            }

            /// A signer whose coordinator knows the key.
            pub struct Plainly;
            pub struct Run(u8, [u8; 32], bool);
            pub struct Lead(Vec<usize>, [u8; 32], u8, Vec<u8>, u8);

            fn opening(seed: &[u8]) -> Vec<u8> {
                [&seed[..7], &[seed[..7].iter().fold(1, |a: u8, b| a ^ b)]].concat()
            }
            fn bad(signers: &[usize], replies: &[Vec<u8>], good: fn(&[u8]) -> bool) -> Vec<usize> {
                signers.iter().zip(replies).filter(|(_, r)| !good(r)).map(|(i, _)| *i).collect()
            }
            /// The signers and the place of the terms in an Open.
            fn opened(request: &[u8]) -> Option<(Vec<usize>, usize)> {
                let count = usize::from(*request.get(1)?);
                let fits = request.len() >= 2 + count + 32;
                fits.then(|| (request[2..2 + count].iter().map(|i| usize::from(*i)).collect(), 2 + count + 32))
            }

            impl Short for Plainly {
                type Setup = ();
                type Run = Run;
                type Lead = Lead;
                fn new(_: &(), _: &Committee, _: &Digest, _: usize) -> Option<Self> {
                    Some(Self)
                }
                fn vouch(&self, card: &Card) -> Vec<u8> {
                    let bytes = card.encode().unwrap_or_else(|| format!("{card:?}").into_bytes());
                    card::statement(card::VOUCH, &card::digest(&bytes))
                }
                fn offer(&self, _: usize, seed: &Seed) -> (Run, Vec<u8>) {
                    (Run(0, [0; 32], false), seed[..16].to_vec())
                }
                $toy_ask
                fn serve(&self, run: &mut Run, request: &[u8], seed: &Seed) -> Option<Vec<u8>> {
                    match (run.0, request[0], run.2) {
                        (0, 0, _) => {
                            let at = opened(request)?.1;
                            *run = Run(1, request[at - 32..at].try_into().ok()?, false);
                            Some(opening(seed))
                        }
                        (1, 1, _) => {
                            run.0 = 2;
                            Some(Vec::new())
                        }
                        (2, 2, false) => {
                            run.2 = true;
                            Some(opening(seed))
                        }
                        (2, 3, true) => {
                            run.2 = false;
                            Some(hash::data(request)[..8].to_vec())
                        }
                        _ => None,
                    }
                }
                fn key(&self, run: &Run) -> Option<Vec<u8>> {
                    (run.0 == 2).then(|| stock(&run.1).1.to_vec())
                }
                fn accepts(&self, run: &Run, place: usize, bytes: &[u8]) -> bool {
                    run.2 && place < 200 && bytes.len() == 8 && opening(bytes) == bytes
                }
                fn answer(&self, openings: &[Vec<u8>]) -> Vec<u8> {
                    [&[3][..], &openings.concat()].concat()
                }
                fn lead(
                    &self,
                    signers: &[usize],
                    terms: &[u8],
                    offers: &[Vec<u8>],
                    seed: &Seed,
                ) -> Result<(Lead, Vec<u8>), Vec<usize>> {
                    let wrong = bad(signers, offers, |offer| offer.len() == 16);
                    if !wrong.is_empty() {
                        return Err(wrong);
                    }
                    // Few keys, so that they are made once.
                    let key = [seed[0] % 8; 32];
                    let who: Vec<u8> = signers.iter().map(|i| *i as u8).collect();
                    let request = [&[0, who.len() as u8][..], &who, &key, terms].concat();
                    Ok((Lead(signers.to_vec(), key, 0, Vec::new(), 0), request))
                }
                fn step(&self, lead: &mut Lead, replies: &[Vec<u8>]) -> Step {
                    let wrong = bad(&lead.0, replies, |r| r.len() == 8 && opening(r) == r);
                    let phase = lead.2;
                    lead.2 += 1;
                    match phase {
                        0 | 3 if !wrong.is_empty() => Step::Blamed(wrong),
                        0 => Step::Send(vec![1]),
                        1 => Step::Ready,
                        3 => Step::Send(self.answer(replies)),
                        4 => Step::Signed(Plain::sign(&stock(&lead.1).0, &lead.3).to_vec()),
                        _ => Step::Blamed(Vec::new()),
                    }
                }
                fn public(&self, lead: &Lead) -> Option<Vec<u8>> {
                    Some(stock(&lead.1).1.to_vec())
                }
                fn sign(&self, lead: &mut Lead, message: &[u8], _: &Seed) -> Option<Vec<u8>> {
                    (lead.2, lead.3, lead.4) = (3, message.to_vec(), lead.4 + 1);
                    (lead.4 < 7).then(|| [&[2], message].concat())
                }
            }

            /// A signer that fails as its inputs and `rate` decide. With a rate it misses 2 signatures in 3.
            pub struct Flaky<S>(S, u64);

            impl<S: Short> Flaky<S> {
                fn fails(&self, parts: &[&[u8]]) -> bool {
                    self.1 > 0 && mix(parts) % self.1 == 0
                }
            }

            impl<S: Short> Short for Flaky<S> {
                type Setup = (S::Setup, u64);
                type Run = S::Run;
                type Lead = (S::Lead, Vec<usize>);
                fn new(setup: &Self::Setup, k: &Committee, domain: &Digest, signers: usize) -> Option<Self> {
                    Some(Self(S::new(&setup.0, k, domain, signers)?, setup.1))
                }
                fn vouch(&self, card: &Card) -> Vec<u8> {
                    self.0.vouch(card)
                }
                fn offer(&self, me: usize, seed: &Seed) -> (S::Run, Vec<u8>) {
                    self.0.offer(me, seed)
                }
                $ask
                fn serve(&self, run: &mut S::Run, request: &[u8], seed: &Seed) -> Option<Vec<u8>> {
                    self.0.serve(run, request, seed).filter(|_| !self.fails(&[b"serve", seed]))
                }
                fn key(&self, run: &S::Run) -> Option<Vec<u8>> {
                    self.0.key(run)
                }
                fn accepts(&self, run: &S::Run, place: usize, opening: &[u8]) -> bool {
                    self.0.accepts(run, place, opening) && !self.fails(&[b"accepts", opening])
                }
                fn answer(&self, openings: &[Vec<u8>]) -> Vec<u8> {
                    self.0.answer(openings)
                }
                fn lead(
                    &self,
                    signers: &[usize],
                    terms: &[u8],
                    offers: &[Vec<u8>],
                    seed: &Seed,
                ) -> Result<(Self::Lead, Vec<u8>), Vec<usize>> {
                    if self.fails(&[b"lead", seed]) && self.fails(&[b"lead twice", seed]) {
                        return Err(vec![signers[usize::from(seed[0]) % signers.len()]]);
                    }
                    let (lead, request) = self.0.lead(signers, terms, offers, seed)?;
                    Ok(((lead, signers.to_vec()), request))
                }
                fn step(&self, lead: &mut Self::Lead, replies: &[Vec<u8>]) -> Step {
                    let all = replies.concat();
                    match self.0.step(&mut lead.0, replies) {
                        Step::Signed(_) if self.1 > 0 && mix(&[&all]) % 3 > 0 => Step::Missed,
                        Step::Send(_) if self.fails(&[b"blame", &all]) && mix(&[b"twice", &all]) % 4 == 0 => {
                            let place = mix(&[b"whom", &all]) as usize % lead.1.len();
                            let [lowest, other] = BLAMED.get();
                            BLAMED.set([lowest + u64::from(place == 0), other + u64::from(place > 0)]);
                            Step::Blamed(vec![lead.1[place]])
                        }
                        Step::Send(_) if self.fails(&[b"ready", &all]) => Step::Ready,
                        Step::Send(_) if self.fails(&[b"signed", &all]) => Step::Signed(all),
                        step => step,
                    }
                }
                fn public(&self, lead: &Self::Lead) -> Option<Vec<u8>> {
                    self.0.public(&lead.0)
                }
                fn sign(&self, lead: &mut Self::Lead, message: &[u8], seed: &Seed) -> Option<Vec<u8>> {
                    self.0.sign(&mut lead.0, message, seed).filter(|_| !self.fails(&[b"sign", seed]))
                }
            }

            /// A root whose answers follow from all that it was given.
            pub struct Scripted {
                mood: Mood,
                lists: bool,
                /// Machines that may hold the key, and the number of all machines.
                extra: Vec<Digest>,
                count: usize,
                message: Vec<u8>,
                others: u64,
            }

            fn bytes_of(job: &Job) -> Vec<u8> {
                match job {
                    Job::Sign(message) => [&[0], &message[..]].concat(),
                    Job::Move { order, keys } => format!("{order} {keys:?}").into_bytes(),
                    Job::Prove => vec![2],
                }
            }

            impl Scripted {
                fn now(&self, tag: u8) -> u64 {
                    mix(&[&[tag], &self.mood.load(SeqCst).to_be_bytes()])
                }
                fn note(&mut self, parts: &[&[u8]]) -> u64 {
                    let mood = mix(&[&self.mood.load(SeqCst).to_be_bytes(), &mix(parts).to_be_bytes()]);
                    self.mood.store(mood, SeqCst);
                    mood
                }
                fn progress(&mut self, mood: u64, sends: u64) -> Progress {
                    let body = |i: usize| vec![(mood >> 8) as u8 % 3, i as u8, mood as u8];
                    match mood % 16 {
                        k if k < sends => {
                            let to = (0..self.count + 1).filter(|i| mood >> (16 + i) & 3 != 0);
                            Progress::Send(to.map(|i| (i, body(i))).collect())
                        }
                        8 | 9 => Progress::Wait,
                        10 => Progress::Replay(work()),
                        11 => Progress::Done((mood >> 9 & 1 == 0).then(|| body(0))),
                        12 => Progress::Failed,
                        13 => Progress::Signed(vec![1; 3309]),
                        14 | 15 => Progress::Signed(Plain::sign(&stock(&[7; 32]).0, &self.message).to_vec()),
                        _ => Progress::Wait,
                    }
                }
            }

            pub enum Part {
                Ideal(api::mocks::IdealRoot),
                Scripted(Scripted),
            }

            macro_rules! both {
                ($self:expr, $ideal:pat => $a:expr, $script:pat => $b:expr) => {
                    match $self {
                        Part::Ideal($ideal) => $a,
                        Part::Scripted($script) => $b,
                    }
                };
            }

            impl Root for Part {
                fn public(&self) -> Vec<u8> {
                    stock(&[7; 32]).1.to_vec()
                }
                fn enter(&mut self, first: bool, domain: &Digest, members: &[Digest], me: &Digest) {
                    if let Part::Scripted(s) = self {
                        s.note(&[b"enter", &[u8::from(first)], domain, &members.concat(), me]);
                    }
                }
                fn listed(&mut self, domain: &Digest, opened: u64, keys: &[Vec<u8>], own: Option<&Seed>) {
                    if let Part::Scripted(s) = self {
                        s.note(&[domain, &opened.to_be_bytes(), &keys.concat(), own.map_or(&[], |o| &o[..])]);
                    }
                }
                fn lists(&self) -> bool {
                    both!(self, r => r.lists(), s => s.lists)
                }
                fn tries(&self) -> u32 {
                    both!(self, r => r.tries(), s => (s.now(1) % 4) as u32)
                }
                fn ask(&mut self, seed: &Seed) -> Vec<(Digest, Vec<u8>)> {
                    both!(self, r => r.ask(seed), s => {
                        let mood = s.note(&[b"ask", seed]);
                        let asks = s.extra.iter().filter(|_| mood % 40 == 0);
                        asks.map(|id| (*id, vec![mood as u8; 3])).collect()
                    })
                }
                fn mend(&mut self, from: &Digest, body: &[u8], window: u64, seed: &Seed) -> Option<Vec<u8>> {
                    both!(self, r => r.mend(from, body, window, seed), s => {
                        let mood = s.note(&[b"mend", from, body, &window.to_be_bytes(), seed]);
                        (mood % 3 == 0).then(|| vec![mood as u8; 2])
                    })
                }
                fn others(&self) -> Vec<Digest> {
                    both!(self, r => r.others(), s => {
                        let held = s.extra.iter().enumerate().filter(|(i, _)| s.others >> i & 1 == 1);
                        held.map(|(_, id)| *id).collect()
                    })
                }
                fn knows(&self) -> bool {
                    both!(self, r => r.knows(), s => s.now(2) % 8 > 0)
                }
                fn upkeep(&self) -> Option<Upkeep> {
                    both!(self, r => r.upkeep(), s => match s.now(3) % 5 {
                        0 | 1 => Some(Upkeep::Move),
                        2 => Some(Upkeep::Prove),
                        _ => None,
                    })
                }
                fn enrol(&mut self, order: u64, seed: &Seed) -> Option<Vec<u8>> {
                    both!(self, r => r.enrol(order, seed), s => {
                        let mood = s.note(&[b"enrol", &order.to_be_bytes(), seed]);
                        (mood % 16 > 0).then(|| vec![mood as u8; if mood % 32 == 1 { 4097 } else { 9 }])
                    })
                }
                fn greeting(&self) -> Vec<u8> {
                    both!(self, r => r.greeting(), s => s.now(4).to_be_bytes().to_vec())
                }
                fn notice(&mut self, from: &Digest, notice: &[u8]) -> Option<Said> {
                    both!(self, r => r.notice(from, notice), s => {
                        let mood = s.note(&[b"notice", from, notice]);
                        match mood % 8 {
                            0 => Some(Said::Back(vec![mood as u8])),
                            1 => {
                                s.others = mood >> 8;
                                Some(Said::All(vec![mood as u8; 2]))
                            }
                            _ => None,
                        }
                    })
                }
                fn holds(&self) -> bool {
                    both!(self, r => r.holds(), s => s.now(5) % 64 > 0)
                }
                fn start(&mut self, job: &Job, barred: &[usize], seed: &Seed) -> Progress {
                    both!(self, r => r.start(job, barred, seed), s => {
                        let mood = s.note(&[&bytes_of(job), format!("{barred:?}").as_bytes(), seed]);
                        s.message = if let Job::Sign(message) = job { message.clone() } else { Vec::new() };
                        s.progress(mood, 8)
                    })
                }
                fn take(&mut self, from: usize, reply: &[u8], seed: &Seed) -> Progress {
                    both!(self, r => r.take(from, reply, seed), s => {
                        let mood = s.note(&[b"take", &from.to_be_bytes(), reply, seed]);
                        s.progress(mood, 3)
                    })
                }
                fn late(&mut self, seed: &Seed) -> Progress {
                    both!(self, r => r.late(seed), s => {
                        let mood = s.note(&[b"late", seed]);
                        s.progress(mood, 5)
                    })
                }
                fn found(&mut self, done: api::Done, seed: &Seed) -> Progress {
                    both!(self, r => r.found(done, seed), s => {
                        let mood = s.note(&[b"found", seed]);
                        s.progress(mood, 6)
                    })
                }
                fn rest(&mut self) {
                    both!(self, r => r.rest(), s => drop(s.note(&[b"rest"])))
                }
                fn opens(&self, request: &[u8]) -> bool {
                    request.first() == Some(&0)
                }
                fn serve(&mut self, from: usize, request: &[u8], job: &Job, seed: &Seed) -> Option<Vec<u8>> {
                    both!(self, r => r.serve(from, request, job, seed), s => {
                        let mood = s.note(&[&from.to_be_bytes(), request, &bytes_of(job), seed]);
                        (mood % 8 > 0).then(|| vec![mood as u8; 4])
                    })
                }
            }

            $signers
            $work
            $run

            pub fn config(s: &Settings) -> api::Config {
                let [slots, ahead, offers, attempts, runs, wait, life, window, gather, root_wait] = s.numbers;
                let [direct, endorse, spread, turns] = s.flags;
                api::Config {
                    signers: signers(s.signers),
                    slots,
                    ahead,
                    offers: offers as u32,
                    attempts: attempts as u32,
                    runs: runs as usize,
                    wait,
                    life,
                    direct,
                    endorse,
                    spread,
                    rooting: if turns { api::Rooting::Turns } else { api::Rooting::Cards },
                    window,
                    gather,
                    root_wait,
                    ..api::Config::default()
                }
            }

            /// The parts of all machines, of which the first n are members.
            pub fn parts(kind: Kind, n: usize, ids: &[Digest], seed: u64, moods: &[Mood]) -> Vec<Option<Part>> {
                let mut ideal = api::mocks::IdealRoot::deal(&[7; 32], n, quorum(n), 2, 20).into_iter();
                let part = |(i, mood): (usize, &Mood)| match kind {
                    Kind::None => None,
                    Kind::Ideal => ideal.next().map(|mut part| {
                        part.replays = seed % 3 == 0;
                        Part::Ideal(part)
                    }),
                    Kind::Scripted => (i != 1 || seed % 4 > 0).then(|| {
                        let (extra, count, message) = (ids[n..].to_vec(), ids.len(), Vec::new());
                        let (mood, lists) = (mood.clone(), seed % 2 == 0);
                        Part::Scripted(Scripted { mood, lists, extra, count, message, others: seed >> 2 })
                    }),
                };
                moods.iter().enumerate().map(part).collect()
            }

            pub type Toys = Flaky<Plainly>;
            pub type Rosters = Flaky<api::nilas::Nilas>;

            pub fn nilas_setup(lasting: u8) -> api::nilas::Setup {
                api::nilas::Setup::new([1; 32], &[lasting; 64])
            }

            /// The setup of a signer from a machine's number and the rate of failures.
            pub trait Made: Short {
                fn setup(machine: usize, rate: u64) -> Self::Setup;
            }
            impl Made for Toys {
                fn setup(_: usize, rate: u64) -> Self::Setup {
                    ((), rate)
                }
            }
            impl Made for Rosters {
                fn setup(machine: usize, rate: u64) -> Self::Setup {
                    (nilas_setup(machine as u8), rate)
                }
            }

            /// A machine: its node if it has one, and else its part.
            pub struct Machine<S: Made> {
                node: Option<api::Node<S, Toy, Part>>,
                part: Option<Part>,
                works: Vec<api::Work>,
                pub rng: StdRng,
            }

            impl<S: Made> Machine<S> {
                pub fn new(part: Option<Part>, rng: StdRng) -> Self {
                    Self { node: None, part, works: Vec::new(), rng }
                }

                pub fn boot(&mut self, w: &super::Boot) -> bool {
                    let part = self.node.take().map_or(self.part.take(), api::Node::close);
                    let (config, setup) = (config(&w.settings), S::setup(w.machine, w.rate));
                    let (voter, key) = (w.voter.clone(), w.key.clone());
                    match api::Node::new(config, &setup, voter, w.id, w.opened, w.height, part, key, &mut self.rng) {
                        Ok(node) => self.node = Some(node),
                        Err(part) => self.part = part,
                    }
                    self.node.is_some()
                }

                pub fn apply(&mut self, event: &super::Event, now: u64) -> (Vec<Put>, String) {
                    use super::Event::*;
                    let (Some(node), rng) = (&mut self.node, &mut self.rng) else {
                        return (Vec::new(), String::new());
                    };
                    let out = match event {
                        Tick => node.tick(now, rng),
                        Final(height, header, domain) => node.finalized(*height, *header, domain, now, rng),
                        Deliver(from, bytes) => node.message(from, bytes, now, rng),
                        Found => node.found(run(self.works.pop().unwrap_or_else(work)), now, rng),
                        Done => node.done(run(work()), now, rng),
                        Listed(own) => {
                            node.listed(&[5; 48], now, &[vec![1, 2], vec![3]], own.as_ref());
                            Vec::new()
                        }
                        Restart => Vec::new(),
                    };
                    self.works.extend(node.replay());
                    let seen = (node.deadline(), node.load(), node.barred(), node.peers(), node.domain());
                    let seen = format!("{seen:?} {}", self.works.len());
                    assert!(node.work().is_none());
                    let put = |out: api::Out| match out {
                        api::Out::Send(to, message) => Put::Send(to, message.encode(node.domain())),
                        api::Out::Card { form, .. } => {
                            Put::Other(["vouched", "endorsed", "rooted"][form as usize], format!("{out:?}"))
                        }
                        api::Out::Signed { .. } => Put::Other("signed", format!("{out:?}")),
                        api::Out::Turn { .. } => Put::Other("turn", format!("{out:?}")),
                        api::Out::Released => Put::Other("released", String::new()),
                    };
                    (out.into_iter().map(put).collect(), seen)
                }

                pub fn replays(&self) -> bool {
                    !self.works.is_empty()
                }

                pub fn deadline(&self) -> Option<u64> {
                    self.node.as_ref()?.deadline()
                }
            }

            /// A message read from bytes, and written again.
            pub fn reread(domain: &Digest, bytes: &[u8]) -> Option<(String, Vec<u8>)> {
                Message::decode(domain, bytes).map(|m| (format!("{m:?}"), m.encode(domain)))
            }

            /// A piece with numbers that pass their fields.
            pub fn wide(domain: &Digest, x: [u64; 6]) -> Vec<u8> {
                let [coordinator, serial, kind, about, total, offset] = x;
                Message::Piece { coordinator, serial, kind, about, total, offset, body: vec![1] }.encode(domain)
            }

            /// All that the functions on cards say of these bytes, and the verdicts of the checks.
            pub fn judge(
                k: &Committee,
                domain: &Digest,
                bytes: &[u8],
                proof: &[u8],
                asked: &Asked,
                x: u64,
            ) -> (String, [bool; 7]) {
                use card::*;
                let parsed = Card::decode(bytes);
                let vouch = parsed.as_ref().map(|c| api::nilas::vouch_in(k, asked.signers, c));
                let leaves: Vec<Digest> = (0..x % 9).map(|i| digest(&[bytes, &[i as u8]].concat())).collect();
                let index = (x >> 8) as usize % 10;
                let root = stock(&[7; 32]).1;
                let forms = (
                    (parsed.as_ref().map(Card::encode), vouch, Terms::decode(&bytes[..bytes.len().min(58)])),
                    (header_of(bytes), batch_of(bytes, proof), depth(x as usize % 5000), enrolment(x, bytes)),
                    (climb(&leaves, index), certificate(&leaves, index, proof), endorsement(proof)),
                );
                let checks = [
                    vouched(k, domain, asked.signers, bytes, proof),
                    shared(k, domain, bytes, proof),
                    endorsed(k, domain, bytes, proof),
                    rooted(&root, bytes, proof),
                    signed(asked.slots, bytes, &asked.header, proof),
                    turned(&root, &asked.header, proof),
                    header_of(bytes).is_some(),
                ];
                (format!("{parsed:?} {forms:?}"), checks)
            }

            fn shown(step: &Step) -> String {
                match step {
                    Step::Send(request) => format!("send {request:?}"),
                    Step::Ready => "ready".into(),
                    Step::Signed(signature) => format!("signed {signature:?}"),
                    Step::Missed => "missed".into(),
                    Step::Blamed(members) => format!("blamed {members:?}"),
                }
            }

            fn asked(ask: Option<Ask>) -> String {
                match ask {
                    Some(Ask::Open { signers, terms }) => format!("open {signers:?} {terms:?}"),
                    Some(Ask::Reveal { message }) => format!("reveal {message:?}"),
                    Some(Ask::Finish) => "finish".into(),
                    Some(Ask::Answer) => "answer".into(),
                    None => "none".into(),
                }
            }

            /// A key of Nilas and three attempts to sign, where `spoil` may change each request and reply.
            pub fn session(k: &Committee, seed: u8, spoil: &mut dyn FnMut(usize, &mut Vec<u8>)) -> Vec<String> {
                let signers = [0, 2];
                let make = |i: u8| api::nilas::Nilas::new(&nilas_setup(i), k, &[0; 48], 2).unwrap();
                let (parties, mut log, mut at) = ([make(0), make(2)], Vec::new(), 0);
                let mut spoiled = |mut bytes: Vec<u8>| {
                    at += 1;
                    spoil(at, &mut bytes);
                    bytes
                };
                let offer = |p: usize| parties[p].offer(signers[p], &[seed + p as u8; 64]);
                let (mut runs, offers): (Vec<_>, Vec<_>) = (0..2).map(offer).unzip();
                let offers: Vec<_> = offers.into_iter().map(&mut spoiled).collect();
                let lead = parties[0].lead(&signers, &[9; 58], &offers, &[seed; 64]);
                let Ok((mut lead, mut request)) = lead else { return vec![format!("{:?}", lead.err())] };
                for turn in 0..8 {
                    let cuts = (0..request.len().min(200)).chain(request.len().saturating_sub(70)..request.len());
                    log.extend(cuts.map(|end| asked(parties[1].ask(&request[..end]))));
                    let mut replies = Vec::new();
                    for p in 0..2 {
                        // A changed request comes first, and the true one after it.
                        let changed = spoiled(request.clone());
                        if changed != request {
                            let reply = parties[p].serve(&mut runs[p], &changed, &[seed; 64]);
                            log.push(format!("{} {reply:?}", asked(parties[p].ask(&changed))));
                        }
                        let reply = parties[p].serve(&mut runs[p], &request, &[seed ^ turn ^ 64; 64]);
                        let key = parties[p].key(&runs[p]);
                        log.push(format!("{} {reply:?} {key:?}", asked(parties[p].ask(&request))));
                        replies.push(spoiled(reply.unwrap_or_default()));
                    }
                    let tests = (0..3).map(|place| parties[0].accepts(&runs[1], place, &replies[place % 2]));
                    log.push(format!("{:?} {:?}", tests.collect::<Vec<_>>(), parties[1].answer(&replies)));
                    let step = parties[0].step(&mut lead, &replies);
                    log.push(format!("{} {:?}", shown(&step), parties[0].public(&lead)));
                    request = match step {
                        Step::Send(request) => request,
                        _ => parties[0].sign(&mut lead, &[turn; 65], &[seed ^ turn; 64]).unwrap_or(vec![turn % 5]),
                    };
                }
                log
            }
        }
    };
}
pub(crate) use side;
