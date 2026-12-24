//! Commonware's Simplex, unchanged, on the lists of chain-scheme, in the deterministic runtime.
//!
//! Real: the engine with its journal, ML-DSA-65 votes, headers, the test Follows, the light client and the check of
//! evidence. Ideal: a block is its header, and each header that a leader has made is at hand everywhere. Links prove
//! their sender, and a block cuts a link for the rest of a play. A side is a simulated network of its own, so that one
//! name can run a process on each of two sides.
#![allow(dead_code)]

use chain_core::{
    Digest, NONE,
    client::Client,
    evidence, hash,
    header::{Header, domain_after, follows},
    list, vote,
};
use chain_scheme::{Backend, Digest48, Party, Shake48, VoteSecret, Voters, simplex};
use commonware_actor::Feedback;
use commonware_codec::DecodeExt;
use commonware_consensus::{
    Automaton, CertifiableAutomaton, Relay, Reporter,
    simplex::{
        self as engine, Config, Engine, Floor, ForwardPolicy, Plan, SkipBudget, SkipPolicy,
        elector::RoundRobin,
        max_payload_size,
        types::{Activity, Finalization, Subject, Vote},
    },
    types::{Epoch, ViewDelta},
};
use commonware_cryptography::ed25519::{PublicKey, certificate::mocks::participants};
use commonware_p2p::{
    Message, Receiver, max_message_size,
    simulated::{self, Link, Network, Oracle},
};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Blob, Clock, Handle, Quota, Runner, Spawner, Storage, Supervisor, WriteOptions,
    buffer::paged::CacheRef,
    deterministic::{self, Context},
};
use commonware_utils::{
    NZDuration, NZU16, NZU32, NZUsize,
    channel::{fallible::OneshotExt, oneshot},
    ordered::Map,
    probability, test_rng,
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    num::{NonZeroU16, NonZeroUsize},
    sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst},
    sync::{Arc, Mutex},
    time::Duration,
};

pub type Id = PublicKey;
pub type Scheme<B> = simplex::Scheme<Id, B>;
pub type Sender = simulated::Sender<Id, Context>;
pub type Report<B> = Activity<Scheme<B>, Digest48>;
type Newest<B> = Option<Finalization<Scheme<B>, Digest48>>;
type Kept = Arc<Mutex<Vec<(Id, Vec<u8>)>>>;

/// All plays stay in epoch 0, where member v mod N leads view v.
pub const LENGTH: u64 = 1 << 40;
/// The first byte of a finalize vote and of a finalization on the channels of Simplex.
const FINALIZE: u8 = 2;
const LINK: Link = Link {
    latency: Duration::from_millis(50),
    jitter: Duration::from_millis(5),
    success_rate: probability!(1.0),
};

/// Messages a second from one member to another on a channel, far above what a play sends.
const RATE: Quota = Quota::per_second(NZU32!(4000));
/// Bytes of a page of the journal, and of its buffers for reading and writing.
const PAGE: NonZeroU16 = NZU16!(2048);
const BUFFER: NonZeroUsize = NZUsize!(96 * 1024);

/// The application: a leader builds a new header on the parent that consensus names, and voters run Follows.
#[derive(Clone, Default)]
pub struct Blocks {
    headers: Arc<Mutex<HashMap<Digest, Header>>>,
    made: Arc<AtomicU64>,
}

impl Blocks {
    pub fn get(&self, digest: &Digest) -> Option<Header> {
        self.headers.lock().unwrap().get(digest).cloned()
    }

    /// A new header on this parent.
    pub fn build(&self, parent: &Header) -> Header {
        let header = Header {
            height: parent.height + 1,
            parent: parent.digest(),
            domain: domain_after(parent),
            next: NONE,
            body: hash::data(&self.made.fetch_add(1, SeqCst).to_be_bytes()),
        };
        self.headers.lock().unwrap().insert(header.digest(), header.clone());
        header
    }
}

impl Automaton for Blocks {
    type Context = engine::types::Context<Digest48, Id>;
    type Digest = Digest48;

    async fn propose(&mut self, context: Self::Context) -> oneshot::Receiver<Digest48> {
        let (sender, receiver) = oneshot::channel();
        sender.send_lossy(Digest48(self.build(&self.get(&context.parent.1.0).unwrap()).digest()));
        receiver
    }

    async fn verify(&mut self, context: Self::Context, payload: Digest48) -> oneshot::Receiver<bool> {
        let (sender, receiver) = oneshot::channel();
        let pair = self.get(&context.parent.1.0).zip(self.get(&payload.0));
        sender.send_lossy(pair.is_some_and(|(parent, child)| follows(LENGTH, &parent, &child)));
        receiver
    }
}

impl CertifiableAutomaton for Blocks {}

impl Relay for Blocks {
    type Digest = Digest48;
    type PublicKey = Id;
    type Plan = Plan<Id>;

    fn broadcast(&mut self, _: Digest48, _: Plan<Id>) -> Feedback {
        Feedback::Ok
    }
}

/// What outlasts a process: the journal of the engine, and the newest finalization, from which it starts.
#[derive(Clone)]
pub struct Disk<B: Backend> {
    journal: String,
    newest: Arc<Mutex<Newest<B>>>,
}

/// A copy of a disk.
pub struct Image<B: Backend> {
    files: Vec<(Vec<u8>, Vec<u8>)>,
    newest: Newest<B>,
}

/// All that an engine reports.
#[derive(Clone)]
struct Log<B: Backend> {
    seen: Arc<Mutex<Vec<Report<B>>>>,
    disk: Disk<B>,
}

impl<B: Backend> Reporter for Log<B> {
    type Activity = Report<B>;

    fn report(&mut self, activity: Self::Activity) -> Feedback {
        if let Activity::Finalization(new) = &activity {
            let mut newest = self.disk.newest.lock().unwrap();
            if newest.as_ref().is_none_or(|old| old.proposal.round < new.proposal.round) {
                *newest = Some(new.clone());
            }
        }
        self.seen.lock().unwrap().push(activity);
        Feedback::Ok
    }
}

/// A channel on which the messages that arrive are kept. While "held" is set, the network drops those whose first
/// byte is "kind", or all.
#[derive(Debug)]
struct Tap {
    inner: simulated::Receiver<Id>,
    kept: Kept,
    held: Arc<AtomicBool>,
    kind: Option<u8>,
}

impl Receiver for Tap {
    type Error = simulated::Error;
    type PublicKey = Id;

    async fn recv(&mut self) -> Result<Message<Id>, Self::Error> {
        loop {
            let (from, bytes) = self.inner.recv().await?;
            if self.held.load(SeqCst) && self.kind.is_none_or(|kind| bytes.as_ref()[0] == kind) {
                continue;
            }
            self.kept.lock().unwrap().push((from.clone(), bytes.as_ref().to_vec()));
            return Ok((from, bytes));
        }
    }

    fn capacity(&self) -> NonZeroUsize {
        self.inner.capacity()
    }
}

/// A vote as an outsider reads it.
#[derive(Clone)]
pub struct Cast {
    pub signer: usize,
    pub subject: vote::Subject,
    pub signature: Vec<u8>,
}

/// A header with the finalization on which a light client takes it.
#[derive(Clone)]
pub struct Final {
    pub header: Header,
    pub proposal: vote::Proposal,
    pub list: Vec<u8>,
}

pub struct Net<B: Backend> {
    pub context: Context,
    sides: Vec<Oracle<Id, Context>>,
    pub who: Vec<Id>,
    pub seeds: Vec<[u8; 32]>,
    pub voters: Voters<Id, B>,
    pub genesis: Header,
    pub blocks: Blocks,
    running: BTreeMap<(usize, usize), Handle<()>>,
    logs: BTreeMap<(usize, usize), Vec<Log<B>>>,
    votes: BTreeMap<(usize, usize), Kept>,
    held: BTreeMap<usize, Arc<AtomicBool>>,
    lives: usize,
}

impl<B: Backend> Net<B> {
    /// N members and some sides, each with all links up. No process runs yet.
    pub async fn new(context: Context, n: usize, sides: usize) -> Self {
        let names = participants(&mut test_rng(), n as u32);
        let seeds: Vec<[u8; 32]> = (0..n).map(|i| harness::seed::fixed("vote key", i as u64)).collect();
        let keys = seeds.iter().map(|seed| VoteSecret::<B>::from_seed(seed).public().clone()).collect();
        let members = Map::from_parts(names.keys().clone(), keys).unwrap();
        let next = Voters::<Id, B>::new(NONE, &members).unwrap().committee().digest();
        let genesis = Header { height: 0, parent: NONE, domain: NONE, next, body: hash::data(b"launch") };
        let blocks = Blocks::default();
        blocks.headers.lock().unwrap().insert(genesis.digest(), genesis.clone());
        let mut net = Net {
            sides: Vec::new(),
            who: names.keys().iter().cloned().collect(),
            seeds,
            voters: Voters::named_by(&genesis, &members).unwrap(),
            genesis,
            blocks,
            running: BTreeMap::new(),
            logs: BTreeMap::new(),
            votes: BTreeMap::new(),
            held: (0..n).map(|i| (i, Arc::default())).collect(),
            lives: 0,
            context,
        };
        for side in 0..sides {
            let largest = max_payload_size::<Scheme<B>, Digest48>(n as u32);
            let shape = simulated::Config {
                disconnect_on_block: true,
                tracked_peer_sets: NonZeroUsize::MIN,
                max_peers_per_set: NonZeroUsize::new(n).unwrap(),
                max_size: max_message_size(&[largest]),
            };
            let carrier = net.context.child("side").with_attribute("number", side);
            let (wires, oracle) = Network::new_with_peers(carrier, shape, net.who.clone()).await;
            wires.start();
            net.sides.push(oracle);
            net.link(side, |_, _| true, true).await;
        }
        net
    }

    /// Adds or removes the links from i to j that are chosen.
    pub async fn link(&self, side: usize, chosen: impl Fn(usize, usize) -> bool, up: bool) {
        let (oracle, places) = (&self.sides[side], 0..self.who.len());
        let pairs = places.clone().flat_map(|i| places.clone().map(move |j| (i, j)));
        for (i, j) in pairs.filter(|&(i, j)| i != j && chosen(i, j)) {
            let (from, to) = (self.who[i].clone(), self.who[j].clone());
            let done = match up {
                true => oracle.add_link(from, to, LINK).await,
                false => oracle.remove_link(from, to).await,
            };
            assert!(matches!(
                done,
                Ok(()) | Err(simulated::Error::LinkExists | simulated::Error::LinkMissing)
            ));
        }
    }

    /// While this is on, the network drops finalize votes, finalizations and messages of the resolver to member i.
    pub fn hold_finality(&self, i: usize, on: bool) {
        self.held[&i].store(on, SeqCst);
    }

    pub async fn sleep(&self, ms: u64) {
        self.context.sleep(Duration::from_millis(ms)).await;
    }

    /// An empty disk.
    pub fn disk(&mut self) -> Disk<B> {
        self.lives += 1;
        Disk { journal: format!("journal-{}", self.lives), newest: Arc::default() }
    }

    /// A copy of what is on the disk now.
    pub async fn image(&self, disk: &Disk<B>) -> Image<B> {
        let mut files = Vec::new();
        for name in self.context.scan(&disk.journal).await.unwrap() {
            files.push((name.clone(), self.context.logical_blob(&disk.journal, &name).unwrap()));
        }
        Image { files, newest: disk.newest.lock().unwrap().clone() }
    }

    /// A new disk that holds the copy.
    pub async fn restore(&mut self, image: &Image<B>) -> Disk<B> {
        let disk = self.disk();
        for (name, bytes) in &image.files {
            let (blob, _) = self.context.open(&disk.journal, name).await.unwrap();
            blob.write_at(0, bytes.clone(), WriteOptions::SYNC).await.unwrap();
        }
        *disk.newest.lock().unwrap() = image.newest.clone();
        disk
    }

    /// The same disk with its journal lost.
    pub fn lose_journal(&mut self, disk: &Disk<B>) -> Disk<B> {
        Disk { newest: disk.newest.clone(), ..self.disk() }
    }

    /// Member i in a new process, which remembers no signature.
    pub fn party(&self, i: usize) -> Party<Id, B> {
        Party::signer(self.voters.clone(), &self.who[i], VoteSecret::from_seed(&self.seeds[i])).unwrap()
    }

    async fn channel(&mut self, side: usize, i: usize, number: u64, kind: Option<u8>) -> (Sender, Tap) {
        let member = self.sides[side].control(self.who[i].clone());
        let (sender, inner) = member.register(number, RATE).await.unwrap();
        let kept =
            if number == 0 { self.votes.entry((side, i)).or_default().clone() } else { Kept::default() };
        (sender, Tap { inner, kept, held: self.held[&i].clone(), kind })
    }

    /// Starts the engine of member i.
    pub async fn start(&mut self, side: usize, i: usize, disk: &Disk<B>) {
        self.lives += 1;
        let process = self.context.child("member").with_attribute("life", self.lives);
        let votes = self.channel(side, i, 0, Some(FINALIZE)).await;
        let certificates = self.channel(side, i, 1, Some(FINALIZE)).await;
        let fetches = self.channel(side, i, 2, None).await;
        let log = Log { seen: Arc::default(), disk: disk.clone() };
        self.logs.entry((side, i)).or_default().push(log.clone());
        let floor = match disk.newest.lock().unwrap().clone() {
            Some(newest) => Floor::Finalized(newest),
            None => Floor::Genesis(Digest48(self.genesis.digest())),
        };
        let ms = Duration::from_millis;
        let config = Config {
            epoch: Epoch::new(0),
            floor,
            scheme: Scheme::new(self.party(i)),
            elector: RoundRobin::<Shake48>::default(),
            automaton: self.blocks.clone(),
            relay: self.blocks.clone(),
            forward: ForwardPolicy::Disabled,
            reporter: log,
            blocker: self.sides[side].control(self.who[i].clone()),
            strategy: Sequential,
            mailbox_size: NZUsize!(600),
            partition: disk.journal.clone(),
            page_cache: CacheRef::new(PAGE, NZUsize!(24)),
            replay_buffer: BUFFER,
            write_buffer: BUFFER,
            view_retention: ViewDelta::new(12),
            track_historical_votes: false,
            leader_timeout: ms(700),
            certification_timeout: ms(1100),
            timeout_retry: ms(600),
            skip: SkipPolicy::Enabled { timeout: ms(1800), budget: SkipBudget::Participants },
            fetch_timeout: NZDuration!(ms(450)),
            fetch_retry_delay: ms(80),
        };
        let handle = Engine::new(process, config).start(votes, certificates, fetches);
        self.running.insert((side, i), handle);
    }

    /// A process under the name of member i that keeps the votes which it is sent. It gives its senders of votes and
    /// of certificates.
    pub async fn listen(&mut self, side: usize, i: usize) -> (Sender, Sender) {
        self.lives += 1;
        let (votes, mut tap) = self.channel(side, i, 0, Some(FINALIZE)).await;
        let (certificates, _) = self.channel(side, i, 1, None).await;
        let context = self.context.child("listener").with_attribute("life", self.lives);
        let handle = context.spawn(|_| async move { while tap.recv().await.is_ok() {} });
        self.running.insert((side, i), handle);
        (votes, certificates)
    }

    /// Stops a process at once.
    pub async fn stop(&mut self, side: usize, i: usize) {
        let handle = self.running.remove(&(side, i)).unwrap();
        handle.abort();
        let _ = handle.await;
        self.sleep(1).await;
    }

    /// All that the engines of member i have reported on this side.
    pub fn reports(&self, side: usize, i: usize) -> Vec<Report<B>> {
        let lives = self.logs.get(&(side, i)).into_iter().flatten();
        lives.flat_map(|log| log.seen.lock().unwrap().clone()).collect()
    }

    /// The votes from member "from" that have reached member "at", in order.
    pub fn heard(&self, side: usize, at: usize, from: usize) -> Vec<Cast> {
        let kept = self.votes[&(side, at)].lock().unwrap();
        let read = |bytes: &[u8]| {
            let (subject, attestation) =
                match Vote::<Scheme<B>, Digest48>::decode(bytes::Bytes::copy_from_slice(bytes)).unwrap() {
                    Vote::Notarize(v) => {
                        (simplex::subject(&Subject::Notarize { proposal: &v.proposal }), v.attestation)
                    }
                    Vote::Nullify(v) => {
                        (simplex::subject(&Subject::Nullify::<Digest48> { round: v.round }), v.attestation)
                    }
                    Vote::Finalize(v) => {
                        (simplex::subject(&Subject::Finalize { proposal: &v.proposal }), v.attestation)
                    }
                };
            let signature = attestation.signature.get().unwrap().as_ref().to_vec();
            Cast { signer: attestation.signer.into(), subject, signature }
        };
        kept.iter().filter(|(sender, _)| *sender == self.who[from]).map(|(_, bytes)| read(bytes)).collect()
    }

    /// A light client at genesis.
    pub fn client(&self) -> Client {
        Client::start(LENGTH, &self.genesis, &self.voters.committee().encode()).unwrap()
    }

    /// The finalizations that member i holds and a light client accepts, by height.
    pub fn finals(&self, side: usize, i: usize) -> BTreeMap<u64, Final> {
        let (client, mut out) = (self.client(), BTreeMap::new());
        for report in self.reports(side, i) {
            if let Activity::Finalization(f) = report {
                let (header, proposal) =
                    (self.blocks.get(&f.proposal.payload.0).unwrap(), simplex::proposal(&f.proposal));
                let list = f.certificate.bytes().to_vec();
                out.entry(header.height).or_insert_with(|| {
                    assert!(client.finalized(&header, proposal.view, proposal.parent, &list));
                    Final { header, proposal, list }
                });
            }
        }
        out
    }

    /// The highest final height at member i.
    pub fn top(&self, side: usize, i: usize) -> u64 {
        let heights = self.reports(side, i).into_iter().filter_map(|report| match report {
            Activity::Finalization(f) => Some(self.blocks.get(&f.proposal.payload.0).unwrap().height),
            _ => None,
        });
        heights.max().unwrap_or(0)
    }

    /// Waits until member i holds a final block of this height.
    pub async fn reach(&self, side: usize, i: usize, height: u64) {
        while self.top(side, i) < height {
            self.sleep(10).await;
        }
    }

    /// The header at this height under "top", by parent digests.
    fn under(&self, top: &Header, height: u64) -> Header {
        let mut at = top.clone();
        while at.height > height {
            at = self.blocks.get(&at.parent).unwrap();
        }
        at
    }

    /// The lowest pair of accepted headers that lie on no common chain.
    pub fn fork(&self, a: &BTreeMap<u64, Final>, b: &BTreeMap<u64, Final>) -> Option<(Final, Final)> {
        let apart = |x: &Final, y: &Final| {
            let low = x.header.height.min(y.header.height);
            self.under(&x.header, low).digest() != self.under(&y.header, low).digest()
        };
        let pairs = a.values().flat_map(|x| b.values().map(move |y| (x, y)));
        let lowest =
            pairs.filter(|(x, y)| apart(x, y)).min_by_key(|(x, y)| x.header.height + y.header.height);
        lowest.map(|(x, y)| (x.clone(), y.clone()))
    }

    /// The votes in a list.
    pub fn casts(&self, subject: &vote::Subject, bytes: &[u8]) -> Vec<Cast> {
        let n = self.who.len();
        let signers = list::signers(n, chain_core::committee::quorum(n), bytes).unwrap();
        let cast = |(j, signer)| Cast {
            signer,
            subject: subject.clone(),
            signature: list::signature(n, bytes, j).to_vec(),
        };
        signers.into_iter().enumerate().map(cast).collect()
    }

    /// Whether two votes pass the check Evidence.
    pub fn evidence(&self, x: &Cast, y: &Cast) -> bool {
        let (committee, domain) = (self.voters.committee(), self.voters.domain());
        x.signer == y.signer
            && evidence::check(
                committee,
                domain,
                x.signer,
                &x.subject,
                &x.signature,
                &y.subject,
                &y.signature,
            )
    }

    /// The members against which some pair of these votes is evidence.
    pub fn accused(&self, a: &[Cast], b: &[Cast]) -> BTreeSet<usize> {
        let pairs = a.iter().flat_map(|x| b.iter().map(move |y| (x, y)));
        pairs.filter(|(x, y)| self.evidence(x, y)).map(|(x, _)| x.signer).collect()
    }

    /// The pairs of a member and a peer that it has blocked.
    pub async fn blocked(&self, side: usize) -> BTreeSet<(usize, usize)> {
        let index = |key: &Id| self.who.iter().position(|k| k == key).unwrap();
        self.sides[side].blocked().await.unwrap().iter().map(|(by, whom)| (index(by), index(whom))).collect()
    }
}

/// Runs a play on a fixed seed, and gives its result.
pub fn run<T, F: Future<Output = T>>(play: impl FnOnce(Context) -> F) -> T {
    let config = deterministic::Config::new().with_seed(1).with_timeout(Some(Duration::from_secs(600)));
    deterministic::Runner::new(config).start(play)
}
