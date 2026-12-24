//! Nodes of chain-epochs, unchanged, on a network that the adversary runs.
//!
//! The adversary reads each message, and a rule of the play says which peers it reaches. It gets vote keys of members
//! only by reading a key store. A corrupt member runs the honest code, its key store is read at will, and the
//! adversary adds messages under its name and keys. Blocks, certificates and attestations that the adversary puts
//! together come from the last peer, which has no node and no seat. What the adversary sends passes by the rule and
//! the log.

use bytes::Bytes;
use chain_core::{Digest, client::Client, committee::quorum, header::Header, vote};
use chain_epochs::{
    Block, Change, Channels, Config, Lists, Mailbox, Members, Params,
    mailbox::Status,
    max_payload_size,
    rules::{Item, State, Term, committee},
    start,
    store::install,
    wire::{Attestation, Message},
};
use chain_scheme::{
    Backend, Digest48, List, Party, Plain, Signature, VoteKey, VoteSecret, Voters, simplex::Scheme,
};
use commonware_codec::{Decode, DecodeExt, Encode};
use commonware_consensus::{
    Epochable as _,
    simplex::types::{Certificate, Finalization, Proposal, Vote},
};
use commonware_cryptography::{
    Signer as _,
    certificate::Verifier as _,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_p2p::{
    Recipients, Sender as _,
    simulated::{self, Link, Network, Oracle, Receiver, Sender, SplitForwarder, SplitSender},
    utils::mux::parse,
};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Blob as _, Clock, Handle, IoBuf, Quota, Spawner as _, Storage as _, Supervisor as _, WriteOptions,
    deterministic::Context,
};
use commonware_utils::{
    NZU32, NZUsize, Participant, channel::oneshot, ordered::Map, probability, sync::Mutex,
};
use harness::seed::fixed;
use std::{
    collections::{BTreeMap, BTreeSet},
    num::NonZeroUsize,
    sync::Arc,
    time::Duration,
};

pub type Id = PublicKey;
pub type Files = Vec<(String, Vec<u8>, Vec<u8>)>;
pub type Votes = BTreeMap<Participant, Signature>;

const VOTES: u64 = 0;
const CERTIFICATES: u64 = 1;
const BROADCAST: u64 = 4;
const GOSSIP: u64 = 5;

pub fn params(length: u64, refresh: u64) -> Params {
    Params {
        length,
        refresh,
        quiet: 1,
        extra: 0,
        distinct: false,
        labelled: false,
        addressed: false,
        form: 0,
        max_members: 16,
        max_items: 8,
        max_payload: 1024,
    }
}

pub fn key(seed: &[u8; 32]) -> VoteKey {
    VoteKey::new(Plain::generate(seed).1)
}

pub fn yes(flag: bool) -> &'static str {
    if flag { "yes" } else { "no" }
}

/// What a message holds.
#[derive(Clone)]
pub enum What {
    Notarize(Proposal<Digest48>, Participant, Signature),
    Finalize(Proposal<Digest48>, Participant, Signature),
    Nullify(u64, u64, Participant, Signature),
    Notarization(Proposal<Digest48>),
    Nullification(u64),
    Finalization(Proposal<Digest48>),
    Block(Block<Id>),
    Gossip(Message<Id>),
    /// Requests and answers for missing blocks and certificates.
    Fetch,
}

fn read(params: &Params, channel: u64, bytes: &IoBuf) -> What {
    let inner = || parse(bytes.clone()).expect("a prefix").1;
    match channel {
        VOTES => match Vote::<Scheme<Id>, Digest48>::decode(inner()).expect("a vote") {
            Vote::Notarize(v) => What::Notarize(
                v.proposal,
                v.attestation.signer,
                v.attestation.signature.get().unwrap().clone(),
            ),
            Vote::Finalize(v) => What::Finalize(
                v.proposal,
                v.attestation.signer,
                v.attestation.signature.get().unwrap().clone(),
            ),
            Vote::Nullify(v) => {
                let signature = v.attestation.signature.get().unwrap().clone();
                What::Nullify(v.round.epoch().get(), v.round.view().get(), v.attestation.signer, signature)
            }
        },
        CERTIFICATES => {
            let bound = Scheme::<Id>::certificate_codec_config_unbounded();
            match Certificate::<Scheme<Id>, Digest48>::decode_cfg(inner(), &bound).expect("a certificate") {
                Certificate::Notarization(c) => What::Notarization(c.proposal),
                Certificate::Nullification(c) => What::Nullification(c.round.epoch().get()),
                Certificate::Finalization(c) => What::Finalization(c.proposal),
            }
        }
        BROADCAST => What::Block(Block::decode_cfg(bytes.clone(), params).expect("a block")),
        GOSSIP => What::Gossip(Message::decode_cfg(bytes.clone(), params).expect("a message")),
        _ => What::Fetch,
    }
}

/// All that nodes have sent.
#[derive(Default)]
pub struct Log {
    pub sent: Vec<(usize, What)>,
    /// The proposed blocks that have reached a peer, in their order, each with its proposer.
    pub blocks: Vec<(usize, Block<Id>)>,
}

impl Log {
    /// The proposed blocks of a height, in their order.
    pub fn at(&self, height: u64) -> impl Iterator<Item = &(usize, Block<Id>)> {
        self.blocks.iter().filter(move |(_, block)| block.header().height == height)
    }

    /// The proposer of this proposal, if it is the first block that was proposed at this height.
    pub fn first(&self, height: u64, proposal: &Proposal<Digest48>) -> Option<usize> {
        let (from, block) = self.at(height).next()?;
        (block.header().digest() == proposal.payload.0).then_some(*from)
    }

    pub fn height(&self, proposal: &Proposal<Digest48>) -> Option<u64> {
        let found = self.blocks.iter().find(|(_, block)| block.header().digest() == proposal.payload.0);
        found.map(|(_, block)| block.header().height)
    }

    /// The finalize votes on a block, one for each signer, with their proposal.
    pub fn finalizes(&self, digest: &Digest) -> Option<(Proposal<Digest48>, Votes)> {
        let mut found: Option<(Proposal<Digest48>, BTreeMap<_, _>)> = None;
        for (_, what) in &self.sent {
            if let What::Finalize(proposal, signer, signature) = what
                && proposal.payload.0 == *digest
            {
                let (first, votes) = found.get_or_insert_with(|| (proposal.clone(), BTreeMap::new()));
                if first == proposal {
                    votes.insert(*signer, signature.clone());
                }
            }
        }
        found
    }

    /// The first proposal of a block, with the notarize and the nullify votes of its view.
    pub fn view_of(&self, digest: &Digest) -> Option<(Proposal<Digest48>, Votes, Votes)> {
        let first = |(_, what): &(usize, What)| match what {
            What::Notarize(proposal, ..) if proposal.payload.0 == *digest => Some(proposal.clone()),
            _ => None,
        };
        let (proposal, mut notarize, mut nullify) =
            (self.sent.iter().find_map(first)?, Votes::new(), Votes::new());
        let round = (proposal.round.epoch().get(), proposal.round.view().get());
        for (_, what) in &self.sent {
            match what {
                What::Notarize(p, signer, signature) if *p == proposal => {
                    notarize.insert(*signer, signature.clone())
                }
                What::Nullify(e, v, signer, signature) if (*e, *v) == round => {
                    nullify.insert(*signer, signature.clone())
                }
                _ => None,
            };
        }
        Some((proposal, notarize, nullify))
    }

    /// The attestations of a header, one for each signer.
    pub fn attestations(&self, digest: &Digest) -> Votes {
        let of = |what: &What| match what {
            What::Gossip(Message::Attest(a)) if a.digest == *digest => {
                Some((Participant::new(a.index), a.signature.clone()))
            }
            _ => None,
        };
        self.sent.iter().filter_map(|(_, what)| of(what)).collect()
    }

    /// The posts that node `from` has sent, each once, with their scope.
    pub fn posts(&self, from: usize) -> Vec<(Digest, Item<Id>)> {
        let mut found: Vec<(Digest, Item<Id>)> = Vec::new();
        for (sender, what) in &self.sent {
            if let What::Gossip(Message::Item(scope, item @ Item::Post { .. })) = what
                && *sender == from
                && !found.iter().any(|(_, held)| held == item)
            {
                found.push((*scope, item.clone()));
            }
        }
        found
    }
}

/// Whether a message goes from one peer to another. The log holds what was sent before it.
pub type Rule = Box<dyn FnMut(usize, usize, &What, &Log) -> bool + Send>;

struct Wire {
    log: Log,
    rule: Rule,
}

pub fn is_post(what: &What) -> bool {
    matches!(what, What::Gossip(Message::Item(_, Item::Post { .. })))
}

/// Attestations, and turns with their attestations.
pub fn attests(what: &What) -> bool {
    matches!(what, What::Gossip(Message::Attest(_) | Message::Turn(..)))
}

/// The first block that is proposed at this height is notarized in the sight of `seers` alone. They vote to
/// finalize it, and the others time out and skip its view.
pub fn skips(height: u64, seers: &[usize], from: usize, to: usize, what: &What, log: &Log) -> bool {
    match what {
        What::Notarize(p, ..) => {
            log.first(height, p).is_none_or(|leader| leader == from || seers.contains(&to))
        }
        What::Notarization(p) | What::Finalize(p, ..) => log.first(height, p).is_none(),
        What::Fetch => !seers.contains(&from) || log.at(height).count() != 1,
        _ => true,
    }
}

/// Whether a message passes while `member` is kept from taking the last block of the first epoch as final. It votes,
/// and keeps its key.
pub fn stuck(member: usize, last: u64, to: usize, what: &What, log: &Log) -> bool {
    let below = |p: &Proposal<Digest48>| p.round.epoch().get() == 0 && log.height(p) < Some(last);
    to != member
        || match what {
            What::Finalize(p, ..) | What::Finalization(p) => below(p),
            What::Fetch => {
                log.sent.iter().all(|(_, sent)| !matches!(sent, What::Finalize(p, ..) if !below(p)))
            }
            other => !attests(other),
        }
}

/// The seeds that the adversary has read or drawn.
#[derive(Default)]
pub struct Bag(BTreeMap<Vec<u8>, [u8; 32]>);

impl Bag {
    /// Tries the bytes at each offset as a seed.
    pub fn take(&mut self, files: &Files) {
        for (_, _, bytes) in files {
            let windows: BTreeSet<[u8; 32]> = bytes.windows(32).map(|w| w.try_into().unwrap()).collect();
            self.0.extend(windows.into_iter().map(|seed| (key(&seed).bytes().to_vec(), seed)));
        }
    }

    pub fn add(&mut self, seed: [u8; 32]) -> VoteKey {
        self.0.insert(key(&seed).bytes().to_vec(), seed);
        key(&seed)
    }

    pub fn holds(&self, key: &VoteKey) -> bool {
        self.0.contains_key(&key.bytes()[..])
    }

    /// How many members of this committee list a key that the adversary holds.
    pub fn count(&self, members: &Members<Id>) -> usize {
        members.values().iter().filter(|key| self.holds(key)).count()
    }

    /// Signatures on `body` at each place whose key the adversary holds.
    pub fn sign(&self, term: &Term<Id>, body: &[u8]) -> Votes {
        let voters = Voters::<Id, Plain>::new(term.domain, &term.members).unwrap();
        let one = |(id, key): (&Id, &VoteKey)| {
            let secret = VoteSecret::from_seed(self.0.get(&key.bytes()[..])?);
            Party::signer(voters.clone(), id, secret)?.sign(body)
        };
        term.members.iter_pairs().filter_map(one).collect()
    }
}

/// The list of the lowest `count` signatures, or of all if there are fewer.
pub fn list(term: &Term<Id>, count: usize, signatures: Votes) -> Bytes {
    let voters = Voters::<Id, Plain>::new(term.domain, &term.members).unwrap();
    voters.assemble(count.min(signatures.len()), signatures.into_iter()).unwrap()
}

pub fn finalize_body(proposal: &Proposal<Digest48>) -> Vec<u8> {
    vote::body(&vote::Subject::Finalize(chain_scheme::simplex::proposal(proposal)))
}

pub struct Net {
    pub context: Context,
    oracle: Oracle<Id, Context>,
    pub params: Params,
    pub ids: Vec<Id>,
    pub genesis: Block<Id>,
    wire: Arc<Mutex<Wire>>,
    nodes: BTreeMap<usize, (Mailbox<Id>, Handle<()>)>,
    lives: BTreeMap<usize, u64>,
    stores: BTreeMap<usize, u64>,
    gossip: BTreeMap<usize, Sender<Id, Context>>,
    carrier: BTreeMap<u64, Sender<Id, Context>>,
}

impl Net {
    /// A network of `all` nodes, of which the first `first` are the committee of genesis. Links have 20 ms of
    /// delay, a leader is awaited for 400 ms, and the interval of the nodes is 500 ms.
    pub async fn new(context: Context, params: Params, all: usize, first: usize) -> Net {
        let mut ids: Vec<Id> = (0..=all as u64).map(|i| PrivateKey::from_seed(i).public_key()).collect();
        ids.sort();
        let members =
            Map::from_iter_dedup((0..first).map(|i| (ids[i].clone(), key(&fixed("first", i as u64)))));
        let genesis = Block::genesis(&params, members, &fixed("launch", 0)).unwrap();
        let config = simulated::Config {
            max_size: max_payload_size::<Id, Plain, Lists>(&params) as u32,
            max_peers_per_set: NonZeroUsize::new(all + 1).unwrap(),
            disconnect_on_block: true,
            tracked_peer_sets: NZUsize!(2),
        };
        let (network, oracle) = Network::new_with_peers(context.child("network"), config, ids.clone()).await;
        network.start();
        let link = Link {
            latency: Duration::from_millis(20),
            jitter: Duration::from_millis(2),
            success_rate: probability!(1.0),
        };
        for (a, b) in ids.iter().flat_map(|a| ids.iter().map(move |b| (a, b))).filter(|(a, b)| a != b) {
            oracle.add_link(a.clone(), b.clone(), link.clone()).await.unwrap();
        }
        let wire = Arc::new(Mutex::new(Wire { log: Log::default(), rule: Box::new(|_, _, _, _| true) }));
        let mut net = Net {
            context,
            oracle,
            params,
            ids,
            genesis,
            wire,
            nodes: BTreeMap::new(),
            lives: BTreeMap::new(),
            stores: BTreeMap::new(),
            gossip: BTreeMap::new(),
            carrier: BTreeMap::new(),
        };
        for i in 0..first {
            let (seed, service) = (fixed("first", i as u64), fixed("service", i as u64));
            install(net.context.child("install"), format!("keys-{i}"), &seed, &service).await;
        }
        for channel in [CERTIFICATES, BROADCAST, GOSSIP] {
            let sender = net.register(all, channel).await.0;
            net.carrier.insert(channel, sender);
        }
        net
    }

    async fn register(&self, i: usize, channel: u64) -> (Sender<Id, Context>, Receiver<Id>) {
        let quota = Quota::per_second(NZU32!(1024));
        self.oracle.control(self.ids[i].clone()).register(channel, quota).await.unwrap()
    }

    async fn channel(
        &mut self,
        i: usize,
        channel: u64,
    ) -> (SplitSender<Id, Context, impl SplitForwarder<Id> + use<>>, Receiver<Id>) {
        let (sender, receiver) = self.register(i, channel).await;
        if channel == GOSSIP {
            self.gossip.insert(i, sender.clone());
        }
        let (wire, ids, params) = (self.wire.clone(), self.ids.clone(), self.params);
        let forward = move |_, wanted: &Recipients<Id>, bytes: &IoBuf| {
            let what = read(&params, channel, bytes);
            let Wire { log, rule } = &mut *wire.lock();
            let asked = |id: &Id| match wanted {
                Recipients::All => true,
                Recipients::Some(some) => some.contains(id),
                Recipients::One(one) => one == id,
            };
            let to = (0..ids.len() - 1).filter(|to| *to != i && asked(&ids[*to]) && rule(i, *to, &what, log));
            let to: Vec<Id> = to.map(|to| ids[to].clone()).collect();
            if let What::Block(block) = &what
                && !to.is_empty()
                && !log.blocks.iter().any(|(_, held)| held.header().digest() == block.header().digest())
            {
                log.blocks.push((i, block.clone()));
            }
            log.sent.push((i, what));
            Some(Recipients::Some(to))
        };
        (sender.split_with(forward).0, receiver)
    }

    pub fn rule(&self, rule: impl FnMut(usize, usize, &What, &Log) -> bool + Send + 'static) {
        self.wire.lock().rule = Box::new(rule);
    }

    pub fn log<T>(&self, read: impl FnOnce(&Log) -> T) -> T {
        read(&self.wire.lock().log)
    }

    fn partition(&self, i: usize) -> String {
        format!("node-{i}-{}", self.stores.get(&i).copied().unwrap_or(0))
    }

    /// The prefix of the partitions of the chain store, to which the node adds 16 bytes of its key store.
    fn stored(&self, i: usize) -> String {
        let keys = self.context.logical_blob(&format!("keys-{i}"), b"left").unwrap();
        format!("{}-{}", self.partition(i), harness::hex(&keys[8..24]))
    }

    /// Starts node `i`, or starts it again on its stores.
    pub async fn start(&mut self, i: usize, walk: bool) {
        let life = self.lives.entry(i).or_default();
        *life += 1;
        let context = self.context.child("node").with_attribute("index", i).with_attribute("life", *life);
        let config = Config {
            me: self.ids[i].clone(),
            params: self.params,
            genesis: self.genesis.clone(),
            form: Lists,
            blocker: self.oracle.control(self.ids[i].clone()),
            peers: self.oracle.manager(),
            directory: Box::new(()),
            observer: Box::new(()),
            strategy: Sequential,
            partition: self.partition(i),
            key_partition: format!("keys-{i}"),
            bootstrap: self.nodes.keys().filter(|o| **o != i).map(|o| self.ids[*o].clone()).collect(),
            walk,
            trusted: None,
            attest_every: 0,
            payload: 64,
            timeout: Duration::from_millis(400),
            tick: Duration::from_millis(500),
        };
        let channels = Channels {
            votes: self.channel(i, VOTES).await,
            certificates: self.channel(i, CERTIFICATES).await,
            resolver: self.channel(i, 2).await,
            backfill: self.channel(i, 3).await,
            broadcast: self.channel(i, BROADCAST).await,
            gossip: self.channel(i, GOSSIP).await,
        };
        let (sender, receiver) = oneshot::channel();
        let handle = context.spawn(move |context| async move {
            let (mailbox, handle) =
                start::<_, _, Plain, _, _, _, _, _, _, _, _, _, _>(context.child("node"), config, channels);
            let _ = sender.send(mailbox);
            let _ = handle.await;
        });
        self.nodes.insert(i, (receiver.await.unwrap(), handle));
    }

    pub async fn start_all(&mut self, nodes: impl IntoIterator<Item = usize>) {
        for i in nodes {
            self.start(i, false).await;
        }
    }

    pub async fn stop(&mut self, i: usize) {
        let (_, handle) = self.nodes.remove(&i).unwrap();
        handle.abort();
        let _ = handle.await;
        self.sleep(1).await;
    }

    /// The stopped node `i` gets an empty chain store, and keeps its key store.
    pub fn empty(&mut self, i: usize) {
        *self.stores.entry(i).or_default() += 1;
    }

    async fn files(&self, partitions: &[String]) -> Files {
        let mut files = Vec::new();
        for partition in partitions {
            for name in self.context.scan(partition).await.unwrap_or_default() {
                let bytes = self.context.logical_blob(partition, &name).unwrap();
                files.push((partition.clone(), name, bytes));
            }
        }
        files
    }

    /// The key store of node `i`, and the file of old keys that the variant epochs-no-erasure keeps beside it.
    pub async fn keys(&self, i: usize) -> Files {
        self.files(&[format!("keys-{i}"), format!("{}-kept", self.stored(i))]).await
    }

    /// The partition of the votes of node `i` in an epoch.
    pub fn votes(&self, i: usize, epoch: u64) -> String {
        format!("{}-votes-{epoch}", self.stored(i))
    }

    fn chain_store(&self, i: usize) -> Vec<String> {
        let at = self.stored(i);
        let mut all: Vec<String> =
            ["counter", "state", "keeper-application-metadata", "keeper-cache-metadata"]
                .map(|part| format!("{at}-{part}"))
                .into();
        for name in ["turns", "proofs", "finals"] {
            all.extend(["checked", "index", "records"].map(|kind| format!("{at}-{name}-{kind}")));
        }
        for epoch in 0..4 {
            all.extend([self.votes(i, epoch), format!("{at}-heard-{epoch}")]);
            for name in ["verified", "notarized", "certified", "notarizations", "finalizations"] {
                let cache = |kind| format!("{at}-keeper-cache-cache-{epoch}-{name}-{kind}");
                all.extend(["metadata", "key", "value"].map(cache));
            }
        }
        all
    }

    /// A copy of the chain store of node `i`, as it stands in the first four epochs.
    pub async fn chain(&self, i: usize) -> Files {
        self.files(&self.chain_store(i)).await
    }

    /// Puts a copy in the place of the chain store of a stopped node, of its key store, or of one partition.
    pub async fn put(&self, partitions: &[String], files: &Files) {
        for partition in partitions {
            let _ = self.context.remove(partition, None).await;
        }
        for (partition, name, bytes) in files {
            let (blob, _) = self.context.open(partition, name).await.unwrap();
            blob.write_at(0, bytes.clone(), WriteOptions::SYNC).await.unwrap();
        }
    }

    pub async fn put_chain(&self, i: usize, files: &Files) {
        self.put(&self.chain_store(i), files).await;
    }

    pub async fn put_keys(&self, i: usize, files: &Files) {
        self.put(&[format!("keys-{i}")], files).await;
    }

    pub async fn copy_votes(&self, i: usize, epoch: u64) -> Files {
        self.files(&[self.votes(i, epoch)]).await
    }

    pub fn node(&self, i: usize) -> &Mailbox<Id> {
        &self.nodes[&i].0
    }

    pub async fn status(&self, i: usize) -> Option<Status<Id>> {
        self.node(i).status().await
    }

    pub async fn tip(&self, i: usize) -> u64 {
        self.status(i).await.unwrap().tip.height
    }

    pub async fn block(&self, i: usize, height: u64) -> Block<Id> {
        self.node(i).block(height).await.unwrap().inner().clone()
    }

    pub async fn sleep(&self, milliseconds: u64) {
        self.context.sleep(Duration::from_millis(milliseconds)).await;
    }

    /// Whether each of `nodes` meets `test` within `seconds`.
    pub async fn within(&self, seconds: u64, nodes: &[usize], test: impl Fn(&Status<Id>) -> bool) -> bool {
        let deadline = self.context.current() + Duration::from_secs(seconds);
        for i in nodes {
            while !self.status(*i).await.is_some_and(|status| test(&status)) {
                if self.context.current() > deadline {
                    return false;
                }
                self.sleep(5).await;
            }
        }
        true
    }

    /// Whether the log meets `test` within `seconds`.
    pub async fn sees(&self, seconds: u64, test: impl Fn(&Log) -> bool) -> bool {
        for _ in 0..seconds * 1000 {
            if self.log(&test) {
                return true;
            }
            self.sleep(1).await;
        }
        false
    }

    pub async fn reach(&self, nodes: &[usize], height: u64) {
        assert!(self.within(60, nodes, |s| s.tip.height >= height).await, "height {height} was not reached");
    }

    /// Waits until each of `nodes` runs in a term that began above `height`.
    pub async fn pass(&self, nodes: &[usize], height: u64) {
        let passed = self.within(60, nodes, |s| s.entered && s.origin.height > height).await;
        assert!(passed, "no turn above {height} was passed");
    }

    /// Whether further blocks become final at node `i` within 30 s.
    pub async fn grows(&self, i: usize) -> &'static str {
        let before = self.tip(i).await;
        if self.within(30, &[i], |s| s.tip.height > before + 2).await { "some" } else { "none" }
    }

    /// The term that genesis or a turn opens.
    pub fn term(&self, origin: &Block<Id>) -> Term<Id> {
        Term::opened(&self.params, origin.header(), origin.named().unwrap().clone()).unwrap()
    }

    /// A light client that trusts genesis or a turn.
    pub fn client(&self, origin: &Block<Id>) -> Client {
        Client::start(self.params.length, origin.header(), &self.encoded(origin)).unwrap()
    }

    pub fn encoded(&self, turn: &Block<Id>) -> Vec<u8> {
        committee(&self.params, turn.named().unwrap()).unwrap().encode()
    }

    /// The change to `names`, where each of `fresh` offers a new key.
    pub async fn change(&self, sequence: u64, names: &[usize], fresh: &[usize]) -> Change<Id> {
        let mut entries = Vec::new();
        for i in names {
            let key = if fresh.contains(i) { self.node(*i).offer().await } else { None };
            entries.push((self.ids[*i].clone(), key));
        }
        Change { sequence, names: Map::from_iter_dedup(entries) }
    }

    /// Hands in `change` with the approvals that `approvers` give.
    pub async fn submit(&self, change: &Change<Id>, approvers: &[usize]) -> bool {
        let mut approvals = Vec::new();
        for i in approvers {
            approvals.extend(self.node(*i).approve(change.clone()).await);
        }
        self.node(approvers[0]).submit(change.clone(), approvals).await
    }

    fn some(&self, to: &[usize]) -> Recipients<Id> {
        Recipients::Some(to.iter().map(|i| self.ids[*i].clone()).collect())
    }

    /// Sends a message of the adversary under the name of node `i`, which is corrupt in all calls but that of `pool`.
    pub fn say(&mut self, i: usize, to: &[usize], message: &Message<Id>) {
        let to = self.some(to);
        self.gossip.get_mut(&i).unwrap().send(to, message.encode(), false);
    }

    /// The corrupt node `leader` is given an item for its next block. Its code pools a post only from the member at
    /// `place`, so the item comes in under that name, at this node alone. The result tells whether the test that
    /// validators run on a block admits the item on the newest final block.
    pub async fn pool(&mut self, leader: usize, place: usize, item: Item<Id>) -> bool {
        let mut state = self.state(leader).await;
        self.say(place, &[leader], &Message::Item(state.term.domain, item.clone()));
        state.apply(&self.params, &item)
    }

    /// The state after the newest final block of node `i`.
    async fn state(&self, i: usize) -> State<Id> {
        let status = self.status(i).await.unwrap();
        let mut parent = self.block(i, status.origin.height).await;
        let mut state = State::fresh(self.term(&parent));
        for height in status.origin.height + 1..=status.tip.height {
            let block = self.block(i, height).await;
            let next = state.step(&self.params, parent.header(), block.header(), block.items(), None, &[]);
            (state, parent) = (next.unwrap(), block);
        }
        state
    }

    /// Shows a block and its finalization.
    pub async fn show(&mut self, to: &[usize], block: &Block<Id>, proposal: Proposal<Digest48>, list: Bytes) {
        let Some(certificate) = List::new(list) else { return };
        self.carry(BROADCAST, to, block.encode().to_vec());
        self.sleep(100).await;
        self.certify(to, Certificate::Finalization(Finalization { proposal, certificate }));
    }

    /// Shows a certificate.
    pub fn certify(&mut self, to: &[usize], certificate: Certificate<Scheme<Id>, Digest48>) {
        self.carry(
            CERTIFICATES,
            to,
            [&[certificate.epoch().get() as u8][..], &certificate.encode()].concat(),
        );
    }

    /// Shows attestations of a header.
    pub fn attest(&mut self, to: &[usize], header: &Header, signatures: Votes) {
        for (index, signature) in signatures {
            let (height, digest) = (header.height, header.digest());
            let attestation = Attestation { height, digest, index: index.get(), signature };
            self.carry(GOSSIP, to, Message::<Id>::Attest(attestation).encode().to_vec());
        }
    }

    fn carry(&mut self, channel: u64, to: &[usize], bytes: Vec<u8>) {
        let to = self.some(to);
        self.carrier.get_mut(&channel).unwrap().send(to, bytes, false);
    }

    /// The finalization of a block from the votes that were sent and the keys in the bag.
    pub fn complete(
        &self,
        bag: &Bag,
        term: &Term<Id>,
        block: &Block<Id>,
    ) -> Option<(Proposal<Digest48>, Bytes)> {
        let (proposal, mut votes) = self.log(|log| log.finalizes(&block.header().digest()))?;
        votes.extend(bag.sign(term, &finalize_body(&proposal)));
        Some((proposal, list(term, quorum(term.members.len()), votes)))
    }

    /// Whether a client in this term takes the block on that finalization.
    pub fn client_steps(&self, bag: &Bag, origin: &Block<Id>, block: &Block<Id>) -> bool {
        let Some((proposal, list)) = self.complete(bag, &self.term(origin), block) else { return false };
        self.client(origin).step(block.header(), proposal.round.view().get(), proposal.parent.get(), &list)
    }

    /// Whether a client in the term of `origin` enters `turn` on the attestations that were sent and on those that the
    /// keys in the bag give. The adversary tries each length of list.
    pub fn client_turns(&self, bag: &Bag, origin: &Block<Id>, turn: &Block<Id>) -> bool {
        let (term, header) = (self.term(origin), turn.header());
        let mut signatures = self.log(|log| log.attestations(&header.digest()));
        signatures.extend(bag.sign(&term, &vote::attestation(header.height, &header.digest())));
        (1..=signatures.len()).any(|count| {
            self.client(origin).turn(header, &list(&term, count, signatures.clone()), &self.encoded(turn))
        })
    }

    /// One block of the running term is skipped in the sight of `seers`, above the tip of node `i`. It tells how many
    /// finalize votes on it were cast or can be signed with the bag, and whether clients take two blocks at that height.
    pub async fn forks(
        &self,
        bag: &Bag,
        i: usize,
        seers: Vec<usize>,
        also: impl Fn(usize, &What) -> bool + Send + 'static,
    ) -> String {
        let (status, cast) = (self.status(i).await.unwrap(), seers.len());
        let (origin, mut height) = (self.block(i, status.origin.height).await, status.tip.height + 3);
        height += u64::from(height % self.params.length == self.params.length - 1);
        self.rule(move |from, to, what, log| skips(height, &seers, from, to, what, log) && also(from, what));
        self.reach(&[i], height + 1).await;
        let skipped = self.log(|log| log.at(height).next().unwrap().1.clone());
        let kept = self.block(i, height).await;
        assert_ne!(kept.header().digest(), skipped.header().digest());
        assert!(self.client_steps(bag, &origin, &kept));
        let (proposal, mut votes) = self.log(|log| log.finalizes(&skipped.header().digest())).unwrap();
        assert_eq!(votes.len(), cast);
        votes.extend(bag.sign(&self.term(&origin), &finalize_body(&proposal)));
        let (needed, passes) = (quorum(status.members.len()), self.client_steps(bag, &origin, &skipped));
        format!(
            "votes on a skipped block {} of {needed}, two blocks pass at one height {}",
            votes.len(),
            yes(passes)
        )
    }

    /// A turn at the end of an epoch of the term of `origin` that seats keys of the adversary under the same names.
    pub fn own_turn(&self, origin: &Block<Id>, height: u64) -> Block<Id> {
        let term = self.term(origin);
        let own = term.members.map_values(|id, _| key(&id.as_ref().try_into().unwrap()));
        Block::new(&self.params, height, [7; 48], term.domain, vec![], Some(own), Bytes::new()).unwrap()
    }
}
