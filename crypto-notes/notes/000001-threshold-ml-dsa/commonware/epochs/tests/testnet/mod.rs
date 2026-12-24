//! A chain of nodes on the deterministic runtime and the simulated network.

#![allow(dead_code)]

use chain_core::{Digest, client::Client, header::Header};
use chain_epochs::{
    Block, Change, Channels, Config, Form, Lists, Mailbox, Members, Params,
    directory::{Directory, Discovered},
    mailbox::Status,
    max_payload_size,
    observer::{Observer, Rota},
    rules::committee,
    start,
    store::install,
};
use chain_relay::{Place, Settings};
use chain_scheme::{Backend, Digest48, RustCrypto, VoteKey};
use commonware_cryptography::{
    Sha256, Signer as _,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_p2p::{
    Message,
    simulated::{self, Link, Network, Oracle, Receiver, Sender},
};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Blob as _, Clock, Handle, Quota, Spawner as _, Storage as _, Supervisor as _, WriteOptions,
    deterministic::Context,
};
use commonware_utils::{
    NZU32, NZUsize,
    channel::oneshot,
    ordered::{Map, Set},
    probability,
};
use harness::seed::fixed;
use std::{
    collections::BTreeMap,
    num::NonZeroUsize,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::Duration,
};

pub type Id = PublicKey;
pub type Pair = (Sender<Id, Context>, Receiver<Id>);

pub const VOTES: u64 = 0;
pub const CERTIFICATES: u64 = 1;
pub const BROADCAST: u64 = 4;
pub const GOSSIP: u64 = 5;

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
        max_members: 64,
        max_items: 8,
        max_payload: 1024,
    }
}

/// The seed of the key that genesis lists for node `i`.
pub fn genesis_seed(i: usize) -> [u8; 32] {
    salted_seed(0, i)
}

fn salted_seed(salt: u64, i: usize) -> [u8; 32] {
    fixed(&format!("chain-epochs/genesis-key/{salt}"), i as u64)
}

pub fn key(seed: &[u8; 32]) -> VoteKey {
    VoteKey::new(RustCrypto::generate(seed).1)
}

/// The committee in the form that a light client reads.
pub fn encoded(params: &Params, members: &Members<Id>) -> Vec<u8> {
    committee(params, members).expect("a committee").encode()
}

#[derive(Clone, Copy, Default)]
pub struct Options {
    pub walk: bool,
    pub attest_every: u64,
    /// The node tells the network whom to connect.
    pub tracks: bool,
    /// Certificates travel by the relay.
    pub relay: bool,
    /// The node neither sends nor receives posts, marks, changes, attestations and turns.
    pub mute: bool,
    /// A blocked peer is still heard.
    pub hear_blocked: bool,
    /// The only peers that the node asks on its walk.
    pub only: Option<&'static [usize]>,
    /// Bytes of filler.
    pub payload: Option<usize>,
    /// Keys and blocks lie under one name.
    pub shared: bool,
    /// Varies the keys of genesis.
    pub salt: u64,
}

pub struct Testnet<F = Lists> {
    form: Box<dyn Fn(usize) -> F + Send + Sync>,
    pub context: Context,
    pub oracle: Oracle<Id, Context>,
    pub params: Params,
    pub ids: Vec<Id>,
    pub genesis: Block<Id>,
    pub options: Options,
    /// The turn from which walks start.
    pub trusted: Option<(Digest, Header, Members<Id>)>,
    first: usize,
    nodes: BTreeMap<usize, (Mailbox<Id>, Handle<()>)>,
    lives: BTreeMap<usize, u64>,
    stores: BTreeMap<usize, u64>,
    key_stores: BTreeMap<usize, u64>,
    received: BTreeMap<(usize, u64), Arc<AtomicUsize>>,
    /// What each node has told the network: the node, the height, the members and the followers.
    pub tracked: Tracked,
}

type Tracked = Arc<Mutex<Vec<(usize, u64, Set<Id>, Set<Id>)>>>;

struct Noted(usize, Tracked, Box<dyn Directory<Id>>);

impl Directory<Id> for Noted {
    fn track(&mut self, height: u64, members: &Set<Id>, followers: Set<Id>, bootstrap: &[Id]) {
        self.1.lock().unwrap().push((self.0, height, members.clone(), followers.clone()));
        self.2.track(height, members, followers, bootstrap);
    }
}

/// A receiver that counts bytes.
#[derive(Debug)]
pub struct Counted(Receiver<Id>, Arc<AtomicUsize>);

impl commonware_p2p::Receiver for Counted {
    type Error = simulated::Error;
    type PublicKey = Id;

    async fn recv(&mut self) -> Result<Message<Id>, Self::Error> {
        let message = self.0.recv().await?;
        self.1.fetch_add(message.1.len(), Ordering::Relaxed);
        Ok(message)
    }

    fn capacity(&self) -> NonZeroUsize {
        self.0.capacity()
    }
}

impl Testnet {
    /// A network on plain lists.
    pub async fn new(
        context: Context,
        params: Params,
        all: usize,
        first: usize,
        options: Options,
    ) -> Testnet {
        Testnet::formed(context, params, all, first, options, Box::new(|_| Lists)).await
    }
}

impl<F: Form<Id, RustCrypto>> Testnet<F> {
    /// A network of `all` nodes, of which the first `first` are the committee of genesis. Links have
    /// 20 ms of delay. No node runs yet.
    pub async fn formed(
        context: Context,
        params: Params,
        all: usize,
        first: usize,
        options: Options,
        form: Box<dyn Fn(usize) -> F + Send + Sync>,
    ) -> Self {
        let params = Params { form: F::NAME, ..params };
        let mut ids: Vec<Id> = (0..all as u64).map(|i| PrivateKey::from_seed(i).public_key()).collect();
        ids.sort();
        let members =
            Map::from_iter_dedup((0..first).map(|i| (ids[i].clone(), key(&salted_seed(options.salt, i)))));
        let voters = committee(&params, &members).expect("a committee");
        let extra = |i| form(i).extra(&fixed("service", i as u64).into());
        let extras = if params.extra > 0 { (0..first).map(extra).collect() } else { Vec::new() };
        let mut genesis =
            Block::genesis_with(&params, members, extras, &fixed("chain-epochs/launch", 0)).expect("genesis");
        if params.labelled {
            genesis = genesis.labelled(form(0).label(voters).await);
        }
        let config = simulated::Config {
            max_size: max_payload_size::<Id, RustCrypto, F>(&params) as u32,
            max_peers_per_set: NonZeroUsize::new(all).expect("some nodes"),
            disconnect_on_block: !options.hear_blocked,
            tracked_peer_sets: NZUsize!(2),
        };
        let tracked = if options.tracks { &ids[..first] } else { &ids[..] };
        let (network, oracle) =
            Network::new_with_peers(context.child("network"), config, tracked.to_vec()).await;
        network.start();
        let net = Testnet {
            form,
            context,
            oracle,
            params,
            ids,
            genesis,
            options,
            trusted: None,
            first,
            nodes: BTreeMap::new(),
            lives: BTreeMap::new(),
            stores: BTreeMap::new(),
            key_stores: BTreeMap::new(),
            received: BTreeMap::new(),
            tracked: Tracked::default(),
        };
        let every: Vec<usize> = (0..all).collect();
        net.link(&every, &every).await;
        net
    }

    /// Links each node of `from` to each node of `to`, one way.
    pub async fn link(&self, from: &[usize], to: &[usize]) {
        self.link_slowly(from, to, 20).await;
    }

    /// The same, with this delay.
    pub async fn link_slowly(&self, from: &[usize], to: &[usize], milliseconds: u64) {
        let link = Link {
            latency: Duration::from_millis(milliseconds),
            jitter: Duration::from_millis(2),
            success_rate: probability!(1.0),
        };
        for (a, b) in from.iter().flat_map(|a| to.iter().map(move |b| (*a, *b))).filter(|(a, b)| a != b) {
            self.oracle
                .add_link(self.ids[a].clone(), self.ids[b].clone(), link.clone())
                .await
                .expect("linked");
        }
    }

    /// Cuts the links from each node of `from` to each node of `to`.
    pub async fn cut(&self, from: &[usize], to: &[usize]) {
        for (a, b) in from.iter().flat_map(|a| to.iter().map(move |b| (*a, *b))).filter(|(a, b)| a != b) {
            let _ = self.oracle.remove_link(self.ids[a].clone(), self.ids[b].clone()).await;
        }
    }

    /// A channel of node `i`, for a test that plays this node itself.
    pub async fn channel(&self, i: usize, channel: u64) -> Pair {
        let quota = Quota::per_second(NZU32!(1024));
        self.oracle.control(self.ids[i].clone()).register(channel, quota).await.expect("registered")
    }

    async fn counted(&mut self, i: usize, channel: u64) -> (Sender<Id, Context>, Counted) {
        let (sender, receiver) = self.channel(i, channel).await;
        (sender, Counted(receiver, self.received.entry((i, channel)).or_default().clone()))
    }

    /// The bytes that node `i` has received on one of the channels 1 to 5.
    pub fn received(&self, i: usize, channel: u64) -> usize {
        self.received[&(i, channel)].load(Ordering::Relaxed)
    }

    fn key_partition(&self, i: usize) -> String {
        format!("keys-{i}-{}", self.key_stores.get(&i).copied().unwrap_or(0))
    }

    /// Starts node `i`, or starts it again on its stores.
    pub async fn start(&mut self, i: usize) {
        self.start_with(i, self.options).await;
    }

    pub async fn start_with(&mut self, i: usize, options: Options) {
        self.start_observed(i, options, Box::new(())).await;
    }

    /// Starts node `i` with an observer. Channels from 6 on are free for its service.
    pub async fn start_observed(
        &mut self,
        i: usize,
        options: Options,
        observer: Box<dyn Observer<Id, RustCrypto>>,
    ) {
        let life = self.lives.entry(i).or_default();
        *life += 1;
        let context = self.context.child("node").with_attribute("index", i).with_attribute("life", *life);
        let directory: Box<dyn Directory<Id>> =
            if options.tracks { Box::new(Discovered(self.oracle.manager())) } else { Box::new(()) };
        if i < self.first && self.key_stores.get(&i).is_none_or(|lost| *lost == 0) {
            let seed = salted_seed(self.options.salt, i);
            install(context.child("install"), self.key_partition(i), &seed, &fixed("service", i as u64))
                .await;
        }
        let rota = Rota::default();
        let config = Config {
            me: self.ids[i].clone(),
            params: self.params,
            genesis: self.genesis.clone(),
            form: (self.form)(i),
            blocker: self.oracle.control(self.ids[i].clone()),
            peers: self.oracle.manager(),
            directory: Box::new(Noted(i, self.tracked.clone(), directory)),
            observer: Box::new([observer, Box::new(rota.clone())]),
            strategy: Sequential,
            partition: self.partition(i),
            key_partition: if options.shared { self.partition(i) } else { self.key_partition(i) },
            bootstrap: match options.only {
                Some(peers) => peers.iter().map(|peer| self.ids[*peer].clone()).collect(),
                None => self.nodes.keys().filter(|o| **o != i).map(|o| self.ids[*o].clone()).collect(),
            },
            walk: options.walk,
            trusted: self.trusted.clone(),
            attest_every: options.attest_every,
            payload: options.payload.unwrap_or(64),
            timeout: Duration::from_millis(400),
            tick: Duration::from_millis(500),
        };
        let channels = Channels {
            votes: self.channel(i, VOTES).await,
            certificates: self.counted(i, CERTIFICATES).await,
            resolver: self.counted(i, 2).await,
            backfill: self.counted(i, 3).await,
            broadcast: self.counted(i, BROADCAST).await,
            gossip: self.counted(i, if options.mute { 1000 + i as u64 } else { GOSSIP }).await,
        };
        // One task holds the node and its relay, so that both stop at once.
        let (sender, receiver) = oneshot::channel();
        let handle = context.spawn(move |context| async move {
            let (mailbox, handle) = if options.relay {
                let relay = chain_relay::Config {
                    me: config.me.clone(),
                    place: Place::Multiplexer,
                    committees: move |epoch| rota.voters(epoch),
                    layout: chain_relay::Lists::ML_DSA_65,
                    blocker: config.blocker.clone(),
                    settings: Settings::default(),
                };
                let Channels { votes, certificates, resolver, backfill, broadcast, gossip } = channels;
                let wrapped = chain_relay::start::<Digest48, Sha256, _, _, _, _, _, _, _, _>(
                    context.child("relay"),
                    relay,
                    votes,
                    certificates,
                );
                let (votes, certificates) = (wrapped.votes, wrapped.certificates);
                let channels = Channels { votes, certificates, resolver, backfill, broadcast, gossip };
                start(context.child("node"), config, channels)
            } else {
                start(context.child("node"), config, channels)
            };
            let _ = sender.send(mailbox);
            let _ = handle.await;
        });
        let started = (receiver.await.expect("the node starts"), handle);
        assert!(self.nodes.insert(i, started).is_none(), "node {i} runs already");
    }

    pub async fn start_all(&mut self, nodes: impl IntoIterator<Item = usize>) {
        for i in nodes {
            self.start(i).await;
        }
    }

    /// Stops node `i` at once.
    pub async fn stop(&mut self, i: usize) {
        let (_, handle) = self.nodes.remove(&i).expect("the node runs");
        handle.abort();
        let _ = handle.await;
        self.sleep(1).await;
    }

    /// Node `i` loses its blocks, votes and state, and its keys unless `keeps_keys` is set.
    pub fn wipe(&mut self, i: usize, keeps_keys: bool) {
        *self.stores.entry(i).or_default() += 1;
        *self.key_stores.entry(i).or_default() += u64::from(!keeps_keys);
    }

    /// Node `i` loses its keys, and all else stays on its disk.
    pub fn wipe_keys(&mut self, i: usize) {
        *self.key_stores.entry(i).or_default() += 1;
    }

    fn partition(&self, i: usize) -> String {
        format!("node-{i}-{}", self.stores.get(&i).copied().unwrap_or(0))
    }

    /// The name of a partition of node `i`'s chain store, which holds 16 bytes of its key store, or of its key store.
    pub fn named(&self, i: usize, part: &str) -> String {
        if part == "keys" {
            return self.key_partition(i);
        }
        format!("{}-{}-{part}", self.partition(i), harness::hex(&self.copy(&self.key_partition(i))[0][8..24]))
    }

    /// The two copies that a small store keeps.
    pub fn copy(&self, partition: &str) -> [Vec<u8>; 2] {
        [&b"left"[..], b"right"]
            .map(|name| self.context.logical_blob(partition, name).expect("the blob exists"))
    }

    /// Writes the two copies of a small store of a stopped node.
    pub async fn restore(&self, partition: &str, copy: [Vec<u8>; 2]) {
        let _ = self.context.remove(partition, None).await;
        for (name, bytes) in [&b"left"[..], b"right"].into_iter().zip(copy) {
            let (blob, _) = self.context.open(partition, name).await.expect("opened");
            blob.write_at(0, bytes, WriteOptions::SYNC).await.expect("written");
        }
    }

    pub fn node(&self, i: usize) -> &Mailbox<Id> {
        &self.nodes[&i].0
    }

    pub async fn status(&self, i: usize) -> Status<Id> {
        self.node(i).status().await.expect("the node runs")
    }

    pub async fn sleep(&self, milliseconds: u64) {
        self.context.sleep(Duration::from_millis(milliseconds)).await;
    }

    /// Whether each of `nodes` meets `test` within `seconds`.
    pub async fn within(&self, seconds: u64, nodes: &[usize], test: impl Fn(&Status<Id>) -> bool) -> bool {
        let deadline = self.context.current() + Duration::from_secs(seconds);
        for i in nodes {
            while !test(&self.status(*i).await) {
                if self.context.current() > deadline {
                    return false;
                }
                self.sleep(10).await;
            }
        }
        true
    }

    /// Waits until each of `nodes` has taken `height`.
    pub async fn reach(&self, nodes: &[usize], height: u64) {
        assert!(self.within(120, nodes, |s| s.tip.height >= height).await, "height {height} was not reached");
    }

    /// Waits until each of `nodes` runs in a term that began above `height`.
    pub async fn pass_turn(&self, nodes: &[usize], height: u64) {
        let passed = self.within(120, nodes, |s| s.entered && s.origin.height > height).await;
        assert!(passed, "no turn above {height} was passed");
    }

    /// The change to `names`, where each of `fresh` offers a new key.
    pub async fn change(&self, sequence: u64, names: &[usize], fresh: &[usize]) -> Change<Id> {
        let mut entries = Vec::new();
        for i in names {
            let key =
                if fresh.contains(i) { Some(self.node(*i).offer().await.expect("an offer")) } else { None };
            entries.push((self.ids[*i].clone(), key));
        }
        Change { sequence, names: Map::from_iter_dedup(entries) }
    }

    /// Hands in `change` at the first of `approvers`, with their approvals.
    pub async fn submit(&self, change: &Change<Id>, approvers: &[usize]) -> bool {
        let mut approvals = Vec::new();
        for i in approvers {
            approvals.extend(self.node(*i).approve(change.clone()).await);
        }
        self.node(approvers[0]).submit(change.clone(), approvals).await
    }

    /// Asserts that `nodes` hold one block at each height that two of them hold, and gives the
    /// number of heights compared.
    pub async fn assert_one_chain(&self, nodes: &[usize]) -> usize {
        let mut seen = BTreeMap::new();
        let mut compared = 0;
        for i in nodes {
            for height in 0..=self.status(*i).await.tip.height {
                if let Some(block) = self.node(*i).block(height).await {
                    let digest = block.inner().header().digest();
                    if let Some(other) = seen.insert(height, digest) {
                        assert_eq!(other, digest, "two blocks at height {height}");
                        compared += 1;
                    }
                }
            }
        }
        compared
    }

    /// All bytes of node `i`'s key store, as a thief reads them from the disk.
    pub fn read_disk(&self, i: usize) -> Vec<u8> {
        let partition = self.key_partition(i);
        [&b"left"[..], b"right"]
            .iter()
            .filter_map(|name| self.context.logical_blob(&partition, name))
            .flatten()
            .collect()
    }

    pub async fn blocked(&self) -> Vec<(usize, usize)> {
        let at = |id: &Id| self.ids.iter().position(|other| other == id).expect("a known node");
        self.oracle.blocked().await.expect("the network runs").iter().map(|(a, b)| (at(a), at(b))).collect()
    }

    /// A light client that trusts genesis.
    pub fn client(&self) -> Client {
        let members = self.genesis.named().expect("genesis names a committee");
        Client::start(self.params.length, self.genesis.header(), &encoded(&self.params, members))
            .expect("genesis names its committee")
    }

    /// Walks `client` over all turns that node `i` shows. It gives the headers and the bytes read.
    pub async fn walk(&self, client: &mut Client, i: usize) -> (Vec<Header>, usize) {
        let (mut headers, mut bytes) = (Vec::new(), 0);
        while let Some(turn) = self.node(i).turn_above(client.height()).await {
            let committee = encoded(&self.params, &turn.members);
            assert!(client.turn(&turn.header, &turn.attestations, &committee), "the turn passes");
            bytes += turn.header.encode().len() + turn.attestations.len() + committee.len();
            headers.push(turn.header);
        }
        (headers, bytes)
    }
}

/// The seed in `disk` that gives `wanted`, at any offset.
pub fn find_seed(disk: &[u8], wanted: &VoteKey) -> Option<[u8; 32]> {
    disk.windows(32).map(|window| window.try_into().expect("32 bytes")).find(|seed| key(seed) == *wanted)
}
