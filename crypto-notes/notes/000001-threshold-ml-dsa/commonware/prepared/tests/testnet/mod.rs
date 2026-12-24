//! A chain of nodes with prepared seeds, on the deterministic runtime and the simulated network.

#![allow(dead_code, clippy::type_complexity)]

use chain_epochs::{
    Block, Change, Channels, Mailbox, Params, directory::Directory, mailbox::Status, max_payload_size,
    observer::Rota,
};
use chain_prepared::{
    Announced, Config, LISTING, Service, max_size,
    mocks::Cheat,
    service::{identity, max_record, record},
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
use commonware_runtime::{Clock, Handle, Quota, Spawner as _, Supervisor as _, deterministic::Context};
use commonware_utils::{
    NZU32, NZUsize,
    channel::{mpsc, oneshot},
    ordered::{Map, Set},
    probability,
};
use harness::seed::fixed;
use std::{
    collections::BTreeMap,
    num::NonZeroUsize,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
    time::Duration,
};
use varve::Plan;

pub type Id = PublicKey;

/// The heights of a short epoch.
pub const L: u64 = 150;
const ROOM: usize = 64 * 1024;
/// The channel of the sessions.
pub const SESSIONS: usize = 6;

/// The channels of blocks that leaders send, and of blocks that nodes fetch.
pub const BLOCKS: [usize; 2] = [4, 3];

/// Takes a copy of each message that a node hears on the channel of the sessions.
pub type Tap = mpsc::UnboundedSender<(usize, Message<Id>)>;

/// A receiver that counts bytes, and drops what some peers send.
#[derive(Debug)]
pub struct Counted(Receiver<Id>, Arc<AtomicUsize>, Vec<Id>, Option<(usize, Tap)>);

impl commonware_p2p::Receiver for Counted {
    type Error = simulated::Error;
    type PublicKey = Id;

    async fn recv(&mut self) -> Result<Message<Id>, Self::Error> {
        let mut message = self.0.recv().await?;
        while self.2.contains(&message.0) {
            message = self.0.recv().await?;
        }
        self.1.fetch_add(message.1.len(), Ordering::Relaxed);
        if let Some((i, tap)) = &self.3 {
            let _ = tap.send((*i, message.clone()));
        }
        Ok(message)
    }

    fn capacity(&self) -> NonZeroUsize {
        self.0.capacity()
    }
}

/// The most peers that a node was told to dial.
#[derive(Clone, Default)]
pub struct Dialed(pub Arc<AtomicUsize>);

impl Directory<Id> for Dialed {
    fn track(&mut self, _: u64, members: &Set<Id>, _: Set<Id>, _: &[Id]) {
        self.0.fetch_max(members.len(), Ordering::Relaxed);
    }
}

/// The shape of a chain.
#[derive(Clone, Copy)]
pub struct Shape {
    pub length: u64,
    pub quiet: u64,
    pub window: u64,
    pub refresh: u64,
    /// Lists are announced.
    pub relay: bool,
    /// Seconds until a member erases its part in a session.
    pub lifetime: u64,
    /// A blocked peer is still heard.
    pub hears_blocked: bool,
    /// Milliseconds for which a voter holds its vote.
    pub pace: u64,
    pub plan: Plan,
}

impl Shape {
    /// Epochs of 150 heights, of which 140 are quiet, with seeds for all views.
    pub fn small() -> Shape {
        Shape {
            length: L,
            quiet: L - 10,
            window: 12,
            refresh: 0,
            relay: true,
            hears_blocked: false,
            pace: 0,
            lifetime: 600,
            plan: Plan { spare: 64, ..Plan::plain(160) },
        }
    }

    /// Epochs with room for a session in which each stage lasts until its deadline.
    pub fn long() -> Shape {
        Shape { length: 280, quiet: 270, plan: Plan { spare: 96, ..Plan::plain(160) }, ..Shape::small() }
    }

    /// Longer epochs, with keys for views 40 and 60.
    pub fn keyed() -> Shape {
        let plan = Plan { first: 40, every: 20, count: 2, timely: true, ..Shape::small().plan };
        Shape { length: 410, quiet: 400, plan, ..Shape::small() }
    }
}

/// Fields have room for H helpers, so committees for 3H members.
pub struct Testnet<const H: usize = 3> {
    pub context: Context,
    pub oracle: Oracle<Id, Context>,
    pub shape: Shape,
    pub params: Params,
    pub ids: Vec<Id>,
    pub genesis: Block<Id>,
    /// A node, a peer and a channel on which the node does not hear it.
    pub unheard: Vec<(usize, usize, usize)>,
    pub dialed: Dialed,
    pub tap: Option<Tap>,
    /// The senders of nodes that were started, on the channel of the sessions, for a test that speaks beside them.
    pub voices: BTreeMap<usize, Sender<Id, Context>>,
    first: usize,
    nodes: BTreeMap<usize, (Mailbox<Id>, Service<Id, H>, Handle<()>)>,
    lives: u64,
    received: Vec<[Arc<AtomicUsize>; 7]>,
}

pub fn genesis_seed(i: usize) -> [u8; 32] {
    fixed("chain-prepared/genesis-key", i as u64)
}

pub fn genesis_service(i: usize) -> [u8; 32] {
    fixed("chain-prepared/genesis-service", i as u64)
}

impl<const H: usize> Testnet<H> {
    /// A network of `all` nodes, of which the first `first` are the committee of genesis.
    pub async fn new(context: Context, shape: Shape, all: usize, first: usize) -> Self {
        let params = Params {
            length: shape.length,
            refresh: shape.refresh,
            quiet: shape.quiet,
            extra: LISTING,
            distinct: false,
            labelled: false,
            addressed: false,
            form: 3,
            max_members: 3 * H,
            max_items: 8,
            max_payload: max_record(3 * H, ROOM) + 64,
        };
        let mut ids: Vec<Id> = (0..all as u64).map(|i| PrivateKey::from_seed(i).public_key()).collect();
        ids.sort();
        let key = |i| VoteKey::new(RustCrypto::generate(&genesis_seed(i)).1);
        let members = Map::from_iter_dedup((0..first).map(|i| (ids[i].clone(), key(i))));
        let listings = (0..first).map(|i| identity(&genesis_service(i)).1).collect();
        let genesis = Block::genesis_with(&params, members, listings, &fixed("launch", 0)).expect("genesis");
        let config = simulated::Config {
            max_size: max_payload_size::<Id, RustCrypto, Service<Id, H>>(&params).max(max_size(3 * H)) as u32,
            max_peers_per_set: NonZeroUsize::new(all).expect("some nodes"),
            disconnect_on_block: !shape.hears_blocked,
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
            oracle.add_link(a.clone(), b.clone(), link.clone()).await.expect("linked");
        }
        let received = (0..all).map(|_| Default::default()).collect();
        Testnet {
            context,
            oracle,
            shape,
            params,
            ids,
            genesis,
            unheard: Vec::new(),
            dialed: Dialed::default(),
            tap: None,
            voices: BTreeMap::new(),
            first,
            nodes: BTreeMap::new(),
            lives: 0,
            received,
        }
    }

    pub fn config(&self, i: usize) -> Config<Id> {
        Config {
            me: self.ids[i].clone(),
            params: self.params,
            plan: self.shape.plan,
            window: self.shape.window,
            room: ROOM,
            tick: Duration::from_millis(50),
            pace: Duration::from_millis(self.shape.pace),
            lifetime: Duration::from_secs(self.shape.lifetime),
            partition: format!("prepared-{i}"),
        }
    }

    /// Starts node `i`, or starts it again on its stores. A newcomer may walk to the newest turn.
    pub async fn start_with(&mut self, i: usize, walk: bool, cheat: Option<Arc<dyn Cheat>>) {
        self.lives += 1;
        let context =
            self.context.child("node").with_attribute("index", i).with_attribute("life", self.lives);
        let control = self.oracle.control(self.ids[i].clone());
        let mut channels = Vec::new();
        for (channel, count) in self.received[i].iter().enumerate() {
            let quota = Quota::per_second(NZU32!(4096));
            let (sender, receiver) = control.register(channel as u64, quota).await.expect("registered");
            let unheard = self.unheard.iter().filter(|(to, _, on)| *to == i && *on == channel);
            let unheard = unheard.map(|(_, from, _)| self.ids[*from].clone()).collect();
            let tap = self.tap.clone().filter(|_| channel == SESSIONS).map(|tap| (i, tap));
            channels.push((sender, Counted(receiver, count.clone(), unheard, tap)));
        }
        self.voices.insert(i, channels[SESSIONS].0.clone());
        let prepared = self.config(i);
        let (params, genesis, peers) = (self.params, self.genesis.clone(), self.oracle.manager());
        if i < self.first {
            let (vote, service) = (genesis_seed(i), genesis_service(i));
            chain_epochs::store::install(context.child("install"), format!("keys-{i}"), &vote, &service)
                .await;
        }
        let bootstrap = self.nodes.keys().map(|other| self.ids[*other].clone()).collect();
        let (announced, dialed) = (self.shape.relay, self.dialed.clone());
        let (sender, receiver) = oneshot::channel();
        // One task holds the node and its service, so that both stop at once.
        let handle = context.spawn(move |context| async move {
            let mut next = || channels.pop().expect("seven channels");
            let (me, rota) = (prepared.me.clone(), Rota::default());
            let (form, _) =
                chain_prepared::start(context.child("prepared"), prepared, control.clone(), next());
            form.cheat(cheat);
            let config = chain_epochs::Config::<_, RustCrypto, _, _, _, _> {
                me,
                params,
                genesis,
                form: form.clone(),
                blocker: control,
                peers,
                directory: Box::new(dialed),
                observer: Box::new(rota.clone()),
                strategy: Sequential,
                partition: format!("node-{i}"),
                key_partition: format!("keys-{i}"),
                bootstrap,
                walk,
                trusted: None,
                attest_every: 0,
                payload: 64,
                timeout: Duration::from_millis(400),
                tick: Duration::from_millis(500),
            };
            let (gossip, broadcast, backfill, resolver) = (next(), next(), next(), next());
            let (certificates, votes) = (next(), next());
            let (mailbox, handle) = if announced {
                let relay = chain_relay::Config {
                    me: config.me.clone(),
                    place: Place::Multiplexer,
                    committees: move |epoch| rota.voters(epoch),
                    layout: Announced::of::<H>(),
                    blocker: config.blocker.clone(),
                    settings: Settings::default(),
                };
                let context_relay = context.child("relay");
                let wrapped = chain_relay::start::<Digest48, Sha256, _, _, _, _, _, _, _, _>(
                    context_relay,
                    relay,
                    votes,
                    certificates,
                );
                let (votes, certificates) = (wrapped.votes, wrapped.certificates);
                let channels = Channels { votes, certificates, resolver, backfill, broadcast, gossip };
                chain_epochs::start(context.child("node"), config, channels)
            } else {
                let channels = Channels { votes, certificates, resolver, backfill, broadcast, gossip };
                chain_epochs::start(context.child("node"), config, channels)
            };
            let _ = sender.send((mailbox, form));
            let _ = handle.await;
        });
        let (mailbox, form) = receiver.await.expect("the node starts");
        assert!(self.nodes.insert(i, (mailbox, form, handle)).is_none(), "node {i} runs already");
    }

    pub async fn start(&mut self, nodes: impl IntoIterator<Item = usize>) {
        for i in nodes {
            self.start_with(i, false, None).await;
        }
    }

    /// The channel of the sessions, for a test that acts as node `i`.
    pub async fn channel(&self, i: usize) -> (Sender<Id, Context>, Receiver<Id>) {
        self.register(i, SESSIONS).await
    }

    pub async fn register(&self, i: usize, channel: usize) -> (Sender<Id, Context>, Receiver<Id>) {
        let quota = Quota::per_second(NZU32!(4096));
        self.oracle.control(self.ids[i].clone()).register(channel as u64, quota).await.expect("registered")
    }

    pub async fn stop(&mut self, i: usize) {
        let (_, _, handle) = self.nodes.remove(&i).expect("the node runs");
        handle.abort();
        let _ = handle.await;
        self.context.sleep(Duration::from_millis(1)).await;
    }

    pub fn node(&self, i: usize) -> &Mailbox<Id> {
        &self.nodes[&i].0
    }

    pub fn form(&self, i: usize) -> &Service<Id, H> {
        &self.nodes[&i].1
    }

    pub async fn status(&self, i: usize) -> Status<Id> {
        self.node(i).status().await.expect("the node runs")
    }

    /// The bytes that node `i` has received on a channel.
    pub fn received(&self, i: usize, channel: usize) -> usize {
        self.received[i][channel].load(Ordering::Relaxed)
    }

    /// Whether each of `nodes` takes `height` within `seconds`.
    pub async fn within(&self, seconds: u64, nodes: &[usize], height: u64) -> bool {
        let deadline = self.context.current() + Duration::from_secs(seconds);
        for i in nodes {
            while self.status(*i).await.tip.height < height {
                if self.context.current() > deadline {
                    return false;
                }
                self.context.sleep(Duration::from_millis(10)).await;
            }
        }
        true
    }

    pub async fn reach(&self, nodes: &[usize], height: u64) {
        assert!(self.within(300, nodes, height).await, "height {height} was not reached");
    }

    /// How many of the blocks of an epoch that node `i` holds show seeds. The seeds differ.
    pub async fn seeds(&self, i: usize, epoch: u64) -> usize {
        let mut seeds = Vec::new();
        for height in (epoch * self.shape.length).max(1)..(epoch + 1) * self.shape.length {
            if let Some(block) = self.node(i).block(height).await {
                seeds.extend(record(block.inner().payload()).expect("a record").seeds.first().copied());
            }
        }
        let count = seeds.len();
        seeds.sort_unstable();
        seeds.dedup();
        assert_eq!(seeds.len(), count);
        count
    }

    /// The dealers of the table that node `i` holds for an epoch.
    pub fn dealers(&self, i: usize, epoch: u64) -> Option<Vec<u16>> {
        Some(self.form(i).table(epoch)?.table.head.dealers.clone())
    }

    /// Hands in the change to `names`, where each of `fresh` offers a new key.
    pub async fn change(&self, names: &[usize], fresh: &[usize], approvers: &[usize]) {
        let mut entries = Vec::new();
        for i in names {
            let key = if fresh.contains(i) { self.node(*i).offer().await } else { None };
            entries.push((self.ids[*i].clone(), key));
        }
        let change = Change { sequence: 1, names: Map::from_iter_dedup(entries) };
        let mut approvals = Vec::new();
        for i in approvers {
            approvals.extend(self.node(*i).approve(change.clone()).await);
        }
        assert!(self.node(approvers[0]).submit(change, approvals).await);
    }

    pub async fn assert_none_blocked(&self) {
        assert!(self.oracle.blocked().await.expect("the network runs").is_empty());
    }
}
