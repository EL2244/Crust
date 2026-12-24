//! A chain of nodes on Freshet whose members prepare their own sessions, on the deterministic runtime and the simulated
//! network. All nodes run the code of the crates. A play may change, drop or hold back messages on the wire, set the
//! delay of links, stop and start nodes and cut their journals. For a cheater it may also pick the records of its
//! blocks, the cards on its desk and the time of its call to retire.
#![allow(dead_code)]

use bytes::Bytes;
use chain_core::header::Header;
use chain_epochs::{
    Block, Channels, Form, Mailbox, Params, elector::InTurn, form::Held, max_payload_size, observer::Rota,
    rules::State,
};
use chain_locked::prepare::wire::{Head, RETIRE};
use chain_locked::{
    Certificate, Cut, Deliver, Scheme, Service, Trim,
    desk::{Desk, Request},
    prepare,
    service::{self, max_record},
};
use chain_relay::wire::{self, Kind, Subject, read_subject, read_varint};
use chain_relay::{Place, Settings};
use chain_scheme::{Backend, Digest48, Party, Plain, VoteKey};
use commonware_consensus::{simplex::types, types::Epoch};
use commonware_cryptography::{
    Digested, Sha256, Signer as _,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_p2p::simulated::{self, Link, Network, Oracle};
use commonware_p2p::{Message, Receiver, Recipients, Sender as _};
use commonware_parallel::Sequential;
use commonware_runtime::deterministic::{self, Context};
use commonware_runtime::{Clock, Handle, IoBuf, Quota, Runner, Spawner as _, Supervisor as _};
use commonware_utils::{
    NZU32, NZUsize,
    channel::{mpsc, oneshot},
    ordered::Map,
    probability,
    sync::Mutex,
};
use futures::future::BoxFuture;
use harness::seed::fixed;
use std::collections::{BTreeMap, BTreeSet};
use std::{fmt, num::NonZeroUsize, sync::Arc, time::Duration};

pub type Id = PublicKey;
type Inner = Service<Id, Plain>;
type Ends = Vec<(simulated::Sender<Id, Context>, simulated::Receiver<Id>)>;

pub const CERTIFICATES: u64 = 0;
pub const VOTES: u64 = 1;
pub const RESOLVER: u64 = 2;
pub const BACKFILL: u64 = 3;
pub const BLOCKS: u64 = 4;
pub const GOSSIP: u64 = 5;
pub const PREPARE: u64 = 6;

/// A message on its way.
#[derive(Clone, Copy)]
pub struct Hop {
    pub from: usize,
    pub to: usize,
    pub channel: u64,
}

/// Whether the message arrives. It may be changed.
pub type Wire = Box<dyn FnMut(Hop, &mut Vec<u8>) -> bool + Send>;
/// The record for a block on this parent, from the one that the code offers.
pub type Builds = Arc<dyn Fn(&Header, Bytes) -> Bytes + Send + Sync>;

/// The subject of a vote, of a certificate or of its announcement, with the place of its first byte.
pub fn about(hop: Hop, bytes: &[u8]) -> Option<(Subject, usize)> {
    if hop.channel > VOTES {
        return None;
    }
    let at = read_varint(bytes, 0)?.1;
    // An announcement has its kind and a digest of 32 bytes before the subject.
    let at = if bytes.get(at) == Some(&0x80) { at + 1 + 32 } else { at };
    (!wire::is_relay(&bytes[at..])).then_some((read_subject(&bytes[at..], 48)?, at))
}

/// The head of a piece of the preparation.
pub fn piece(hop: Hop, bytes: &[u8]) -> Option<Head> {
    (hop.channel == PREPARE).then(|| Head::read(bytes).expect("a piece").0)
}

/// The member that leads a view.
pub fn leader(n: usize, epoch: u64, view: u64) -> usize {
    ((epoch + view.max(2)) % n as u64) as usize
}

#[derive(Default)]
struct Watch {
    wire: Option<Wire>,
    /// Certificates that arrived or were announced: epoch, view, kind and form.
    shown: BTreeSet<(u64, u64, Kind, u8)>,
    /// Calls to retire that arrived: epoch and sender.
    calls: BTreeSet<(u64, usize)>,
}

struct Tap<R>(R, usize, u64, Vec<Id>, Arc<Mutex<Watch>>);

impl<R> fmt::Debug for Tap<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Tap")
    }
}

impl<R: Receiver<PublicKey = Id>> Receiver for Tap<R> {
    type Error = R::Error;
    type PublicKey = Id;

    async fn recv(&mut self) -> Result<Message<Id>, R::Error> {
        loop {
            let (peer, message) = self.0.recv().await?;
            let from = self.3.iter().position(|id| *id == peer).expect("a node");
            let (hop, mut bytes) = (Hop { from, to: self.1, channel: self.2 }, message.as_ref().to_vec());
            let mut watch = self.4.lock();
            if watch.wire.as_mut().is_none_or(|wire| wire(hop, &mut bytes)) {
                if let Some((s, at)) = about(hop, &bytes).filter(|_| hop.channel == CERTIFICATES) {
                    watch.shown.insert((s.epoch, s.slot.view, s.slot.kind, bytes[at + s.len]));
                }
                let call = piece(hop, &bytes).filter(|head| head.kind == RETIRE);
                watch.calls.extend(call.map(|head| (head.epoch, from)));
                return Ok((peer, IoBuf::from(bytes)));
            }
        }
    }

    fn capacity(&self) -> NonZeroUsize {
        self.0.capacity()
    }
}

/// The form of the crate. A cheater picks the records of its blocks, and passes its own test with them.
#[derive(Clone)]
pub struct Played(Inner, Option<Builds>);

impl Form<Id, Plain> for Played {
    const NAME: u32 = Inner::NAME;
    const ADDRESSED: bool = Inner::ADDRESSED;
    type Scheme = Scheme<Id, Plain>;
    type Elector = InTurn;

    fn scheme(&self, epoch: Epoch, party: Party<Id, Plain>) -> Self::Scheme {
        self.0.scheme(epoch, party)
    }

    fn elector(&self, epoch: Epoch) -> InTurn {
        self.0.elector(epoch)
    }

    fn list(certificate: &Certificate) -> Option<Bytes> {
        Inner::list(certificate)
    }

    fn stored(&self, epoch: Epoch, party: Party<Id, Plain>) -> Self::Scheme {
        self.0.stored(epoch, party)
    }

    fn build(&self, context: &types::Context<Digest48, Id>, parent: &Header) -> Option<Bytes> {
        let offered = self.0.build(context, parent)?;
        Some(if let Some(builds) = &self.1 { builds(parent, offered) } else { offered })
    }

    fn step(&self, block: &Digested<Block<Id>>, after: &State<Id>) -> bool {
        self.0.step(block, after) || self.1.is_some()
    }

    fn finalized(
        &self,
        block: &Digested<Block<Id>>,
        after: &State<Id>,
        held: Held,
    ) -> BoxFuture<'static, ()> {
        self.0.finalized(block, after, held)
    }

    fn resume(&self, tip: &Header, state: &State<Id>, origin: &Bytes, held: Held) -> BoxFuture<'static, ()> {
        self.0.resume(tip, state, origin, held)
    }

    fn fresh(&self) {
        self.0.fresh()
    }

    fn halts(&self) -> BoxFuture<'static, ()> {
        self.0.halts()
    }
}

pub struct Node {
    pub mailbox: Mailbox<Id>,
    pub form: Inner,
    pub desk: Desk,
    actor: mpsc::UnboundedSender<Request<Id, Plain>>,
    handle: Handle<()>,
}

pub struct Chain {
    pub context: Context,
    pub oracle: Oracle<Id, Context>,
    pub params: Params,
    pub ids: Vec<Id>,
    pub genesis: Block<Id>,
    /// The views of a session, and patience and wait of the preparation.
    pub sessions: (usize, Duration, Duration),
    /// The nodes whose own calls to retire leave only on the word of the play.
    pub cheaters: Vec<usize>,
    pub nodes: BTreeMap<usize, Node>,
    watch: Arc<Mutex<Watch>>,
    raw: BTreeMap<usize, simulated::Sender<Id, Context>>,
    /// The channels of nodes that have not yet started, so that no first message is lost.
    ready: BTreeMap<usize, Ends>,
    lives: u64,
}

pub fn genesis_seed(i: usize) -> [u8; 32] {
    fixed("chain-attacks/freshet", i as u64)
}

pub fn millis(count: u64) -> Duration {
    Duration::from_millis(count)
}

/// Runs a play on n members, with epochs of this many heights and a new term after each "refresh" epochs.
pub fn play<T, F: Future<Output = T>>(
    seed: u64,
    (n, length, refresh): (usize, u64, u64),
    moves: impl FnOnce(Chain) -> F,
) -> T {
    let config = deterministic::Config::new().with_seed(seed).with_timeout(Some(Duration::from_secs(300)));
    deterministic::Runner::new(config)
        .start(|context| async move { moves(Chain::new(context, n, length, refresh).await).await })
}

impl Chain {
    async fn new(context: Context, n: usize, length: u64, refresh: u64) -> Self {
        let params = Params {
            length,
            refresh,
            quiet: 1,
            extra: 0,
            distinct: false,
            labelled: false,
            // The chain pays for distinct keys only if the form asks for them.
            addressed: Played::ADDRESSED,
            form: 2,
            max_members: 10,
            max_items: 8,
            max_payload: max_record(10) + 64,
        };
        let mut ids: Vec<Id> = (0..n as u64).map(|i| PrivateKey::from_seed(i).public_key()).collect();
        ids.sort();
        let key = |i| VoteKey::new(Plain::generate(&genesis_seed(i)).1);
        let members = Map::from_iter_dedup((0..n).map(|i| (ids[i].clone(), key(i))));
        let genesis =
            Block::genesis_with(&params, members, Vec::new(), &fixed("launch", 0)).expect("genesis");
        let config = simulated::Config {
            max_size: max_payload_size::<Id, Plain, Played>(&params).max(prepare::MAX_MESSAGE) as u32,
            max_peers_per_set: NonZeroUsize::new(n).expect("some nodes"),
            disconnect_on_block: true,
            tracked_peer_sets: NZUsize!(2),
        };
        let (network, oracle) = Network::new_with_peers(context.child("network"), config, ids.clone()).await;
        network.start();
        let (sessions, nodes) = ((3 * length as usize / 2, millis(1000), millis(60)), BTreeMap::new());
        let (cheaters, watch) = (Vec::new(), Arc::default());
        let (raw, ready) = (BTreeMap::new(), BTreeMap::new());
        let mut chain = Chain {
            context,
            oracle,
            params,
            ids,
            genesis,
            sessions,
            cheaters,
            nodes,
            watch,
            raw,
            ready,
            lives: 0,
        };
        for i in 0..n {
            let ends = chain.register(i).await;
            chain.ready.insert(i, ends);
        }
        chain.link(|_, _| true, 20).await;
        chain
    }

    async fn register(&self, i: usize) -> Ends {
        let (control, mut ends) = (self.oracle.control(self.ids[i].clone()), Vec::new());
        for channel in 0..7 {
            ends.push(control.register(channel, Quota::per_second(NZU32!(4096))).await.expect("registered"));
        }
        ends
    }

    /// Sets the delay of the chosen links.
    pub async fn link(&self, chosen: impl Fn(usize, usize) -> bool, delay: u64) {
        let n = self.ids.len();
        for (a, b) in (0..n * n).map(|k| (k / n, k % n)).filter(|(a, b)| a != b && chosen(*a, *b)) {
            let link = Link { latency: millis(delay), jitter: millis(2), success_rate: probability!(1.0) };
            let _ = self.oracle.remove_link(self.ids[a].clone(), self.ids[b].clone()).await;
            self.oracle.add_link(self.ids[a].clone(), self.ids[b].clone(), link).await.expect("linked");
        }
    }

    pub fn wire(&self, wire: impl FnMut(Hop, &mut Vec<u8>) -> bool + Send + 'static) {
        self.watch.lock().wire = Some(Box::new(wire));
    }

    /// Starts node i, or starts it again on its stores.
    pub async fn start_with(&mut self, i: usize, builds: Option<Builds>) {
        self.lives += 1;
        let context =
            self.context.child("node").with_attribute("index", i).with_attribute("life", self.lives);
        let (me, control) = (self.ids[i].clone(), self.oracle.control(self.ids[i].clone()));
        let mut channels = Vec::new();
        let ends = if let Some(ends) = self.ready.remove(&i) { ends } else { self.register(i).await };
        for (channel, ends) in (0..).zip(ends) {
            self.raw.extend((channel == PREPARE).then(|| (i, ends.0.clone())));
            channels.push((ends.0, Tap(ends.1, i, channel, self.ids.clone(), self.watch.clone())));
        }
        let (params, genesis, peers) = (self.params, self.genesis.clone(), self.oracle.manager());
        let install = chain_epochs::store::install;
        install(context.child("install"), format!("keys-{i}"), &genesis_seed(i), &[0; 32]).await;
        let bootstrap = self.nodes.keys().map(|other| self.ids[*other].clone()).collect();
        let ((views, patience, wait), cheats) = (self.sessions, self.cheaters.contains(&i));
        let (sender, receiver) = oneshot::channel();
        let handle = context.spawn(move |context| async move {
            let mut next = || channels.pop().expect("seven channels");
            let config = service::Config {
                params,
                filler: 64,
                partition: format!("board-{i}"),
                patience: millis(800),
            };
            let mut started = service::start(context.child("board"), config).await;
            let (form, desk, rota) = (started.form, started.desk, Rota::default());
            let (actor, requests) = mpsc::unbounded_channel();
            let (onward, mut asked) = (actor.clone(), std::mem::replace(&mut started.requests, requests));
            context.child("calls").spawn(move |_| async move {
                while let Some(request) = asked.recv().await {
                    if !(cheats && matches!(request, Request::Retire { .. })) {
                        let _ = onward.send(request);
                    }
                }
            });
            let config = prepare::Config {
                views,
                spares: (4, 2),
                deployment: [3; 32],
                lasting: Arc::new(fixed("chain-attacks/lasting", i as u64).into()),
                partition: format!("sessions-{i}"),
                patience,
                wait,
                rate: 100_000,
                strategy: Sequential,
            };
            let (child, channel) = (context.child("prepare"), next());
            prepare::start(child, config, control.clone(), channel, desk.clone(), started.requests);
            let config = chain_epochs::Config::<_, Plain, _, _, _, _> {
                me: me.clone(),
                params,
                genesis,
                form: Played(form.clone(), builds),
                blocker: control.clone(),
                peers,
                directory: Box::new(()),
                observer: Box::new(rota.clone()),
                strategy: Sequential,
                partition: format!("node-{i}"),
                key_partition: format!("keys-{i}"),
                bootstrap,
                walk: false,
                trusted: None,
                attest_every: 0,
                payload: 64,
                timeout: millis(400),
                tick: millis(500),
            };
            let (gossip, broadcast, backfill, resolver) = (next(), next(), next(), next());
            let relay = chain_relay::Config {
                me: me.clone(),
                place: Place::Multiplexer,
                committees: move |epoch| rota.voters(epoch),
                layout: Cut,
                blocker: control,
                settings: Settings::default(),
            };
            let start = chain_relay::start::<Digest48, Sha256, _, _, _, _, _, _, _, _>;
            let relay = start(context.child("relay"), relay, next(), next());
            let votes = (Trim(relay.votes.0), Trim(relay.votes.1));
            let certificates = (relay.certificates.0, Deliver::new(relay.certificates.1, me, started.inbox));
            let channels = Channels { votes, certificates, resolver, backfill, broadcast, gossip };
            let (mailbox, handle) = chain_epochs::start(context.child("node"), config, channels);
            let _ = sender.send((mailbox, form, desk, actor));
            let _ = handle.await;
        });
        let (mailbox, form, desk, actor) = receiver.await.expect("the node starts");
        self.nodes.insert(i, Node { mailbox, form, desk, actor, handle });
    }

    pub async fn start(&mut self, nodes: impl IntoIterator<Item = usize>) {
        for i in nodes {
            self.start_with(i, None).await;
        }
    }

    pub async fn stop(&mut self, i: usize) {
        let node = self.nodes.remove(&i).expect("the node runs");
        node.handle.abort();
        let _ = node.handle.await;
        self.context.sleep(millis(1)).await;
    }

    pub async fn pause(&self, count: u64) {
        self.context.sleep(millis(count)).await;
    }

    pub async fn height(&self, i: usize) -> u64 {
        self.nodes[&i].mailbox.status().await.expect("the node runs").tip.height
    }

    /// Waits until node i has this height, for two minutes at most.
    pub async fn reach(&self, i: usize, height: u64) -> bool {
        let end = self.context.current() + Duration::from_secs(120);
        while self.height(i).await < height && self.context.current() < end {
            self.context.sleep(millis(5)).await;
        }
        self.height(i).await >= height
    }

    /// A cheater signs and spreads its call to retire.
    pub fn call(&self, i: usize, epoch: u64) {
        assert!(self.cheaters.contains(&i));
        let _ = self.nodes[&i].actor.send(Request::Retire { epoch });
    }

    /// A cheater sends a piece of the preparation that it has held back.
    pub fn send(&mut self, from: usize, to: usize, piece: Vec<u8>) {
        assert!(self.cheaters.contains(&from));
        self.raw.get_mut(&from).unwrap().send(Recipients::One(self.ids[to].clone()), piece, false);
    }

    /// The number of views of an epoch that are final on one signature.
    pub fn signed(&self, epoch: u64) -> usize {
        self.watch.lock().shown.iter().filter(|s| s.0 == epoch && s.2 == Kind::Finalize && s.3 == 2).count()
    }

    /// The honest members that have called to retire the session of this epoch.
    pub fn callers(&self, epoch: u64) -> Vec<usize> {
        let calls = self.watch.lock().calls.clone();
        calls.into_iter().filter(|c| c.0 == epoch && !self.cheaters.contains(&c.1)).map(|c| c.1).collect()
    }

    /// The views of an epoch with a certificate of this kind.
    pub fn views(&self, epoch: u64, kind: Kind) -> BTreeSet<u64> {
        self.watch.lock().shown.iter().filter(|s| s.0 == epoch && s.2 == kind).map(|s| s.1).collect()
    }

    /// The final blocks of an epoch at node i: the view that proposed each, and its record.
    pub async fn blocks(&self, i: usize, epoch: u64) -> Vec<(u64, Bytes)> {
        let mut out = Vec::new();
        for height in (epoch * self.params.length).max(1)..(epoch + 1) * self.params.length {
            if let Some(block) = self.nodes[&i].mailbox.block(height).await {
                let (record, filler) = block.inner().payload().split_at(block.inner().payload().len() - 64);
                out.push((
                    u64::from_be_bytes(*filler.first_chunk().unwrap()),
                    Bytes::copy_from_slice(record),
                ));
            }
        }
        out
    }

    /// The place in its epoch, from 1, of the block that retires the session.
    pub async fn retired(&self, i: usize, epoch: u64) -> Option<usize> {
        Some(1 + self.blocks(i, epoch).await.iter().position(|block| block.1[0] == 2)?)
    }

    /// The members that hold the session on which this epoch runs or will run.
    pub fn holders(&self, epoch: u64, tab: &[u8]) -> Vec<usize> {
        let holds =
            |node: &Node| node.desk.lock().kept.get(&epoch).is_some_and(|k| k.iter().any(|s| s.0.tab == tab));
        self.nodes.iter().filter(|(_, node)| holds(node)).map(|(i, _)| *i).collect()
    }
}
