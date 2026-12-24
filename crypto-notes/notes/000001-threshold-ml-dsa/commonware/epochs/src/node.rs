//! A node: one engine of Simplex for each epoch, marshal below it, and the duties of a term.

use crate::application::{App, Ledger, Parents, formed, passes};
use crate::block::Block;
use crate::directory::Directory;
use crate::form::{Form, Store, Verifiers};
use crate::gather::{Course, Gather, course, keep_early};
use crate::mailbox::{Approval, Finalized, Mailbox, Request, Status};
use crate::observer::Observer;
use crate::pool::{fits, in_scope, near, open, stays, unmarked};
use crate::rules::{Change, Item, Members, Params, State, Term};
use crate::slots;
use crate::store::{Coins, Counter, Keys, Previous, Slot, Snapshot, Snapshots, owner, public};
use crate::walk::{retire, walk};
use crate::wire::{self, Attestation, Message, Turn};
use bytes::Bytes;
use chain_core::committee::quorum;
use chain_core::header::{Header, epoch, is_last};
use chain_core::{Digest, vote};
use chain_scheme::{Backend, Digest48, Party, VoteKey, VoteSecret, Voters};
use commonware_actor::mailbox;
use commonware_broadcast::buffered;
use commonware_codec::{CodecShared, Decode, Encode};
use commonware_consensus::{
    Reporters,
    marshal::{
        self, Start,
        core::{Actor as Marshal, Mailbox as MarshalMailbox},
        resolver::p2p as backfill,
        standard::{Inline, Standard},
    },
    simplex::{self, Floor, ForwardPolicy, SkipBudget, SkipPolicy, scheme::Scheme, types::Finalization},
    types::{Epoch, FixedEpocher, Height, ViewDelta},
};
use commonware_cryptography::{Digested, Digestible, PublicKey, certificate::Verifier};
use commonware_macros::select;
use commonware_p2p::{
    Blocker, Provider, Receiver, Recipients, Sender,
    utils::mux::{Builder, MuxHandle, Muxer, SubReceiver, SubSender, prefixed},
};
use commonware_parallel::Strategy;
use commonware_runtime::{
    Clock, Handle, IoBuf, Metrics, Spawner, Storage, Supervisor, buffer::paged::CacheRef,
};
use commonware_storage::{
    archive::{Archive, Identifier, prunable},
    translator::EightCap,
};
use commonware_utils::{
    Acknowledgement, NZU16, NZU64, NZUsize, NonZeroDuration, Participant, acknowledgement::Exact,
    ordered::Set, vec::NonEmptyVec,
};
use rand_core::CryptoRng;
use std::{
    collections::{BTreeMap, HashMap, VecDeque},
    num::{NonZeroU64, NonZeroUsize},
    sync::Arc,
    time::Duration,
};
use tracing::{debug, error, info, warn};

const MAILBOX: NonZeroUsize = NZUsize!(256);
const BUFFER: NonZeroUsize = NZUsize!(64 * 1024);
/// Attested headers of the running term that a node keeps for clients.
const RECENT: usize = 8;
/// Requests for turns that a peer gets answered between two ticks.
const SERVED: usize = 8;

/// What a runtime must offer.
pub trait Runtime: Spawner + Supervisor + Clock + Storage + Metrics + CryptoRng {}
impl<E: Spawner + Supervisor + Clock + Storage + Metrics + CryptoRng> Runtime for E {}

/// The largest message that a node sends on any of its channels.
pub fn max_payload_size<P: PublicKey, B: Backend, F: Form<P, B>>(params: &Params) -> usize {
    let most = u32::try_from(params.max_members).expect("the bound on members fits 32 bits");
    let finalization = Finalization::<F::Scheme, Digest48>::max_encode_size(most);
    prefixed(simplex::max_payload_size::<F::Scheme, Digest48>(most))
        .max(marshal::max_payload_size::<Standard<Block<P>>, F::Scheme>(most, params))
        .max(wire::max_size::<P>(params, finalization))
}

/// The settings of a node.
pub struct Config<P: PublicKey, B: Backend, F, X, Y, T> {
    /// The node's identity.
    pub me: P,
    /// The constants of the chain.
    pub params: Params,
    /// The first block.
    pub genesis: Block<P>,
    /// The scheme and elector.
    pub form: F,
    /// Blocks peers that send invalid messages.
    pub blocker: X,
    /// The peers that the network tracks.
    pub peers: Y,
    /// Tells the network whom to connect.
    pub directory: Box<dyn Directory<P>>,
    /// Told of the node's steps.
    pub observer: Box<dyn Observer<P, B>>,
    /// How checks are spread over threads.
    pub strategy: T,
    /// The prefix of the partitions that hold blocks, votes and state. The node adds a number that its key store
    /// takes at the first start, so a new key store opens a new chain store.
    pub partition: String,
    /// The partition of the vote keys ([`crate::store::install`]). It stays out of backups. It names the chain from
    /// the first turn on, and the node too once a key in it runs or is drawn or marked. A start under other names ends
    /// at once.
    pub key_partition: String,
    /// Peers to ask besides the members that the node knows.
    pub bootstrap: Vec<P>,
    /// At the first start, walk as a client to the newest turn and start there.
    pub walk: bool,
    /// The digest of genesis that the source names, a turn that the operator trusts, and its committee. The walk
    /// starts there in place of genesis. It needs a later turn to end at, so the newest turn does not serve, and a
    /// peer in `bootstrap`.
    pub trusted: Option<(Digest, Header, Members<P>)>,
    /// Attest each header whose height is a multiple of this. 0 attests turns only.
    pub attest_every: u64,
    /// Bytes of filler in each proposed block.
    pub payload: usize,
    /// The time to wait for a proposal. The other timeouts of consensus are multiples of it.
    pub timeout: Duration,
    /// The time between repeats of posts, marks, attestations and requests.
    pub tick: Duration,
}

/// The channels of a node. Consensus's three are shared by all epochs.
pub struct Channels<V, C, N> {
    /// Votes.
    pub votes: V,
    /// Certificates.
    pub certificates: C,
    /// Certificates that consensus fetches.
    pub resolver: N,
    /// Blocks and finalizations that marshal fetches.
    pub backfill: N,
    /// Proposed blocks.
    pub broadcast: N,
    /// Posts, marks, changes, attestations and turns.
    pub gossip: N,
}

type Shelf<E, V> = prunable::Archive<EightCap, E, Digest48, V>;
type Keeper<E, P, S, T> = Marshal<
    E,
    Standard<Block<P>>,
    Verifiers<S>,
    Shelf<E, Finalization<S, Digest48>>,
    Shelf<E, Arc<Block<P>>>,
    FixedEpocher,
    T,
    Exact,
>;
/// One epoch's share of a channel.
type Lane<S, P> = (SubSender<S>, SubReceiver<P>);
/// One epoch's votes, certificates and fetched certificates.
type Lanes<V, C, N, P> = (Lane<V, P>, Lane<C, P>, Lane<N, P>);

/// Consensus's channels, split by epoch.
struct Split<P: PublicKey, V: Sender, C: Sender, N: Sender> {
    votes: MuxHandle<V>,
    certificates: MuxHandle<C>,
    resolver: MuxHandle<N>,
    /// The lanes of an epoch that the node has not entered, where early messages wait.
    ahead: Option<(u64, Lanes<V, C, N, P>)>,
}

impl<P, V, C, N> Split<P, V, C, N>
where
    P: PublicKey,
    V: Sender<PublicKey = P>,
    C: Sender<PublicKey = P>,
    N: Sender<PublicKey = P>,
{
    async fn open(&mut self, at: u64) -> Lanes<V, C, N, P> {
        let once = "the lanes of an epoch open once";
        (
            self.votes.register(at).await.expect(once),
            self.certificates.register(at).await.expect(once),
            self.resolver.register(at).await.expect(once),
        )
    }

    /// The lanes of epoch `at`. Those of the next epoch open ahead.
    async fn take(&mut self, at: u64) -> Lanes<V, C, N, P> {
        let lanes = match self.ahead.take().filter(|(held, _)| *held == at) {
            Some((_, lanes)) => lanes,
            None => self.open(at).await,
        };
        self.ahead = Some((at + 1, self.open(at + 1).await));
        lanes
    }
}

pub(crate) type Turns<E, P> = prunable::Archive<EightCap, E, Digest48, Turn<P>>;
type Wrapped<E, P, B, F> = Inline<E, <F as Form<P, B>>::Scheme, App<P, B, F>, Block<P>, FixedEpocher>;

struct Node<E, P, B, F, X, T, V, C, N>
where
    E: Runtime,
    P: PublicKey,
    B: Backend,
    F: Form<P, B>,
    V: Sender<PublicKey = P>,
    C: Sender<PublicKey = P>,
    N: Sender<PublicKey = P>,
{
    context: E,
    me: P,
    params: Params,
    genesis: Digest,
    form: F,
    blocker: X,
    directory: Box<dyn Directory<P>>,
    observer: Box<dyn Observer<P, B>>,
    strategy: T,
    partition: String,
    bootstrap: Vec<P>,
    attest_every: u64,
    timeout: Duration,
    cache: CacheRef,

    keys: Keys<E>,
    counter: Counter<E>,
    snapshots: Snapshots<E, P>,
    turns: Option<Turns<E, P>>,
    ledger: Ledger<P>,
    verifiers: Verifiers<F::Scheme>,
    marshal: MarshalMailbox<F::Scheme, Standard<Block<P>>>,
    store: Store<P, F::Scheme>,
    application: Wrapped<E, P, B, F>,
    /// On a labelled chain alone.
    parents: Option<Parents<E, P, B, F>>,

    split: Split<P, V, C, N>,
    gossip: N,
    engine: Option<Handle<()>>,
    /// The engine waits for the form.
    waits: bool,

    tip: Header,
    state: State<P>,
    previous: Option<Previous<P>>,
    peers_at: u64,
    secret: Option<VoteSecret<B>>,
    /// The keys have not reached a later term than the one that the node is in.
    current: bool,
    party: Party<P, B>,
    /// A block that waits for a finalization of its epoch, or for the node to pass the turn below it.
    held: Option<(Digested<Block<P>>, Exact)>,
    /// The digests of the next blocks, up to the finalization that was found to fit.
    covered: VecDeque<Digest48>,
    /// The turn that the node has taken as final and not yet passed.
    pending: Option<Gather<P, B>>,
    recent: BTreeMap<u64, Gather<P, B>>,
    early: HashMap<P, VecDeque<Attestation>>,
    /// The node's own items, each with its scope. A post or mark stays while its scope lasts, so that it
    /// is signed once, and leaves only while its place is free.
    mine: Vec<(Digest, Item<P>)>,
    asked: usize,
    /// The requests for turns that each peer has made since the last tick.
    served: HashMap<P, usize>,
    dead: bool,
    retires: bool,
}

/// Views of consensus that stay behind the last final one.
const KEPT: ViewDelta = ViewDelta::new(10);

/// The time that a peer has to answer a fetch, and the pause before the next try.
fn fetching(timeout: Duration) -> (NonZeroDuration, Duration) {
    (NonZeroDuration::new_panic(timeout * 2), timeout / 4)
}

/// Opens the archive `name` of the chain store.
async fn shelf<E: Runtime, V: CodecShared>(
    context: &E,
    partition: &str,
    name: &'static str,
    codec: V::Cfg,
    cache: &CacheRef,
) -> Shelf<E, V> {
    let config = prunable::Config {
        metadata_partition: format!("{partition}-{name}-checked"),
        key_partition: format!("{partition}-{name}-index"),
        value_partition: format!("{partition}-{name}-records"),
        items_per_section: NZU64!(1024),
        compression: None,
        codec_config: codec,
        translator: EightCap,
        key_page_cache: cache.clone(),
        key_write_buffer: BUFFER,
        value_write_buffer: BUFFER,
        replay_buffer: BUFFER,
    };
    Shelf::init(context.child(name), config).await.expect("the archive opens")
}

/// Marshal on the chain store's finalizations and blocks, not yet started.
async fn keeper<E: Runtime, P: PublicKey, S: Scheme<Digest48, PublicKey = P>, T: Strategy>(
    context: &E,
    (partition, cache): (&str, &CacheRef),
    (params, epocher): (Params, FixedEpocher),
    verifiers: Verifiers<S>,
    start: Start<S, Digest48, Digested<Block<P>>>,
    strategy: T,
) -> (Keeper<E, P, S, T>, MarshalMailbox<S, Standard<Block<P>>>, marshal::core::Floor) {
    let proofs = shelf(context, partition, "proofs", S::certificate_codec_config_unbounded(), cache).await;
    let finals = shelf(context, partition, "finals", params, cache).await;
    let config = marshal::Config {
        partition_prefix: format!("{partition}-keeper"),
        start,
        epocher,
        provider: verifiers,
        block_codec_config: params,
        view_retention: KEPT,
        prunable_items_per_section: NZU64!(64),
        max_repair: NZUsize!(16),
        max_pending_acks: NZUsize!(1),
        strategy,
        mailbox_size: MAILBOX,
        page_cache: cache.clone(),
        key_write_buffer: BUFFER,
        value_write_buffer: BUFFER,
        replay_buffer: BUFFER,
    };
    Marshal::init(context.child("keeper"), proofs, finals, config).await
}

pub(crate) fn voters<P: PublicKey, B: Backend>(domain: Digest, members: &Members<P>) -> Voters<P, B> {
    Voters::new(domain, members).expect("a final block names a committee")
}

/// The partition of an epoch's votes. A node with no key keeps away from a record of its own votes.
fn journal(partition: &str, at: u64, signs: bool) -> String {
    format!("{partition}-{}-{at}", if signs { "votes" } else { "heard" })
}

/// Whether a record of this node's votes in epoch `at` is on disk.
async fn has_votes(context: &impl Storage, partition: &str, at: u64) -> bool {
    context.scan(&journal(partition, at, true)).await.is_ok_and(|blobs| !blobs.is_empty())
}

/// Erases the running key if the noted epoch shows that the record of votes is lost or old.
async fn forget_if_lost<E: Runtime>(context: &E, keys: &mut Keys<E>, partition: &str, at: u64) {
    let voted = keys.voted();
    let kept = voted == Some(at) && has_votes(context, partition, at).await;
    if slots::lost(voted, at, kept) {
        keys.forget_votes().await;
    }
}

fn track<P: PublicKey>(
    directory: &mut dyn Directory<P>,
    params: &Params,
    snapshot: &Snapshot<P>,
    bootstrap: &[P],
) {
    let named = snapshot.state.change.iter().flat_map(|recorded| recorded.change.names.iter());
    let before = snapshot.previous.iter().flat_map(|previous| previous.members.iter());
    // Newcomers that hold keys for a service must reach each other before their term.
    let early = named.clone().filter(|_| params.extra > 0);
    let dialed = Set::from_iter_dedup(snapshot.state.term.members.iter().chain(early).cloned());
    let followers = Set::from_iter_dedup(named.chain(before).cloned());
    directory.track(snapshot.peers_at, &dialed, followers, bootstrap);
}

/// Starts a node. The handle ends when the node stops.
pub fn start<E, P, B, F, X, Y, T, VS, VR, CS, CR, NS, NR>(
    context: E,
    config: Config<P, B, F, X, Y, T>,
    channels: Channels<(VS, VR), (CS, CR), (NS, NR)>,
) -> (Mailbox<P>, Handle<()>)
where
    E: Runtime,
    P: PublicKey,
    B: Backend,
    F: Form<P, B>,
    X: Blocker<PublicKey = P>,
    Y: Provider<PublicKey = P>,
    T: Strategy,
    VS: Sender<PublicKey = P>,
    VR: Receiver<PublicKey = P>,
    CS: Sender<PublicKey = P>,
    CR: Receiver<PublicKey = P>,
    NS: Sender<PublicKey = P>,
    NR: Receiver<PublicKey = P>,
{
    let (sender, requests) = mailbox::new(context.child("mailbox"), MAILBOX);
    let mailbox = Mailbox(sender);
    let reporter = mailbox.clone();
    let handle = context.spawn(move |context| run(context, config, channels, reporter, requests));
    (mailbox, handle)
}

async fn run<E, P, B, F, X, Y, T, VS, VR, CS, CR, NS, NR>(
    mut context: E,
    config: Config<P, B, F, X, Y, T>,
    channels: Channels<(VS, VR), (CS, CR), (NS, NR)>,
    reporter: Mailbox<P>,
    mut requests: mailbox::Receiver<Request<P>>,
) where
    E: Runtime,
    P: PublicKey,
    B: Backend,
    F: Form<P, B>,
    X: Blocker<PublicKey = P>,
    Y: Provider<PublicKey = P>,
    T: Strategy,
    VS: Sender<PublicKey = P>,
    VR: Receiver<PublicKey = P>,
    CS: Sender<PublicKey = P>,
    CR: Receiver<PublicKey = P>,
    NS: Sender<PublicKey = P>,
    NR: Receiver<PublicKey = P>,
{
    let Config {
        me, params, genesis, form, blocker, peers, mut directory, strategy, partition, tick, ..
    } = config;
    let mut gossip = channels.gossip;
    let cache = CacheRef::new(NZU16!(4096), NZUsize!(64));

    assert!(genesis.starts(&params), "genesis holds other constants, or repeats bytes or addresses");
    assert!(params.form == F::NAME, "genesis names another form");
    assert!(params.distinct || !F::DISTINCT, "the form needs distinct extra bytes");
    assert!(params.addressed || !F::ADDRESSED, "the form needs distinct addresses");
    assert!(
        genesis.extras().iter().all(|extra| form.extra_valid(extra)),
        "genesis lists malformed extra bytes"
    );
    assert!(config.payload <= params.max_payload, "the filler exceeds the bound on payloads");
    assert!(config.walk || config.trusted.is_none(), "a trusted turn serves a walk");
    assert!(config.trusted.is_none() || !config.bootstrap.is_empty(), "a trusted turn needs a peer to ask");
    assert!(!config.key_partition.starts_with(&partition), "the keys need a partition of their own");
    let launch = genesis.digest().0;
    assert!(
        config.trusted.as_ref().is_none_or(|turn| turn.0 == launch),
        "the trusted turn is of another chain"
    );

    // The node's own stores. Those of another owner or chain end the start before a key or a note changes.
    let (user, mut fresh) = (owner(me.as_ref(), &launch), [0; 16]);
    context.fill_bytes(&mut fresh);
    let Some(mut keys) = Keys::open(context.child("keys"), &config.key_partition, user, fresh).await else {
        error!("the key store serves another name or another chain");
        return;
    };
    let partition = keys.chain(&partition);
    info!(partition, "the chain store");
    let mut snapshots = Snapshots::open(context.child("state"), format!("{partition}-state"), params).await;
    if snapshots.get().is_some_and(|stored| stored.genesis != launch) {
        error!("the chain store holds another chain");
        return;
    }
    let mut counter = Counter::open(context.child("counter"), format!("{partition}-counter")).await;
    // The chain store's counter is raised first. Any other gap shows a record of votes that was lost,
    // or replaced by another copy.
    if let Some(level) = slots::level(counter.get(), keys.count()) {
        keys.forget_votes().await;
        counter.set(level).await;
        keys.set_count(level, None).await;
    }
    let mut turns: Turns<E, P> = shelf(&context, &partition, "turns", params, &cache).await;
    let snapshot = match snapshots.get() {
        Some(snapshot) => snapshot,
        None => {
            form.fresh();
            keys.forget_votes().await;
            let members = genesis.named().expect("genesis names a committee").clone();
            let term = Term::opened(&params, genesis.header(), members).expect("genesis is valid");
            // No vote tests the label of genesis, so each node does before it starts.
            let due = if params.labelled { Some(form.label(term.committee.clone()).await) } else { None };
            if due != genesis.label().map(|(label, _)| label) || due == Some([0; 64]) {
                error!("genesis lacks the label of its committee");
                return;
            }
            let header = genesis.header().clone();
            let state = State::fresh(term.with(genesis.extras()));
            let (dead, retires) = (false, false);
            let mut snapshot =
                Snapshot { genesis: launch, header, state, previous: None, peers_at: 0, dead, retires };
            if config.walk {
                track(&mut *directory, &params, &snapshot, &config.bootstrap);
                let setting = (&params, &form, &strategy, tick);
                let trusted = config.trusted.map(|(_, origin, members)| {
                    Term::opened(&params, &origin, members).expect("the trusted turn names its committee")
                });
                (snapshot, turns) = walk::<_, _, B, _, _, _, _>(
                    &mut context,
                    setting,
                    (&config.bootstrap, &mut *directory, trusted),
                    (&me, &mut keys),
                    snapshot,
                    turns,
                    &mut gossip,
                )
                .await;
            }
            snapshots.put(snapshot.clone()).await;
            snapshot
        }
    };
    track(&mut *directory, &params, &snapshot, &config.bootstrap);
    if snapshot.dead {
        error!("the chain store is dead: start on an empty one, and keep the key store");
        drop(requests);
        form.halts().await;
        if snapshot.retires {
            retire::<_, _, B, _, _>(
                &context,
                (&params, tick, &me),
                (&snapshot.state.term, &config.bootstrap),
                &mut keys,
                &mut gossip,
            )
            .await;
        }
        return;
    }
    let Snapshot { header, state, previous, peers_at, .. } = snapshot;

    // Marshal, with the term before in reach for the block that ended it.
    let verifiers = Verifiers::new();
    let mut anchor = Start::Genesis(Digested::precomputed(genesis.clone(), genesis.digest()));
    let mut pending = None;
    if let Some(previous) = &previous {
        let origin = &state.term.origin;
        let ended = voters::<P, B>(previous.domain, &previous.members);
        let at = Epoch::new(epoch(params.length, origin.height));
        let scheme = form.stored(at, Party::verifier(ended.clone()));
        if !previous.floor.is_empty() {
            let floor = Finalization::decode_cfg(previous.floor.clone(), &scheme.certificate_codec_config());
            anchor = Start::Floor(floor.expect("the stored finalization decodes"));
        }
        verifiers.insert(at, scheme);
        if !turns.has(Identifier::Key(&Digest48(state.term.domain))).await.expect("the archive reads") {
            let mut gather = Gather::new(origin, ended);
            if let (Some(index), Some(own)) = (previous.members.position(&me), &previous.attestation) {
                gather.signatures.insert(index as u32, own.clone());
            }
            pending = Some(gather);
        }
    }
    let epocher = FixedEpocher::new(NonZeroU64::new(params.length).expect("an epoch has heights"));
    let (actor, marshal, floor) = keeper(
        &context,
        (&partition, &cache),
        (params, epocher.clone()),
        verifiers.clone(),
        anchor,
        strategy.clone(),
    )
    .await;
    let processed = floor.processed().map_or(0, |processed| processed.height().get());
    let current = voters::<P, B>(state.term.domain, &state.term.members);
    if pending.is_none() {
        let at = Epoch::new(epoch(params.length, processed.max(header.height) + 1));
        verifiers.insert(at, form.stored(at, Party::verifier(current.clone())));
    }
    let (fetch_timeout, fetch_retry_delay) = fetching(config.timeout);
    let fetches = backfill::Config {
        public_key: me.clone(),
        peer_provider: peers.clone(),
        blocker: blocker.clone(),
        fetch_timeout,
        fetch_retry_delay,
        priority_requests: false,
        priority_responses: false,
        mailbox_size: MAILBOX,
    };
    let fetcher = backfill::init(context.child("fetcher"), fetches, channels.backfill);
    let proposals = buffered::Config {
        public_key: me.clone(),
        peer_provider: peers,
        codec_config: params,
        deque_size: 4,
        priority: true,
        strategy: strategy.clone(),
        mailbox_size: MAILBOX,
    };
    let (spreader, proposed) = buffered::Engine::new(context.child("proposals"), proposals);
    let mut broadcast = spreader.start(channels.broadcast);
    let mut actor = actor.start(reporter, proposed, fetcher);
    let tip = if processed > header.height {
        let block = marshal.get_block(Height::new(processed)).await;
        block.expect("marshal holds the processed block").inner().header().clone()
    } else {
        header
    };

    // A vote or certificate of an epoch with no open lane comes out as a stray.
    let ((vs, vr), (cs, cr), (rs, rr)) = (channels.votes, channels.certificates, channels.resolver);
    let (router, votes, mut stray_votes) =
        Muxer::builder(context.child("split_votes"), vs, vr).with_backup().build();
    router.start();
    let (router, certificates, mut stray_certificates) =
        Muxer::builder(context.child("split_certificates"), cs, cr).with_backup().build();
    router.start();
    let (router, resolver) = Muxer::new(context.child("split_resolver"), rs, rr);
    router.start();

    // A key that the rule on restarts erases is erased before the form reads the keys. Settle runs later.
    forget_if_lost(&context, &mut keys, &partition, epoch(params.length, tip.height + 1)).await;
    let ledger = Ledger::new();
    ledger.finalize(&params, tip.height, Digest48(tip.digest()), &state, false);
    let store = Store::new(marshal.clone());
    form.attach(Arc::new(store.clone()));
    let origin = previous.as_ref().map_or(Bytes::new(), |previous| previous.payload.clone());
    let resumed = form.resume(&tip, &state, &origin, &|key| keys.service::<B>(key));
    resumed.await;
    let app = App::new(form.clone(), params, config.payload, ledger.clone());
    let parents =
        params.labelled.then(|| Parents::new(context.child("parents"), app.clone(), marshal.clone()));
    let application = Inline::new(context.child("application"), app, marshal.clone(), epocher);
    let (gossip, mut incoming) = gossip;
    let mut node = Node {
        party: Party::verifier(current),
        context,
        me,
        params,
        genesis: launch,
        form,
        blocker,
        directory,
        observer: config.observer,
        strategy,
        partition,
        bootstrap: config.bootstrap,
        attest_every: config.attest_every,
        timeout: config.timeout,
        cache,
        keys,
        counter,
        snapshots,
        turns: Some(turns),
        ledger,
        verifiers,
        marshal,
        store,
        application,
        parents,
        split: Split { votes, certificates, resolver, ahead: None },
        gossip,
        engine: None,
        waits: false,
        tip,
        state,
        previous,
        peers_at,
        secret: None,
        current: false,
        held: None,
        covered: VecDeque::new(),
        pending,
        recent: BTreeMap::new(),
        early: HashMap::new(),
        mine: Vec::new(),
        asked: 0,
        served: HashMap::new(),
        dead: false,
        retires: false,
    };
    if node.pending.is_none() {
        node.take_place().await;
        node.enter().await;
    }

    let mut stopped = node.context.stopped();
    let mut deadline = node.context.current() + tick;
    let mut seen = node.tip.height;
    while !node.dead {
        let engine = &mut node.engine;
        select! {
            _ = &mut stopped => break,
            _ = &mut actor => break,
            _ = &mut broadcast => break,
            _ = async {
                match engine {
                    Some(engine) => engine.await,
                    None => futures::future::pending().await,
                }
            } => break,
            request = requests.recv() => {
                let Some(request) = request else { break };
                node.on_request(request).await;
            },
            _ = node.context.sleep_until(deadline) => {
                node.on_tick(seen == node.tip.height).await;
                seen = node.tip.height;
                deadline = node.context.current() + tick;
            },
            received = incoming.recv() => {
                let Ok((from, bytes)) = received else { break };
                node.on_message(from, bytes).await;
            },
            stray = stray_votes.recv() => {
                let Some((at, (from, _))) = stray else { break };
                node.on_stray(at, from);
            },
            stray = stray_certificates.recv() => {
                let Some((at, (from, _))) = stray else { break };
                node.on_stray(at, from);
            },
        }
    }
    if node.retires {
        drop(requests);
        let (setting, mut gossip) = ((&params, tick, &node.me), (node.gossip, incoming));
        retire::<_, _, B, _, _>(
            &node.context,
            setting,
            (&node.state.term, &node.bootstrap),
            &mut node.keys,
            &mut gossip,
        )
        .await;
    }
}

impl<E, P, B, F, X, T, V, C, N> Node<E, P, B, F, X, T, V, C, N>
where
    E: Runtime,
    P: PublicKey,
    B: Backend,
    F: Form<P, B>,
    X: Blocker<PublicKey = P>,
    T: Strategy,
    V: Sender<PublicKey = P>,
    C: Sender<PublicKey = P>,
    N: Sender<PublicKey = P>,
{
    /// The epoch of the next height.
    fn epoch(&self) -> u64 {
        epoch(self.params.length, self.tip.height + 1)
    }

    fn send(&mut self, to: Recipients<P>, message: &Message<P>) {
        self.gossip.send(to, message.encode(), false);
    }

    fn draw(&mut self) -> Coins {
        let mut coins = Coins::default();
        self.context.fill_bytes(&mut coins.vote[..]);
        self.context.fill_bytes(&mut coins.service[..]);
        self.keys.coins(coins, &self.tip.digest())
    }

    async fn save(&mut self) {
        let (header, state, previous) = (self.tip.clone(), self.state.clone(), self.previous.clone());
        let (peers_at, dead, retires) = (self.peers_at, self.dead, self.retires);
        let snapshot = Snapshot { genesis: self.genesis, header, state, previous, peers_at, dead, retires };
        if self.peers_at == self.tip.height {
            track(&mut *self.directory, &self.params, &snapshot, &self.bootstrap);
        }
        self.snapshots.put(snapshot).await;
    }

    /// Brings the stored keys to the term in office, as far as `Keys::settle` does, erases the old signing
    /// key in memory, and takes the place that the term gives this node.
    async fn take_place(&mut self) {
        let at = self.epoch();
        forget_if_lost(&self.context, &mut self.keys, &self.partition, at).await;
        let term = self.state.term.clone();
        self.current = self.keys.settle::<B>(term.members.get_value(&self.me), &term.origin, true).await;
        if let Some(old) = self.secret.take() {
            old.erase();
        }
        let running = self.keys.get(Slot::Running).filter(|_| self.current);
        self.secret = running.map(|seed| VoteSecret::from_seed(&seed.vote));
        let voters = self.party.voters().clone();
        let signer = self.secret.clone().and_then(|secret| Party::signer(voters.clone(), &self.me, secret));
        self.party = signer
            .or_else(|| Party::member(voters.clone(), &self.me))
            .unwrap_or_else(|| Party::verifier(voters));
        self.observer.entered(self.party.clone(), &term.origin, &self.tip);
    }

    /// Raises the counters that tie the record of votes to the keys.
    async fn count(&mut self) {
        let next = self.keys.count() + 1;
        self.counter.set(next).await;
        let at = self.epoch();
        let voted = self.secret.is_some() && has_votes(&self.context, &self.partition, at).await;
        self.keys.set_count(next, voted.then_some(at)).await;
    }

    /// Starts the engine of the epoch of the next height.
    async fn enter(&mut self) {
        let at = self.epoch();
        let term = self.state.term.clone();
        let origin = if at == term.first_epoch {
            Digest48(term.domain)
        } else {
            let last = Height::new(at * self.params.length - 1);
            self.marshal.get_info(last).await.expect("marshal holds the last block of the epoch before").1
        };
        let epoch = Epoch::new(at);
        self.observer.starts(at, term.members.keys());
        self.verifiers.insert(epoch, self.form.stored(epoch, Party::verifier(self.party.voters().clone())));
        self.waits = !self.form.ready(epoch);
        if self.waits {
            return;
        }
        // An empty first file lets the keys note the epoch before the first vote, so a loss of the record shows.
        if self.secret.is_some() && !has_votes(&self.context, &self.partition, at).await {
            let first = self.context.open(&journal(&self.partition, at, true), &0u64.to_be_bytes()).await;
            first.expect("the record of votes opens");
        }
        self.count().await;
        let (votes, certificates, resolver) = self.split.take(at).await;
        let (t, (fetch_timeout, fetch_retry_delay)) = (self.timeout, fetching(self.timeout));
        let below = Reporters::from((self.store.clone(), self.application.clone()));
        let config = simplex::Config {
            epoch,
            floor: Floor::Genesis(origin),
            partition: journal(&self.partition, at, self.secret.is_some()),
            scheme: self.form.scheme(epoch, self.party.clone()),
            elector: self.form.elector(epoch),
            automaton: self.application.clone(),
            relay: self.application.clone(),
            reporter: Reporters::<Parents<E, P, B, F>, _>::from((self.parents.clone(), below)),
            blocker: self.blocker.clone(),
            strategy: self.strategy.clone(),
            leader_timeout: t,
            certification_timeout: t * 2,
            timeout_retry: t,
            skip: SkipPolicy::Enabled { timeout: t * 5, budget: SkipBudget::Participants },
            fetch_timeout,
            fetch_retry_delay,
            forward: ForwardPolicy::SilentVoters,
            track_historical_votes: false,
            view_retention: KEPT,
            mailbox_size: MAILBOX,
            page_cache: self.cache.clone(),
            write_buffer: BUFFER,
            replay_buffer: BUFFER,
        };
        let context = self.context.child("voting").with_attribute("epoch", at);
        self.engine = Some(simplex::Engine::new(context, config).start(votes, certificates, resolver));
        info!(epoch = at, signs = self.secret.is_some(), "the node enters an epoch");
        // The stored state keeps a restart out of ended epochs, so the record of their votes can go.
        if let Some(old) = at.checked_sub(2) {
            for signs in [true, false] {
                let _ = self.context.remove(&journal(&self.partition, old, signs), None).await;
            }
        }
        self.duties(false).await;
    }

    async fn leave(&mut self) {
        self.waits = false;
        if let Some(engine) = self.engine.take() {
            engine.abort();
            let _ = engine.await;
        }
        if let Some(parents) = &mut self.parents {
            parents.leave().await;
        }
    }

    /// Stops the node, and keeps it from starting again on these stores. It settles its keys on the attested turn
    /// that ends the term, now or once a peer shows it, and the form ends its secrets before that.
    async fn halt(&mut self, turn: Option<&Turn<P>>) {
        self.leave().await;
        self.observer.left();
        if let Some(secret) = self.secret.take() {
            secret.erase();
        }
        // After a crash below, a node that waits on a turn waits again, and meets a rival of this height or above again.
        // Any other node must find the mark, which makes it ask for the turn.
        (self.dead, self.retires) = (true, true);
        if turn.is_none() || self.pending.is_none() {
            self.save().await;
        }
        self.form.halts().await;
        if let Some(turn) = turn {
            self.keys.settle::<B>(turn.members.get_value(&self.me), &turn.header, false).await;
            self.retires = false;
            self.save().await;
        }
    }

    /// Whether a finalization of the running epoch stands on the next block, or on a block above it by parent digests,
    /// or none if no finalization is held yet. So the node also leaves an epoch only on one that it can serve.
    async fn fits(&mut self, mut at: u64, mut top: Digest48) -> Option<bool> {
        if let Some(due) = self.covered.pop_front() {
            return Some(due == top);
        }
        let (end, mut covered) = ((self.epoch() + 1) * self.params.length - 1, VecDeque::new());
        loop {
            if let Some(held) = self.marshal.get_finalization(Height::new(at)).await {
                self.covered = covered;
                return Some(
                    held.proposal.round.epoch().get() == self.epoch() && held.proposal.payload == top,
                );
            }
            at += 1;
            let above = if at > end { None } else { self.marshal.get_block(Height::new(at)).await }?;
            if above.inner().header().parent != top.0 {
                return Some(false);
            }
            top = above.digest();
            covered.push_back(top);
        }
    }

    /// Takes the next final block.
    async fn on_final(&mut self, block: Digested<Block<P>>, acknowledgement: Exact) {
        let (inner, digest) = (block.inner(), block.digest());
        let header = inner.header();
        if header.height <= self.tip.height {
            return acknowledgement.acknowledge();
        }
        if self.pending.is_some() {
            self.held = Some((block, acknowledgement));
            return;
        }
        let next = self
            .ledger
            .state(&digest)
            .filter(|_| header.parent == self.tip.digest())
            .or_else(|| {
                let (items, named) = (inner.items(), inner.named());
                self.state.step(&self.params, &self.tip, header, items, named, inner.extras())
            })
            .filter(|next| passes(&self.form, &block, next));
        let Some(next) = next else {
            error!(
                height = header.height,
                "a final block breaks the rules, so more than f members are corrupt"
            );
            self.halt(None).await;
            return;
        };
        let (turn, last) = (header.is_turn(), is_last(self.params.length, header.height));
        let Some(fits) = self.fits(header.height, digest).await else {
            self.hint(self.known());
            self.held = Some((block, acknowledgement));
            return;
        };
        if !fits {
            error!(height = header.height, "no finalization of its epoch fits a final block");
            self.halt(None).await;
            return;
        }
        let taken = self.form.finalized(&block, &next, &|key| self.keys.service::<B>(key));
        taken.await;
        let attests = turn || (self.attest_every > 0 && header.height % self.attest_every == 0);
        let body = vote::attestation(header.height, &digest);
        let own = if attests { self.party.sign(&body) } else { None };
        let ended = std::mem::replace(&mut self.state, next);
        self.tip = header.clone();
        self.observer.finalized(header);
        self.ledger.finalize(&self.params, header.height, digest, &self.state, turn);
        if ended.change.as_ref().map(|r| r.digest) != self.state.change.as_ref().map(|r| r.digest) {
            self.ledger.drop_marks();
            self.peers_at = header.height;
        }

        let mut gather = attests.then(|| Gather::new(header, self.party.voters().clone()));
        if turn {
            // The signing key ends here, and its seed when the node passes the turn, unless it is carried.
            self.leave().await;
            self.observer.left();
            self.peers_at = header.height;
            self.previous = Some(Previous {
                domain: ended.term.domain,
                members: ended.term.members.clone(),
                attestation: own.as_ref().map(|(_, signature)| signature.clone()),
                floor: Bytes::new(),
                payload: Bytes::new(),
            });
            self.save().await;
            self.count().await;
            if let Some(secret) = self.secret.take() {
                secret.erase();
            }
            self.party = Party::verifier(voters(self.state.term.domain, &self.state.term.members));
            self.mine.clear();
            self.recent.clear();
            info!(height = header.height, members = self.state.term.members.len(), "turn");
        } else if last || !inner.items().is_empty() {
            self.save().await;
        }
        if let Some(gather) = &mut gather {
            if let Some((index, signature)) = own {
                let message = Message::Attest(gather.attestation(index.get(), signature.clone()));
                self.send(Recipients::All, &message);
                gather.signatures.insert(index.get(), signature);
            }
            for (from, waiting) in &mut self.early {
                if !gather.add_early(waiting) {
                    commonware_p2p::block!(self.blocker, from.clone(), "invalid attestation");
                }
            }
            self.early.retain(|_, waiting| !waiting.is_empty());
        }
        if turn {
            self.pending = gather;
            self.try_pass().await;
            return acknowledgement.acknowledge();
        }
        if let Some(gather) = gather {
            self.recent.insert(header.height, gather);
            while self.recent.len() > RECENT {
                self.recent.pop_first();
            }
        }
        if last {
            self.leave().await;
            self.enter().await;
        } else if !inner.items().is_empty() {
            self.duties(false).await;
        }
        acknowledgement.acknowledge();
    }

    /// Passes the pending turn if a quorum has attested it.
    async fn try_pass(&mut self) {
        let Some(pending) = &self.pending else { return };
        let Some(attestations) = pending.list(quorum(pending.party.voters().committee().size())) else {
            return;
        };
        let members = self.state.term.members.clone();
        self.pass(Turn { header: pending.header.clone(), attestations, members }).await;
    }

    async fn pass(&mut self, turn: Turn<P>) {
        let turns = self.turns.take().expect("no write was cut short");
        let key = Digest48(self.state.term.domain);
        self.turns = Some(turns.put_sync(turn.header.height, key, &turn).await.expect("the turn is stored"));
        self.pending = None;
        self.take_place().await;
        self.enter().await;
    }

    /// The post of the key that `coins` give.
    fn post(&self, index: Participant, coins: &Coins) -> Option<Item<P>> {
        let (term, key) = (&self.state.term, public::<B>(&coins.vote));
        let extra = self.form.extra(&coins.service);
        let body = [&vote::post(key.bytes()), &extra[..]].concat();
        let own = self.params.owned().then(|| {
            let places = voters(term.domain, &term.members.map_values(|_, _| key.clone()));
            Party::signer(places, &self.me, VoteSecret::<B>::from_seed(&coins.vote))?.sign(&body)
        });
        let own = own.flatten().map(|(_, own)| own);
        let (_, signature) = self.party.sign(&body)?;
        Some(Item::Post { index: index.get(), key, extra, signature, own })
    }

    /// Makes the post and the ready mark that the state asks of this node, and sends what is new, or
    /// all that waits if `again` is set.
    async fn duties(&mut self, again: bool) {
        if self.pending.is_some() || !self.current {
            return;
        }
        let (state, params) = (self.state.clone(), self.params);
        let change = state.change.as_ref();
        self.mine.retain(|(scope, item)| stays(&params, &state, scope, item));
        let waiting = self.mine.len();
        let has = |mine: &[(Digest, Item<P>)], post: bool| {
            mine.iter().any(|(_, item)| {
                matches!((item, post), (Item::Post { .. }, true) | (Item::Ready { .. }, false))
            })
        };

        // A next key is drawn only when a turn is near, so that it is exposed for a short time.
        let party = self.party.me().and_then(|me| me.signer());
        if let Some(index) = party.filter(|_| near(&params, &state, self.epoch())) {
            let (domain, drawn) = (state.term.domain, self.keys.next(&state.term.domain));
            if let Some(posted) = &state.posts[usize::from(index)] {
                if drawn.is_none_or(|seed| public::<B>(&seed.vote) != *posted) {
                    warn!("a key that this node did not draw is posted for it");
                }
            } else if !has(&self.mine, true) {
                // One key serves the term, also if its post is barred: a later block may still take it.
                let coins = match drawn {
                    Some(coins) => coins,
                    None => {
                        let coins = self.draw();
                        self.keys.draw(&coins, &domain).await;
                        coins
                    }
                };
                self.mine.extend(self.post(index, &coins).map(|item| (domain, item)));
            }
        }

        if let Some(recorded) = change
            && !has(&self.mine, false)
            && let Some(position) = unmarked(&state, &self.me)
            && let Some(Some(listed)) = recorded.change.names.value(position)
            && let Some(seed) = self.keys.get(Slot::Offered)
        {
            // The places of the change stand for indices. Only this node's own place is used.
            let places = recorded.change.names.map_values(|_, key| key.as_ref().unwrap_or(listed).clone());
            let signer = Party::signer(
                voters(state.term.domain, &places),
                &self.me,
                VoteSecret::<B>::from_seed(&seed.vote),
            );
            let extra = self.form.extra(&seed.service);
            let body = [&vote::ready(&recorded.digest), &extra[..]].concat();
            if let Some((position, signature)) = signer.and_then(|signer| signer.sign(&body)) {
                self.keys.mark().await;
                let mark = Item::Ready { position: position.get(), extra, signature };
                self.mine.push((recorded.scope(&state.term.domain), mark));
            }
        }

        let due = self.mine.clone().into_iter().skip(if again { 0 } else { waiting });
        for (scope, item) in due.filter(|(_, item)| open(&params, &state, item)) {
            if !self.ledger.holds(&item) {
                self.ledger.offer(item.clone());
            }
            self.send(Recipients::All, &Message::Item(scope, item));
        }
    }

    /// The peers that may hold what the node lacks.
    fn known(&self) -> Vec<P> {
        let mut known: Vec<P> = self.state.term.members.iter().cloned().collect();
        known.extend(self.previous.iter().flat_map(|previous| previous.members.iter().cloned()));
        known.extend(self.bootstrap.iter().cloned());
        known.sort();
        known.dedup();
        known.retain(|peer| *peer != self.me);
        known
    }

    /// Asks `peers` for the finalization of the running epoch's last height.
    fn hint(&self, peers: Vec<P>) {
        if self.pending.is_none()
            && let Ok(peers) = NonEmptyVec::try_from(peers)
        {
            let last = (self.epoch() + 1) * self.params.length - 1;
            self.marshal.hint_finalized(Height::new(last), peers);
        }
    }

    /// A peer that speaks in a later epoch has seen the running one end.
    fn on_stray(&self, at: u64, from: P) {
        if at > self.epoch() {
            self.hint(vec![from]);
        }
    }

    async fn on_tick(&mut self, stalled: bool) {
        if let Some((block, acknowledgement)) = self.held.take() {
            self.on_final(block, acknowledgement).await;
        }
        if self.waits && self.pending.is_none() {
            self.enter().await;
        }
        if self.keys.get(Slot::Running).is_some() {
            self.count().await;
        }
        self.served.clear();
        self.duties(true).await;
        // Cheaters can feed a node that lags one block in each interval, so it asks also while blocks come.
        let known = self.known();
        self.hint(known.clone());
        if !stalled {
            return;
        }
        let origin = self.state.term.origin.height;
        let mut above = origin;
        if let Some(pending) = &self.pending {
            above = origin - 1;
            let previous = self.previous.as_ref().expect("a turn ends a term");
            if let (Some(index), Some(own)) = (previous.members.position(&self.me), &previous.attestation) {
                let message = Message::Attest(pending.attestation(index as u32, own.clone()));
                self.send(Recipients::All, &message);
            }
        }
        if !known.is_empty() {
            self.asked = (self.asked + 1) % known.len();
            self.send(Recipients::One(known[self.asked].clone()), &Message::Want(above, false));
        }
    }

    async fn on_message(&mut self, from: P, bytes: IoBuf) {
        // An item of another scope is dropped before it is decoded.
        if wire::scope(bytes.as_ref()).is_some_and(|scope| !in_scope(&self.state, scope)) {
            return;
        }
        let Ok(message) = Message::decode_cfg(bytes, &self.params) else {
            commonware_p2p::block!(self.blocker, from, "malformed message");
            return;
        };
        let valid = match message {
            Message::Item(scope, item) => self.on_item(&from, scope, item),
            Message::Attest(attestation) => self.on_attestation(&from, attestation).await,
            Message::Want(above, floor) => {
                self.on_want(&from, above, floor).await;
                true
            }
            Message::Turn(turn, ..) => self.on_turn(&from, turn).await,
            Message::Nothing(_) => true,
        };
        if !valid {
            commonware_p2p::block!(self.blocker, from, "invalid signature");
        }
    }

    /// Pools an item. Posts and marks count only from their signer, so each peer fills one place.
    fn on_item(&mut self, from: &P, scope: Digest, item: Item<P>) -> bool {
        if !fits(&self.state, from, &scope, &item)
            || self.pending.is_some()
            || !open(&self.params, &self.state, &item)
            || self.ledger.holds(&item)
        {
            return true;
        }
        let valid = formed(&self.form, &item) && self.state.clone().apply(&self.params, &item);
        if valid {
            self.ledger.offer(item);
        }
        valid
    }

    async fn on_attestation(&mut self, from: &P, new: Attestation) -> bool {
        if let Some(pending) = self.pending.as_mut().filter(|pending| pending.header.height == new.height) {
            let valid = pending.add(new);
            self.try_pass().await;
            return valid;
        }
        if let Some(gather) = self.recent.get_mut(&new.height) {
            return gather.add(new);
        }
        if new.height > self.tip.height && self.state.term.members.get(new.index as usize) == Some(from) {
            if new.height >= (self.epoch() + 1) * self.params.length - 1 {
                self.hint(vec![from.clone()]);
            }
            keep_early(self.early.entry(from.clone()).or_default(), new);
        }
        true
    }

    async fn turn_above(&mut self, height: u64) -> Option<Turn<P>> {
        let turns = self.turns.as_ref().expect("no write was cut short");
        let from = height.checked_add(1)?;
        let (start, _) = turns.ranges_from(from).next()?;
        turns.get(Identifier::Index(start.max(from))).await.expect("the archive reads")
    }

    async fn on_want(&mut self, from: &P, above: u64, floor: bool) {
        let served = self.served.entry(from.clone()).or_default();
        *served += 1;
        if *served > SERVED {
            return;
        }
        let to = || Recipients::One(from.clone());
        if let Some(turn) = self.turn_above(above).await {
            let (mut finalization, mut block) = (Bytes::new(), Bytes::new());
            if floor && let Some(held) = self.marshal.get_finalization(Height::new(turn.header.height)).await
            {
                finalization = held.encode();
                let stored = self.marshal.get_block(Height::new(turn.header.height)).await;
                block = stored.map_or(block, |stored| stored.inner().encode());
            }
            self.send(to(), &Message::Turn(turn, finalization, block));
            return;
        }
        if let Some(pending) = self.pending.as_ref().filter(|pending| pending.header.height > above) {
            let held: Vec<_> = pending
                .signatures
                .iter()
                .map(|(i, s)| Message::Attest(pending.attestation(*i, s.clone())))
                .collect();
            for message in &held {
                self.send(to(), message);
            }
        }
        // The member whose attestation is missing may be on a walk, which only this word ends.
        self.send(to(), &Message::Nothing(above));
    }

    /// Takes an attested turn that ends the term which this node is in, or is leaving.
    async fn on_turn(&mut self, from: &P, turn: Turn<P>) -> bool {
        let party = self.pending.as_ref().map_or(&self.party, |pending| &pending.party);
        if turn.header.domain != *party.voters().domain() {
            return true;
        }
        let digest = turn.header.digest();
        let body = vote::attestation(turn.header.height, &digest);
        let q = quorum(party.voters().committee().size());
        if Term::opened(&self.params, &turn.header, turn.members.clone()).is_none()
            || !party.check(&body, q, &turn.attestations, &self.strategy)
        {
            return false;
        }
        let pending = self.pending.as_ref().map(|pending| &pending.digest);
        match course(pending, self.tip.height, turn.header.height, &digest) {
            Course::Pass => self.pass(turn).await,
            Course::Fetch => self.hint(vec![from.clone()]),
            Course::Halt => {
                error!(height = turn.header.height, "a quorum attests a turn that this node's chain lacks");
                self.halt(Some(&turn)).await;
            }
        }
        true
    }

    async fn on_offer(&mut self) -> Option<VoteKey> {
        let listed = self.state.change.as_ref().and_then(|r| r.change.names.get_value(&self.me)?.as_ref());
        if self.keys.keeps_offer::<B>(listed, self.state.term.members.get_value(&self.me)) {
            return None;
        }
        let seed = self.draw();
        self.keys.offer(&seed).await;
        Some(public::<B>(&seed.vote))
    }

    fn on_approve(&self, change: &Change<P>) -> Option<Approval> {
        let own = change.names.get_value(&self.me).and_then(Option::as_ref);
        if self.pending.is_some()
            || !self.state.approves(&self.params, self.tip.height, change)
            || !self.keys.offers::<B>(own)
        {
            return None;
        }
        let (index, signature) = self.party.sign(&vote::change(&change.digest()))?;
        Some(Approval { domain: self.state.term.domain, index: index.get(), signature })
    }

    fn on_submit(&mut self, change: Change<P>, approvals: Vec<Approval>) -> bool {
        let domain = self.state.term.domain;
        let signatures = approvals
            .into_iter()
            .filter(|approval| approval.domain == domain)
            .map(|approval| (Participant::new(approval.index), approval.signature));
        let q = quorum(self.state.term.members.len());
        let Ok(approvals) = self.party.voters().assemble(q, signatures) else { return false };
        let item = Item::Change { change, approvals };
        if self.pending.is_some() || !self.state.clone().apply(&self.params, &item) {
            return false;
        }
        self.mine.retain(|(_, held)| !matches!(held, Item::Change { .. }));
        self.mine.push((domain, item.clone()));
        self.send(Recipients::All, &Message::Item(domain, item.clone()));
        if !self.ledger.holds(&item) {
            self.ledger.offer(item);
        }
        true
    }

    async fn on_request(&mut self, request: Request<P>) {
        match request {
            Request::Final(block, acknowledgement) => {
                debug!(height = block.inner().header().height, digest = %block.digest(), "final");
                self.on_final(block, acknowledgement).await;
            }
            Request::Status(reply) => {
                let _ = reply.send(Status {
                    genesis: self.genesis,
                    tip: self.tip.clone(),
                    origin: self.state.term.origin.clone(),
                    members: self.state.term.members.clone(),
                    entered: self.pending.is_none(),
                    signer: self.party.me().is_some_and(|me| me.signer().is_some()),
                });
            }
            Request::Offer(reply) => {
                let _ = reply.send(self.on_offer().await);
            }
            Request::Approve(change, reply) => {
                let _ = reply.send(self.on_approve(&change));
            }
            Request::Submit(change, approvals, reply) => {
                let _ = reply.send(self.on_submit(change, approvals));
            }
            Request::Block(height, reply) => {
                let _ = reply.send(self.marshal.get_block(Height::new(height)).await);
            }
            Request::Turn(above, reply) => {
                let _ = reply.send(self.turn_above(above).await);
            }
            Request::Finalized(reply) => {
                let held = self.marshal.get_finalization(Height::new(self.tip.height)).await;
                let held = held.filter(|held| held.proposal.payload.0 == self.tip.digest());
                let _ = reply.send(held.and_then(|held| {
                    Some(Finalized {
                        header: self.tip.clone(),
                        view: held.proposal.round.view().get(),
                        parent: held.proposal.parent.get(),
                        list: F::list(&held.certificate)?,
                    })
                }));
            }
            Request::Attested(count, reply) => {
                let newest =
                    self.recent.values().rev().find_map(|g| Some((g.header.clone(), g.list(count)?)));
                let _ = reply.send(newest);
            }
        }
    }
}

#[cfg(test)]
#[path = "../tests/parents/mod.rs"]
mod parents;
