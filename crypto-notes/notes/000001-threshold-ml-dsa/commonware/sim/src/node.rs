//! One validator: the published network stack, block broadcast, marshal and Simplex.
use crate::{
    block::{App, Block},
    charged::{Inline, Metered},
    context::Context,
    cpu::RELAY,
    fabric::address,
    probe::{Bars, Counted, Desk, Finals, Observer, OnFinal, Only, Or, Probe, Views, count},
};
use chain_locked::{Deliver, Inbox, Trim};
use chain_relay::{Place, Settings};
use commonware_broadcast::buffered;
use commonware_codec::CodecShared;
use commonware_consensus::{
    Reporters,
    marshal::{
        self,
        core::Actor as Marshal,
        resolver::p2p as backfill,
        standard::{self, Standard},
    },
    simplex::{self, Engine, Floor, ForwardPolicy, SkipBudget, SkipPolicy, elector, scheme::Scheme},
    types::{Epoch, FixedEpocher, ViewDelta},
};
use commonware_cryptography::{
    Digest, Digested, Digestible, Hasher, PublicKey, Sha256,
    certificate::{ConstantProvider, Verifier},
};
use commonware_p2p::{
    Address, AddressableManager, CheckedSender, LimitedSender, Recipients, authenticated::lookup,
};
use commonware_runtime::{Clock, Quota, Supervisor, buffer::paged::CacheRef};
use commonware_storage::{archive::prunable, translator::TwoCap};
use commonware_stream::Upgrader;
use commonware_utils::{NZDuration, NZU16, NZU32, NZU64, NZUsize, ordered::Map};
use std::{
    future::Future,
    marker::PhantomData,
    num::{NonZeroU32, NonZeroU64, NonZeroUsize},
    sync::{Arc, OnceLock, atomic::AtomicBool},
    time::Duration,
};

/// The names of the channels, in the order of their numbers.
pub const CHANNEL_NAMES: [&str; 6] = ["votes", "certificates", "resolver", "backfill", "blocks", "service"];
/// The messages that a channel admits at once from one peer. The network sets aside one burst for each peer
/// and channel, so a short burst lets many validators fit.
pub const BURST: NonZeroU32 = NZU32!(16);
const IDLE_CHANNEL: u64 = 99;
const MAILBOX: NonZeroUsize = NZUsize!(1024);
/// The size of each buffer for writes and replay.
const BUFFER: NonZeroUsize = NZUsize!(64 * 1024);
const SECTION: NonZeroU64 = NZU64!(10);
const RETENTION: ViewDelta = ViewDelta::new(10);
const FETCH: Duration = Duration::from_secs(2);
const FETCH_AGAIN: Duration = Duration::from_millis(100);

/// The timers of consensus. The defaults are those of Commonware's example with resharing.
#[derive(Clone, Copy, Debug)]
pub struct Timers {
    /// How long a validator waits for a proposal.
    pub leader: Duration,
    /// How long it waits for a certified block.
    pub certification: Duration,
    /// The time between repeats of a vote to skip a view.
    pub retry: Duration,
    /// After this long a silent leader is skipped with no wait.
    pub skip: Duration,
}

impl Default for Timers {
    fn default() -> Self {
        let ms = Duration::from_millis;
        Self { leader: ms(1000), certification: ms(2000), retry: ms(500), skip: ms(5000) }
    }
}

/// The two ends of a channel whose bytes are counted.
pub type Channel<P> = (Counted<lookup::Sender<P, Context>, P>, Counted<lookup::Receiver<P>, P>);

/// What a service beside consensus is given.
pub struct Beside<P: PublicKey> {
    /// A context under the validator's.
    pub context: Context,
    /// A channel of its own.
    pub channel: Channel<P>,
    /// The set of peers.
    pub peers: lookup::Oracle<P>,
    /// The validator's blocker.
    pub blocker: Bars<lookup::Oracle<P>>,
    /// The record, in which the service notes each height that it has served.
    pub probe: Arc<Probe>,
    /// Whether the measured span has opened.
    pub open: Arc<AtomicBool>,
}

/// A service beside consensus.
pub struct Service<P: PublicKey, D> {
    /// The greatest size of its messages.
    pub most: usize,
    /// The messages that its channel admits at once from one peer.
    pub burst: NonZeroU32,
    /// Whether its result for a height also serves all lower heights.
    pub covers: bool,
    /// Starts it, and gives the call that tells it of each final block.
    pub start: Box<dyn FnOnce(Beside<P>) -> OnFinal<D> + Send>,
}

/// The keys of a validator, and what it runs beside consensus.
pub struct Member<S: Verifier, H: Hasher, U> {
    /// The certificate scheme with the validator's key.
    pub scheme: S,
    /// The handshake with its identity.
    pub handshake: U,
    /// Its service.
    pub service: Option<Service<S::PublicKey, H::Digest>>,
    /// The certificates that the scheme hands to the engine, if its votes have two forms.
    pub inbox: Option<Inbox>,
}

/// What a validator is made of.
pub struct Setup<S: Scheme<H::Digest>, H: Hasher, L, U> {
    /// Its keys and service.
    pub member: Member<S, H, U>,
    /// The choice of leaders.
    pub elector: L,
    /// The layout of certificates and the settings of the relay, if it runs.
    pub relay: Option<(crate::forms::Cut, Settings)>,
    /// Whether the measured span has opened, for a service.
    pub open: Arc<AtomicBool>,
    /// The size of a block's payload.
    pub payload: usize,
    /// The timers.
    pub timers: Timers,
    /// How many final blocks the validator keeps.
    pub keep: u64,
    /// The record of what it does.
    pub probe: Arc<Probe>,
    /// The peers to which it shows each message, if it is corrupt.
    pub only: Option<Only<S::PublicKey>>,
    /// A call on each certificate that it learns.
    pub observer: Option<Observer<S>>,
}

/// Opens the archive of final values under this name.
async fn shelf<D: Digest, V: CodecShared>(
    context: &Context,
    name: &'static str,
    cache: &CacheRef,
    codec_config: V::Cfg,
) -> prunable::Archive<TwoCap, Context, D, V> {
    let [metadata_partition, key_partition, value_partition] =
        ["marks", "keys", "values"].map(|part| format!("{name}_{part}"));
    let layout = prunable::Config {
        metadata_partition,
        key_partition,
        value_partition,
        codec_config,
        translator: TwoCap,
        items_per_section: SECTION,
        compression: None,
        key_page_cache: cache.clone(),
        key_write_buffer: BUFFER,
        value_write_buffer: BUFFER,
        replay_buffer: BUFFER,
    };
    prunable::Archive::init(context.child(name), layout).await.expect("the store holds a sound archive")
}

/// Runs a validator until its task is aborted. Validator i of the scheme listens at address i. It starts
/// consensus once it is connected to the given number of peers and the gate has opened.
pub async fn run<S, H, L, U>(
    context: Context,
    setup: Setup<S, H, L, U>,
    peers: usize,
    gate: impl Future<Output = ()>,
) where
    H: Hasher,
    S: Scheme<H::Digest>,
    L: elector::Config<S>,
    U: Upgrader<PublicKey = S::PublicKey>,
{
    let Setup { member, elector, relay, open, payload, timers, keep, probe, only, observer } = setup;
    let Member { scheme, handshake, service, inbox } = member;
    let (me, fabric) = (handshake.public_key(), context.host().fabric.clone());
    let members = scheme.participants().clone();
    let n = members.len() as u32;
    let most = commonware_p2p::max_message_size(&[
        simplex::max_payload_size::<S, H::Digest>(n),
        marshal::max_payload_size::<Standard<Block<H, S::PublicKey>>, S>(n, &payload),
        service.as_ref().map_or(0, |service| service.most),
        relay.as_ref().map_or(0, |(cut, _)| cut.fill(members.len())),
    ]);
    let listen = address(context.host().index);
    let mut config =
        lookup::Config::local(handshake, b"chain-sim", listen, NZUsize!(members.len()), most, NZUsize!(128));
    config.dial_frequency = Duration::from_millis(20);
    config.tracked_peer_sets = NZUsize!(1);
    let (mut network, mut oracle) = lookup::Network::new(context.child("network"), config);
    let addresses = members.iter().enumerate().map(|(i, key)| (key.clone(), Address::Symmetric(address(i))));
    oracle.track(0, Map::from_iter_dedup(addresses));
    let rate = |burst| Quota::per_second(NZU32!(128)).allow_burst(burst);
    let bursts = [BURST, BURST, BURST, BURST, BURST, service.as_ref().map_or(BURST, |service| service.burst)];
    let others = members.iter().filter(|key| **key != me).cloned().collect();
    let desk = Arc::new(Desk {
        probe: probe.clone(),
        fabric: fabric.clone(),
        peers: others,
        live: OnceLock::new(),
        only,
    });
    let [votes, certificates, resolver, repair, blocks, channel] = [0, 1, 2, 3, 4, 5]
        .map(|channel| count(&desk, channel, network.register(channel, rate(bursts[channel as usize]))));
    let (mut idle, _) = network.register(IDLE_CHANNEL, rate(BURST));
    network.start();
    // Two peers that dial each other at once drop one connection, so a full count must last a while.
    let mut steady = 0;
    while steady < 50 && peers > 0 {
        let connected = idle.check(Recipients::All).map_or(0, |checked| checked.recipients().len());
        steady = if connected < peers { 0 } else { steady + 1 };
        context.sleep(Duration::from_millis(20)).await;
    }
    let _ = desk.live.set(idle.check(Recipients::All).map_or(Vec::new(), |checked| checked.recipients()));
    gate.await;

    let blocker = Bars(oracle.clone(), probe.clone());
    let service = service.map(|service| {
        let (context, peers) = (context.child("service"), oracle.clone());
        (service.start)(Beside {
            context,
            channel,
            peers,
            blocker: blocker.clone(),
            probe: probe.clone(),
            open,
        })
    });
    let (votes, certificates) = match relay {
        None => ((Or::A(votes.0), Or::A(votes.1)), (Or::A(certificates.0), Or::A(certificates.1))),
        Some((layout, settings)) => {
            let (me, blocker, members) = (me.clone(), blocker.clone(), members.clone());
            let committees = move |_| Some(members.clone());
            let config =
                chain_relay::Config { me, place: Place::Engine(0), committees, layout, blocker, settings };
            let start = chain_relay::start::<H::Digest, Metered<Sha256, RELAY>, _, _, _, _, _, _, _, _>;
            let relay = start(context.child("relay"), config, votes, certificates);
            (
                (Or::B(relay.votes.0), Or::B(relay.votes.1)),
                (Or::B(relay.certificates.0), Or::B(relay.certificates.1)),
            )
        }
    };
    let (votes, certificates) = match inbox {
        None => ((Or::A(votes.0), Or::A(votes.1)), (certificates.0, Or::A(certificates.1))),
        Some(inbox) => (
            (Or::B(Trim(votes.0)), Or::B(Trim(votes.1))),
            (certificates.0, Or::B(Deliver::new(certificates.1, me.clone(), inbox))),
        ),
    };

    let cache = CacheRef::new(NZU16!(4096), NZUsize!(128));

    let fetcher = backfill::init(
        context.child("repair"),
        backfill::Config {
            public_key: me.clone(),
            peer_provider: oracle.clone(),
            blocker: blocker.clone(),
            fetch_timeout: NZDuration!(FETCH),
            fetch_retry_delay: FETCH_AGAIN,
            mailbox_size: MAILBOX,
            priority_requests: false,
            priority_responses: false,
        },
        repair,
    );
    let (spread, buffer) = buffered::Engine::new(
        context.child("spread"),
        buffered::Config {
            public_key: me,
            peer_provider: oracle,
            codec_config: payload,
            deque_size: 4,
            mailbox_size: MAILBOX,
            priority: false,
            strategy: Inline,
        },
    );
    spread.start(blocks);

    let proofs = shelf(&context, "proofs", &cache, S::certificate_codec_config_unbounded()).await;
    let chain = shelf(&context, "chain", &cache, payload).await;
    let genesis = Block::<H, _>::genesis(members[0].clone());
    let genesis = Digested::compute(genesis, &Inline).await;
    let (root, epocher) = (genesis.digest(), FixedEpocher::new(NonZeroU64::MAX));
    let (marshal, mailbox, _) = Marshal::<_, Standard<Block<H, S::PublicKey>>, _, _, _, _, _>::init(
        context.child("marshal"),
        proofs,
        chain,
        marshal::Config {
            start: marshal::Start::Genesis(genesis),
            provider: ConstantProvider::new(scheme.clone()),
            epocher: epocher.clone(),
            block_codec_config: payload,
            partition_prefix: "marshal".into(),
            prunable_items_per_section: SECTION,
            view_retention: RETENTION,
            max_repair: NZUsize!(10),
            max_pending_acks: NZUsize!(1),
            mailbox_size: MAILBOX,
            page_cache: cache.clone(),
            key_write_buffer: BUFFER,
            value_write_buffer: BUFFER,
            replay_buffer: BUFFER,
            strategy: Inline,
        },
    )
    .await;
    let finals =
        Finals { probe: probe.clone(), fabric: fabric.clone(), marshal: mailbox.clone(), keep, service };

    // A validator tests each block in full before it votes to notarize.
    let app = App::new(payload, fabric.clone(), probe.clone());
    let app = standard::Inline::new(context.child("app"), app, mailbox, epocher);
    let views = Views { probe, fabric, observer, digest: PhantomData };
    let rules = simplex::Config {
        epoch: Epoch::zero(),
        floor: Floor::Genesis(root),
        scheme,
        elector,
        blocker,
        automaton: app.clone(),
        relay: app.clone(),
        reporter: Reporters::from((views, app)),
        leader_timeout: timers.leader,
        certification_timeout: timers.certification,
        timeout_retry: timers.retry,
        skip: SkipPolicy::Enabled { timeout: timers.skip, budget: SkipBudget::Participants },
        fetch_timeout: NZDuration!(FETCH),
        fetch_retry_delay: FETCH_AGAIN,
        forward: ForwardPolicy::Disabled,
        track_historical_votes: false,
        view_retention: RETENTION,
        partition: "simplex".into(),
        page_cache: cache,
        write_buffer: BUFFER,
        replay_buffer: BUFFER,
        mailbox_size: MAILBOX,
        strategy: Inline,
    };
    let engine = Engine::new(context.child("simplex").engine(), rules);
    marshal.start(finals, buffer, fetcher);
    let _ = engine.start(votes, certificates, resolver).await;
}
