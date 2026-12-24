//! The relay on Commonware's channels: one task, and the four channel ends that the engine takes.

use crate::{
    core::{Action, Counts, Peer, Relay, Settings},
    layout::Layout,
    wire,
};
use bytes::Bytes;
use commonware_actor::{Feedback, Unreliable};
use commonware_cryptography::{Digest, Hasher, PublicKey};
use commonware_macros::select;
use commonware_p2p::{Blocker, CheckedSender, LimitedSender, Message, Receiver, Recipients, Sender};
use commonware_runtime::{Clock, IoBuf, IoBufs, Spawner, reschedule};
use commonware_utils::{channel::mpsc, ordered::Set, sync::Mutex};
use rand_core::CryptoRng;
use std::{
    collections::BTreeMap,
    fmt,
    num::NonZeroUsize,
    sync::Arc,
    time::{Duration, SystemTime},
};

/// Epochs that a relay under a multiplexer serves at once.
const EPOCHS: usize = 3;
/// Peers outside the committee that an epoch serves.
const OBSERVERS: usize = 1024;
/// Messages that the task reads before it lets other tasks run.
const BURST: u32 = 16;

/// The validators of each epoch, in the order of the certificate scheme. Under a multiplexer it should answer
/// only for epochs whose engine has started or starts next.
pub trait Committees<P>: Send + 'static {
    fn committee(&self, epoch: u64) -> Option<Set<P>>;
}

impl<P, F: Fn(u64) -> Option<Set<P>> + Send + 'static> Committees<P> for F {
    fn committee(&self, epoch: u64) -> Option<Set<P>> {
        self(epoch)
    }
}

/// Where the relay stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// Right under the engine of one epoch.
    Engine(u64),
    /// Under multiplexers whose subchannel is the epoch.
    Multiplexer,
}

pub struct Config<P, L, C, B> {
    pub me: P,
    pub place: Place,
    pub committees: C,
    pub layout: L,
    /// The blocker that the engine is given.
    pub blocker: B,
    pub settings: Settings,
}

/// What the engine, or its multiplexers, take in place of the network's channels.
pub struct Channels<VS: Sender, VR: Receiver, CS: Sender> {
    pub votes: (TapOut<VS>, TapIn<VR>),
    pub certificates: (Outbox<CS>, Inbox<CS::PublicKey>),
    pub monitor: Monitor,
}

/// Reads the relay's counts, summed over epochs.
#[derive(Clone, Default)]
pub struct Monitor(Arc<Mutex<(Counts, usize)>>);

impl Monitor {
    pub fn counts(&self) -> Counts {
        self.0.lock().0
    }

    /// The most bytes that one epoch's relay held at a broadcast.
    pub fn stored(&self) -> usize {
        self.0.lock().1
    }
}

/// The vote channel's receiving end. It adds replays, and shows votes to the relay unless its queue is full.
#[derive(Debug)]
pub struct TapIn<R: Receiver> {
    inner: R,
    relay: mpsc::Sender<Message<R::PublicKey>>,
    replays: mpsc::Receiver<Message<R::PublicKey>>,
}

impl<R: Receiver> Receiver for TapIn<R> {
    type Error = R::Error;
    type PublicKey = R::PublicKey;

    async fn recv(&mut self) -> Result<Message<Self::PublicKey>, Self::Error> {
        select! {
            message = next(!self.replays.is_closed(), self.replays.recv()) => match message {
                Some(message) => Ok(message),
                None => self.inner.recv().await,
            },
            message = self.inner.recv() => {
                // A vote that the relay misses is not replayed, and the relay may have to ask a peer for it.
                message.inspect(|message| drop(self.relay.try_send(message.clone())))
            },
        }
    }

    fn capacity(&self) -> NonZeroUsize {
        self.inner.capacity()
    }
}

/// The sending end of the vote channel. It shows each vote to the relay, unless the relay's queue is full.
#[derive(Clone)]
pub struct TapOut<S: LimitedSender> {
    inner: S,
    me: S::PublicKey,
    relay: mpsc::Sender<Message<S::PublicKey>>,
}

impl<S: LimitedSender> LimitedSender for TapOut<S> {
    type PublicKey = S::PublicKey;
    type Checked<'a> = TapChecked<'a, S>;

    fn check(&mut self, recipients: Recipients<S::PublicKey>) -> Result<Self::Checked<'_>, SystemTime> {
        let inner = self.inner.check(recipients)?;
        Ok(TapChecked { inner, me: &self.me, relay: &self.relay })
    }
}

pub struct TapChecked<'a, S: LimitedSender + 'a> {
    inner: S::Checked<'a>,
    me: &'a S::PublicKey,
    relay: &'a mpsc::Sender<Message<S::PublicKey>>,
}

impl<'a, S: LimitedSender> CheckedSender for TapChecked<'a, S> {
    type PublicKey = S::PublicKey;

    fn recipients(&self) -> Vec<S::PublicKey> {
        self.inner.recipients()
    }

    fn send(self, message: impl Into<IoBufs> + Send, priority: bool) -> Unreliable<Feedback> {
        let message = message.into().coalesce();
        let _ = self.relay.try_send((self.me.clone(), message.clone()));
        self.inner.send(message, priority)
    }
}

/// The sending end of the certificate channel. Sends to all go to the relay, and others pass.
#[derive(Clone)]
pub struct Outbox<S> {
    inner: S,
    relay: mpsc::UnboundedSender<(IoBuf, bool)>,
}

pub enum OutboxChecked<'a, S: LimitedSender + 'a> {
    All(&'a mpsc::UnboundedSender<(IoBuf, bool)>),
    Named(S::Checked<'a>),
}

impl<S: LimitedSender> LimitedSender for Outbox<S> {
    type PublicKey = S::PublicKey;
    type Checked<'a> = OutboxChecked<'a, S>;

    fn check(&mut self, recipients: Recipients<S::PublicKey>) -> Result<Self::Checked<'_>, SystemTime> {
        match recipients {
            Recipients::All => Ok(OutboxChecked::All(&self.relay)),
            named => self.inner.check(named).map(OutboxChecked::Named),
        }
    }
}

impl<'a, S: LimitedSender> CheckedSender for OutboxChecked<'a, S> {
    type PublicKey = S::PublicKey;

    /// For a send to all this is empty, since the relay picks the recipients later.
    fn recipients(&self) -> Vec<S::PublicKey> {
        match self {
            Self::All(_) => Vec::new(),
            Self::Named(inner) => inner.recipients(),
        }
    }

    fn send(self, message: impl Into<IoBufs> + Send, priority: bool) -> Unreliable<Feedback> {
        match self {
            Self::All(relay) => match relay.send((message.into().coalesce(), priority)) {
                Ok(()) => Unreliable::new(Feedback::Ok),
                Err(_) => Unreliable::new(Feedback::Closed),
            },
            Self::Named(inner) => inner.send(message, priority),
        }
    }
}

/// The receiving end of the certificate channel.
#[derive(Debug)]
pub struct Inbox<P> {
    relay: mpsc::Receiver<Message<P>>,
    capacity: NonZeroUsize,
}

/// The relay has stopped.
#[derive(Debug)]
pub struct Closed;

impl fmt::Display for Closed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the relay has stopped")
    }
}

impl std::error::Error for Closed {}

impl<P: PublicKey> Receiver for Inbox<P> {
    type Error = Closed;
    type PublicKey = P;

    async fn recv(&mut self) -> Result<Message<P>, Closed> {
        self.relay.recv().await.ok_or(Closed)
    }

    fn capacity(&self) -> NonZeroUsize {
        self.capacity
    }
}

/// Starts the relay. `D` is the engine's block digest, and `H` the relay's own hash.
///
/// After the engine has dropped its channels the task goes on answering for [Settings::keep], so its
/// context should outlive the engine's.
pub fn start<D, H, E, L, C, B, VS, VR, CS, CR>(
    context: E,
    config: Config<CS::PublicKey, L, C, B>,
    votes: (VS, VR),
    certificates: (CS, CR),
) -> Channels<VS, VR, CS>
where
    D: Digest,
    H: Hasher,
    E: Spawner + Clock + CryptoRng,
    L: Layout,
    C: Committees<CS::PublicKey>,
    B: Blocker<PublicKey = CS::PublicKey>,
    VS: Sender<PublicKey = CS::PublicKey>,
    VR: Receiver<PublicKey = CS::PublicKey>,
    CS: Sender,
    CR: Receiver<PublicKey = CS::PublicKey>,
{
    let capacity = certificates.1.capacity();
    let (tap, tapped) = mpsc::channel(votes.1.capacity().get());
    let (replay, replays) = mpsc::channel(votes.1.capacity().get());
    let (outbox, broadcasts) = mpsc::unbounded_channel();
    let (engine, inbox) = mpsc::channel(capacity.get());
    let monitor = Monitor::default();
    let channels = Channels {
        votes: (
            TapOut { inner: votes.0, me: config.me.clone(), relay: tap.clone() },
            TapIn { inner: votes.1, relay: tap, replays },
        ),
        certificates: (
            Outbox { inner: certificates.0.clone(), relay: outbox },
            Inbox { relay: inbox, capacity },
        ),
        monitor: monitor.clone(),
    };
    context.spawn(move |context| {
        let task = Task::<E, H, L, C, B, CS> {
            clock: (Duration::ZERO, context.current()),
            context,
            config,
            payload: D::SIZE,
            sender: certificates.0,
            engine,
            replay,
            epochs: BTreeMap::new(),
            current: None,
            blocked: Set::default(),
            monitor,
        };
        task.run(certificates.1, tapped, broadcasts)
    });
    channels
}

/// One epoch's relay, and the keys behind its peer numbers.
struct Epoch<P, L: Layout, H: Hasher> {
    relay: Relay<L, H>,
    committee: Set<P>,
    observers: Vec<P>,
    numbers: BTreeMap<P, Peer>,
}

impl<P: PublicKey, L: Layout, H: Hasher> Epoch<P, L, H> {
    fn known(&self, key: &P) -> Option<Peer> {
        let member = self.committee.position(key).map(|index| index as Peer);
        member.or_else(|| self.numbers.get(key).copied())
    }

    fn number(&mut self, key: &P) -> Option<Peer> {
        if let Some(peer) = self.known(key) {
            return Some(peer);
        }
        if self.observers.len() == OBSERVERS {
            return None;
        }
        let peer = (self.committee.len() + self.observers.len()) as Peer;
        self.observers.push(key.clone());
        self.numbers.insert(key.clone(), peer);
        Some(peer)
    }

    fn key(&self, peer: Peer) -> &P {
        let index = peer as usize;
        self.committee.get(index).unwrap_or_else(|| &self.observers[index - self.committee.len()])
    }
}

struct Task<E, H: Hasher, L: Layout, C, B, S: Sender> {
    context: E,
    /// The relay's own time, and what the runtime's clock showed at that time.
    clock: (Duration, SystemTime),
    config: Config<S::PublicKey, L, C, B>,
    payload: usize,
    sender: S,
    engine: mpsc::Sender<Message<S::PublicKey>>,
    replay: mpsc::Sender<Message<S::PublicKey>>,
    epochs: BTreeMap<u64, Epoch<S::PublicKey, L, H>>,
    /// The highest epoch in which our engine has sent.
    current: Option<u64>,
    blocked: Set<S::PublicKey>,
    monitor: Monitor,
}

impl<E, H, L, C, B, S> Task<E, H, L, C, B, S>
where
    E: Spawner + Clock + CryptoRng,
    H: Hasher,
    L: Layout,
    C: Committees<S::PublicKey>,
    B: Blocker<PublicKey = S::PublicKey>,
    S: Sender,
{
    /// The relay's time follows the runtime's clock forward, and goes on from where it stood if that clock is
    /// set back.
    fn now(&mut self) -> Duration {
        let ((time, last), wall) = (&mut self.clock, self.context.current());
        *time += wall.duration_since(*last).unwrap_or_default();
        *last = wall;
        *time
    }

    /// The epoch that a message belongs to, and where its payload begins.
    fn open(&self, message: &[u8]) -> Option<(u64, usize)> {
        match self.config.place {
            Place::Engine(epoch) => Some((epoch, 0)),
            Place::Multiplexer => wire::read_varint(message, 0),
        }
    }

    fn frame(&self, epoch: u64, payload: Bytes) -> IoBufs {
        let mut out = IoBufs::from(payload);
        if self.config.place == Place::Multiplexer {
            let mut prefix = Vec::new();
            wire::write_varint(&mut prefix, epoch);
            out.prepend(prefix.into());
        }
        out
    }

    /// Our engine sends in `epoch`. Relays that peers started further ahead are dropped.
    fn enter(&mut self, epoch: u64) {
        let current = self.current.map_or(epoch, |current| current.max(epoch));
        self.current = Some(current);
        self.epochs.retain(|other, _| *other <= current.saturating_add(1));
    }

    /// The relay of `epoch`. A validator of an epoch next to that of our engine can start it, and so can
    /// our engine. The lowest epoch gives way to a higher one, or to that of our engine.
    fn epoch(&mut self, epoch: u64, sender: &S::PublicKey) -> Option<&mut Epoch<S::PublicKey, L, H>> {
        if !self.epochs.contains_key(&epoch) {
            let ours = *sender == self.config.me;
            if !ours && self.current.is_some_and(|current| current.abs_diff(epoch) > 1) {
                return None;
            }
            let committee = self.config.committees.committee(epoch).filter(|set| !set.is_empty())?;
            if !ours && committee.position(sender).is_none() {
                return None;
            }
            if self.epochs.len() == EPOCHS {
                let lowest = *self.epochs.keys().next()?;
                if epoch < lowest && Some(epoch) != self.current {
                    return None;
                }
                self.epochs.remove(&lowest);
            }
            let me = committee.position(&self.config.me).map(|index| index as Peer);
            let mut seed = [0; 32];
            self.context.fill_bytes(&mut seed);
            let (settings, layout) = (self.config.settings, self.config.layout.clone());
            let relay = Relay::new(settings, layout, epoch, committee.len(), me, self.payload, seed);
            let mut state = Epoch { relay, committee, observers: Vec::new(), numbers: BTreeMap::new() };
            for key in self.blocked.iter() {
                if let Some(peer) = state.number(key) {
                    state.relay.block(Duration::ZERO, peer, true);
                }
            }
            self.epochs.insert(epoch, state);
        }
        self.epochs.get_mut(&epoch)
    }

    fn broadcast(&mut self, message: IoBuf, priority: bool) {
        let now = self.now();
        if let Some((epoch, at)) = self.open(message.as_ref()) {
            self.enter(epoch);
            let payload = Bytes::copy_from_slice(&message.as_ref()[at..]);
            let me = self.config.me.clone();
            if let Some(state) = self.epoch(epoch, &me) {
                let taken = state.relay.broadcast(now, payload);
                let stored = state.relay.stored();
                let most = &mut self.monitor.0.lock().1;
                *most = stored.max(*most);
                if taken {
                    return;
                }
            }
        }
        self.sender.send(Recipients::All, message, priority);
    }

    fn vote(&mut self, (sender, vote): Message<S::PublicKey>) {
        let now = self.now();
        let Some((epoch, at)) = self.open(vote.as_ref()) else { return };
        if sender == self.config.me {
            self.enter(epoch);
        }
        if let Some(state) = self.epoch(epoch, &sender)
            && let Some(peer) = state.known(&sender)
        {
            state.relay.vote(now, peer, &vote.as_ref()[at..]);
        }
    }

    fn receive(&mut self, (sender, message): Message<S::PublicKey>) {
        let now = self.now();
        let Some((epoch, at)) = self.open(message.as_ref()) else { return };
        let payload = message.slice(at..);
        if let Some(state) = self.epoch(epoch, &sender)
            && let Some(peer) = state.number(&sender)
        {
            // What the relay remembers is copied, so that it holds no buffer of the network's pool.
            state.relay.receive(now, peer, Bytes::copy_from_slice(payload.as_ref()));
        } else if !wire::is_relay(payload.as_ref()) {
            let _ = self.engine.try_send((sender, message));
        }
    }

    fn block(&mut self, blocked: Set<S::PublicKey>) {
        let now = self.now();
        for state in self.epochs.values_mut() {
            for key in self.blocked.iter().chain(blocked.iter()) {
                let is = blocked.position(key).is_some();
                if is != self.blocked.position(key).is_some()
                    && let Some(peer) = state.number(key)
                {
                    state.relay.block(now, peer, is);
                }
            }
        }
        self.blocked = blocked;
    }

    /// Lets each epoch do what is due, carries out its actions, and returns the next time to wake.
    fn act(&mut self) -> Option<Duration> {
        let now = self.now();
        let epochs: Vec<u64> = self.epochs.keys().copied().collect();
        for epoch in epochs {
            let relay = &mut self.epochs.get_mut(&epoch).expect("listed").relay;
            if relay.wake().is_some_and(|wake| wake <= now) {
                relay.tick(now);
            }
            for action in relay.take() {
                match action {
                    Action::Broadcast(bytes) => {
                        let message = self.frame(epoch, bytes);
                        self.sender.send(Recipients::All, message, true);
                    }
                    Action::Send(peer, bytes) => {
                        let message = self.frame(epoch, bytes);
                        let key = self.epochs[&epoch].key(peer).clone();
                        self.sender.send(Recipients::One(key), message, true);
                    }
                    Action::Replay(peer, bytes) => {
                        if self.replay.capacity() == 0 && !self.replay.is_closed() {
                            self.epochs.get_mut(&epoch).expect("listed").relay.unplayed(now, peer, &bytes);
                            continue;
                        }
                        let message = self.frame(epoch, bytes).coalesce();
                        let _ = self.replay.try_send((self.epochs[&epoch].key(peer).clone(), message));
                    }
                    Action::Deliver(peer, bytes) => {
                        let message = self.frame(epoch, bytes).coalesce();
                        let _ = self.engine.try_send((self.epochs[&epoch].key(peer).clone(), message));
                    }
                }
            }
            self.monitor.0.lock().0 += self.epochs.get_mut(&epoch).expect("listed").relay.take_counts();
        }
        self.epochs.values().filter_map(|state| state.relay.wake()).min()
    }

    async fn run(
        mut self,
        mut network: impl Receiver<PublicKey = S::PublicKey>,
        mut votes: mpsc::Receiver<Message<S::PublicKey>>,
        mut broadcasts: mpsc::UnboundedReceiver<(IoBuf, bool)>,
    ) {
        let mut blocked = self.config.blocker.blocked();
        let mut stopped = self.context.stopped();
        let mut end: Option<Duration> = None;
        let (mut tapping, mut watching) = (true, true);
        let mut burst = 0;
        loop {
            let (due, now) = (self.act(), self.now());
            let wake = due.into_iter().chain(end).min().unwrap_or(now + Duration::from_secs(3600));
            select! {
                _ = &mut stopped => return,
                message = next(end.is_none(), broadcasts.recv()) => match message {
                    Some((message, priority)) => self.broadcast(message, priority),
                    None => end = Some(self.now() + self.config.settings.keep),
                },
                set = next(watching, blocked.recv()) => match set {
                    Some(set) => self.block(set),
                    None => watching = false,
                },
                vote = next(tapping, votes.recv()) => match vote {
                    Some(vote) => self.vote(vote),
                    None => tapping = false,
                },
                _ = self.context.sleep(wake.saturating_sub(now)) => {
                    // The wait has passed, whatever the clock shows.
                    self.clock.0 = self.now().max(wake);
                    if end.is_some_and(|end| end <= self.clock.0) {
                        return;
                    }
                },
                message = network.recv() => {
                    let Ok(message) = message else { return };
                    self.receive(message);
                    burst += 1;
                    if burst == BURST {
                        burst = 0;
                        reschedule().await;
                    }
                },
            }
        }
    }
}

/// Waits on `future` while `open`, and for ever otherwise.
async fn next<T>(open: bool, future: impl Future<Output = T>) -> T {
    if open { future.await } else { std::future::pending().await }
}
