//! What a run records: bytes by channel, final blocks, empty views and blocked peers.
use crate::{block::Block, cpu, fabric::Fabric};
use commonware_actor::{Feedback, Unreliable};
use commonware_consensus::{
    Heightable, Reporter, Viewable,
    marshal::{Update, core::Mailbox, standard::Standard},
    simplex::types::Activity,
    types::{Height, View},
};
use commonware_cryptography::{Digest, Digestible, Hasher, PublicKey, certificate::Scheme};
use commonware_p2p::{
    BlockedSubscription, Blocker, CheckedSender, LimitedSender, Message, Receiver, Recipients,
};
use commonware_runtime::{Error, IoBufs};
use commonware_utils::{Acknowledgement, sync::Mutex};
use std::{
    collections::BTreeMap,
    fmt::Debug,
    num::NonZeroUsize,
    sync::{
        Arc, OnceLock,
        atomic::{AtomicU64, Ordering::Relaxed},
    },
    time::SystemTime,
};

/// The number of channels that a probe counts.
pub const CHANNELS: usize = 6;

/// A send waits for the work that its task has done in this poll, if that is more than this many ns.
const NOTICED: u64 = 20_000;

/// A final block as one validator's application received it.
#[derive(Clone, Debug, PartialEq)]
pub struct Final {
    /// Its height.
    pub height: u64,
    /// Its digest.
    pub digest: Vec<u8>,
    /// The time of its proposal.
    pub proposed: u64,
    /// The time at which the application received it.
    pub received: u64,
}

/// Whether the validators hold one chain, each with no gap.
pub fn one_chain<'a>(validators: impl Iterator<Item = &'a [Final]>) -> bool {
    let mut chain = BTreeMap::new();
    let mut agrees = |block: &'a Final| *chain.entry(block.height).or_insert(&block.digest) == &block.digest;
    validators.into_iter().all(|blocks| {
        blocks.windows(2).all(|pair| pair[1].height == pair[0].height + 1) && blocks.iter().all(&mut agrees)
    })
}

/// The record of one validator.
#[derive(Default)]
pub struct Probe {
    /// Bytes of messages sent on each channel, counted once for each recipient that runs.
    pub sent: [AtomicU64; CHANNELS],
    /// Bytes of messages read on each channel.
    pub read: [AtomicU64; CHANNELS],
    /// Final blocks in order.
    pub blocks: Mutex<Vec<Final>>,
    /// The times at which a view ended with no block.
    pub empty: Mutex<Vec<u64>>,
    /// The heights for which a service beside consensus has done its work, with the times.
    pub served: Mutex<Vec<(u64, u64)>>,
    /// The last view in which the validator proposed a block.
    pub led: AtomicU64,
    /// The newest view with a certificate.
    pub view: AtomicU64,
    /// Sends that missed a running peer, as by the rate limit, after their caller had gone on.
    pub dropped: AtomicU64,
    /// Cards on vouches that the side signer took beside a root.
    pub vouched: AtomicU64,
    /// Cards under the root's signature that it took.
    pub rooted: AtomicU64,
    /// How often the validator blocked a peer.
    pub blocked: AtomicU64,
}

/// The peers to which a corrupt validator shows a message of a channel.
pub type Only<P> = Arc<dyn Fn(usize, &[u8]) -> Vec<P> + Send + Sync>;

/// What the channels of one validator share.
pub struct Desk<P> {
    /// The record of the validator.
    pub probe: Arc<Probe>,
    /// The clock.
    pub fabric: Arc<Fabric>,
    /// All other members.
    pub peers: Vec<P>,
    /// Those that run, once the validator has met them.
    pub live: OnceLock<Vec<P>>,
    /// The peers to which it shows each message, if it is corrupt.
    pub only: Option<Only<P>>,
}

impl<P: PartialEq> Desk<P> {
    /// How many of these peers run.
    fn running(&self, peers: &[P]) -> usize {
        peers.iter().filter(|peer| self.live.get().is_none_or(|live| live.contains(peer))).count()
    }
}

/// One channel's sender or receiver, with its counts.
#[derive(Clone)]
pub struct Counted<T, P> {
    inner: T,
    desk: Arc<Desk<P>>,
    channel: usize,
    /// A message whose decoding is charged, kept until handed on, so that a dropped `recv` loses nothing.
    held: Option<Message<P>>,
}

/// Counts the bytes of one channel.
pub fn count<S, R, P>(desk: &Arc<Desk<P>>, channel: u64, pair: (S, R)) -> (Counted<S, P>, Counted<R, P>) {
    let channel = channel as usize;
    let sender = Counted { inner: pair.0, desk: desk.clone(), channel, held: None };
    (sender, Counted { inner: pair.1, desk: desk.clone(), channel, held: None })
}

impl<T: Debug, P> Debug for Counted<T, P> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.inner.fmt(f)
    }
}

impl<S: LimitedSender<PublicKey = P>, P: PublicKey> LimitedSender for Counted<S, P> {
    type PublicKey = P;
    type Checked<'a> = Checked<'a, S>;

    fn check(&mut self, recipients: Recipients<P>) -> Result<Self::Checked<'_>, SystemTime> {
        if self.desk.only.is_some() || cpu::so_far() > NOTICED {
            return Ok(Checked::Later(self, recipients));
        }
        Ok(Checked::Now(self.inner.check(recipients)?, &self.desk, self.channel))
    }
}

/// A send that may go ahead.
pub enum Checked<'a, S: LimitedSender + 'a> {
    /// It has passed the rate limit.
    Now(S::Checked<'a>, &'a Desk<S::PublicKey>, usize),
    /// It meets the rate limit when the work before it is done and its recipients are known.
    Later(&'a Counted<S, S::PublicKey>, Recipients<S::PublicKey>),
}

fn send<C: CheckedSender>(
    checked: C,
    desk: &Desk<C::PublicKey>,
    channel: usize,
    message: IoBufs,
    priority: bool,
) -> Unreliable<Feedback> {
    let bytes = message.len() * desk.running(&checked.recipients());
    let feedback = checked.send(message, priority);
    if feedback.accepted() {
        desk.probe.sent[channel].fetch_add(bytes as u64, Relaxed);
    }
    feedback
}

impl<S: LimitedSender> CheckedSender for Checked<'_, S> {
    type PublicKey = S::PublicKey;

    fn recipients(&self) -> Vec<S::PublicKey> {
        match self {
            Checked::Now(checked, ..) => checked.recipients(),
            Checked::Later(sender, Recipients::All) => sender.desk.peers.clone(),
            Checked::Later(_, Recipients::Some(peers)) => peers.clone(),
            Checked::Later(_, Recipients::One(peer)) => vec![peer.clone()],
        }
    }

    fn send(self, message: impl Into<IoBufs> + Send, priority: bool) -> Unreliable<Feedback> {
        let (sender, mut recipients, message) = match self {
            Checked::Now(checked, desk, channel) => {
                return send(checked, desk, channel, message.into(), priority);
            }
            Checked::Later(sender, recipients) => (sender, recipients, message.into().coalesce()),
        };
        let (desk, channel, mut inner) = (sender.desk.clone(), sender.channel, sender.inner.clone());
        if let Some(only) = &desk.only {
            let mut shown = only(channel, message.as_ref());
            shown.retain(|peer| match &recipients {
                Recipients::All => true,
                Recipients::Some(peers) => peers.contains(peer),
                Recipients::One(one) => one == peer,
            });
            recipients = Recipients::Some(shown);
        }
        sender.desk.fabric.later(desk.fabric.now() + cpu::so_far(), move || {
            let meant = match &recipients {
                Recipients::All => desk.running(&desk.peers),
                Recipients::Some(peers) => desk.running(peers),
                Recipients::One(peer) => desk.running(std::slice::from_ref(peer)),
            };
            let checked = inner.check(recipients).ok();
            if checked.as_ref().map_or(0, |checked| desk.running(&checked.recipients())) < meant {
                desk.probe.dropped.fetch_add(1, Relaxed);
            }
            if let Some(checked) = checked {
                send(checked, &desk, channel, message.into(), priority);
            }
        });
        Unreliable::new(Feedback::Ok)
    }
}

impl<R: Receiver<PublicKey = P>, P: PublicKey> Receiver for Counted<R, P> {
    type Error = R::Error;
    type PublicKey = P;

    async fn recv(&mut self) -> Result<Message<P>, R::Error> {
        if self.held.is_none() {
            let message = self.held.insert(self.inner.recv().await?);
            self.desk.probe.read[self.channel].fetch_add(message.1.len() as u64, Relaxed);
            cpu::charge(cpu::DECODE, message.1.len());
            cpu::pay().await;
        }
        Ok(self.held.take().expect("a message is held"))
    }

    fn capacity(&self) -> NonZeroUsize {
        self.inner.capacity()
    }
}

/// One of two ends of a channel, so that the engine has one type with a wrapper and without.
#[derive(Clone, Debug)]
pub enum Or<A, B> {
    /// The first kind.
    A(A),
    /// The second kind.
    B(B),
}

impl<A: LimitedSender, B: LimitedSender<PublicKey = A::PublicKey>> LimitedSender for Or<A, B> {
    type PublicKey = A::PublicKey;
    type Checked<'a> = Or<A::Checked<'a>, B::Checked<'a>>;

    fn check(&mut self, to: Recipients<A::PublicKey>) -> Result<Self::Checked<'_>, SystemTime> {
        match self {
            Or::A(sender) => sender.check(to).map(Or::A),
            Or::B(sender) => sender.check(to).map(Or::B),
        }
    }
}

impl<A: CheckedSender, B: CheckedSender<PublicKey = A::PublicKey>> CheckedSender for Or<A, B> {
    type PublicKey = A::PublicKey;

    fn recipients(&self) -> Vec<A::PublicKey> {
        match self {
            Or::A(checked) => checked.recipients(),
            Or::B(checked) => checked.recipients(),
        }
    }

    fn send(self, message: impl Into<IoBufs> + Send, priority: bool) -> Unreliable<Feedback> {
        match self {
            Or::A(checked) => checked.send(message, priority),
            Or::B(checked) => checked.send(message, priority),
        }
    }
}

impl<A: Receiver, B: Receiver<PublicKey = A::PublicKey>> Receiver for Or<A, B> {
    type Error = Error;
    type PublicKey = A::PublicKey;

    async fn recv(&mut self) -> Result<Message<A::PublicKey>, Error> {
        match self {
            Or::A(receiver) => receiver.recv().await.map_err(|_| Error::Closed),
            Or::B(receiver) => receiver.recv().await.map_err(|_| Error::Closed),
        }
    }

    fn capacity(&self) -> NonZeroUsize {
        match self {
            Or::A(receiver) => receiver.capacity(),
            Or::B(receiver) => receiver.capacity(),
        }
    }
}

/// Counts the peers that a validator blocks.
#[derive(Clone)]
pub struct Bars<B>(pub B, pub Arc<Probe>);

impl<B: Blocker> Blocker for Bars<B> {
    type PublicKey = B::PublicKey;

    fn block(&mut self, peer: B::PublicKey) -> Feedback {
        self.1.blocked.fetch_add(1, Relaxed);
        self.0.block(peer)
    }

    fn blocked(&mut self) -> BlockedSubscription<B::PublicKey> {
        self.0.blocked()
    }
}

/// A call on each final block, with its height and digest.
pub type OnFinal<D> = Arc<dyn Fn(u64, D) + Send + Sync>;

/// Receives final blocks, notes them and prunes old ones.
pub struct Finals<H: Hasher, S: Scheme> {
    pub(crate) probe: Arc<Probe>,
    pub(crate) fabric: Arc<Fabric>,
    pub(crate) marshal: Mailbox<S, Standard<Block<H, S::PublicKey>>>,
    pub(crate) keep: u64,
    pub(crate) service: Option<OnFinal<H::Digest>>,
}

impl<H: Hasher, S: Scheme> Clone for Finals<H, S> {
    fn clone(&self) -> Self {
        let (probe, fabric) = (self.probe.clone(), self.fabric.clone());
        Self { probe, fabric, marshal: self.marshal.clone(), keep: self.keep, service: self.service.clone() }
    }
}

impl<H: Hasher, S: Scheme> Reporter for Finals<H, S> {
    type Activity = Update<Block<H, S::PublicKey>>;

    fn report(&mut self, update: Self::Activity) -> Feedback {
        if let Update::Block(block, done) = update {
            let (height, received) = (block.inner().height().get(), self.fabric.now() + cpu::so_far());
            let (digest, proposed) = (block.digest().to_vec(), block.inner().proposed);
            self.probe.blocks.lock().push(Final { height, digest, proposed, received });
            if let Some(service) = &self.service {
                service(height, block.digest());
            }
            if height % 10 == 0 && height > self.keep {
                self.marshal.prune(Height::new(height - self.keep));
            }
            done.acknowledge();
        }
        Feedback::Ok
    }
}

/// A call on each certificate that a validator's engine reports, with its view.
pub type Observer<S> =
    Arc<dyn Fn(View, &<S as commonware_cryptography::certificate::Verifier>::Certificate) + Send + Sync>;

/// Notes empty views and shows certificates to an observer.
pub struct Views<S: Scheme, D> {
    pub(crate) probe: Arc<Probe>,
    pub(crate) fabric: Arc<Fabric>,
    pub(crate) observer: Option<Observer<S>>,
    pub(crate) digest: std::marker::PhantomData<D>,
}

impl<S: Scheme, D: Digest> Clone for Views<S, D> {
    fn clone(&self) -> Self {
        let (probe, fabric) = (self.probe.clone(), self.fabric.clone());
        Self { probe, fabric, observer: self.observer.clone(), digest: self.digest }
    }
}

impl<S: Scheme, D: Digest> Reporter for Views<S, D> {
    type Activity = Activity<S, D>;

    fn report(&mut self, activity: Activity<S, D>) -> Feedback {
        let (view, certificate) = match &activity {
            Activity::Notarization(found) => (found.view(), &found.certificate),
            Activity::Finalization(found) => (found.view(), &found.certificate),
            Activity::Nullification(found) => {
                self.probe.empty.lock().push(self.fabric.now());
                (found.view(), &found.certificate)
            }
            _ => return Feedback::Ok,
        };
        self.probe.view.fetch_max(view.get(), Relaxed);
        if let Some(observer) = &self.observer {
            observer(view, certificate);
        }
        Feedback::Ok
    }
}
