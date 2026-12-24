//! The node on a channel of Commonware's network.
//!
//! The application reports terms and final headers to the [`Mailbox`], which never blocks, and gets
//! cards and signatures through a [`Reporter`].

use crate::signer::{Lasting, Root};
use crate::{Config, Done, Node, Out, Scheme};
use chain_core::{Digest, hash::identity, header::Header};
use chain_epochs::observer::Observer;
use chain_scheme::{Backend, Party};
use commonware_actor::{Feedback, mailbox};
use commonware_consensus::Reporter;
use commonware_cryptography::PublicKey;
use commonware_macros::select_loop;
use commonware_p2p::{Receiver, Recipients, Sender};
use commonware_runtime::{Clock, ContextCell, Handle, Metrics, Spawner, spawn_cell};
use commonware_utils::{SystemTimeExt, channel::mpsc};
use rand_core::CryptoRng;
use std::collections::{BTreeMap, VecDeque};
use std::num::NonZeroUsize;
use std::time::{Duration, UNIX_EPOCH};

/// Final headers that wait in the mailbox. Older ones are dropped, since newer ones cover them.
const BACKLOG: usize = 256;
/// The longest message of another term that is kept for the next term.
const EARLY: usize = 8 * 1024;
type Running<S, P, B, R> = Box<Node<S, Party<P, B>, R>>;

/// The tag of a piece of a long message.
const PIECE: u8 = 255;
/// Bytes of a long message in one piece.
const PIECE_BYTES: usize = 64 * 1024;
/// The longest message on the channel.
pub const MAX_MESSAGE: usize = PIECE_BYTES + 16;
/// The longest message that is put together from pieces.
const LONGEST: usize = 4 << 20;
/// The longest time between two ticks, in milliseconds.
const TICK: u64 = 250;
/// Bytes of stack that each step of the actor, each long computation, and `is_first`, `launch`, `state` and `load` of a
/// root overwrite when they end.
pub const STACK: usize = 256 << 10;

enum Event<P: PublicKey, B: Backend> {
    Enter { party: Party<P, B>, opened: u64, height: u64 },
    Leave,
    Linked(Vec<P>),
    Listed { domain: Digest, opened: u64, keys: Vec<Vec<u8>>, own: Option<Lasting> },
    Finalized { height: u64, header: Digest, domain: Digest },
}

impl<P: PublicKey, B: Backend> mailbox::Policy for Event<P, B> {
    type Overflow = VecDeque<Self>;

    fn handle(overflow: &mut Self::Overflow, message: Self) {
        if overflow.len() >= BACKLOG
            && let Some(at) = overflow.iter().position(|event| matches!(event, Self::Finalized { .. }))
        {
            overflow.remove(at);
        }
        overflow.push_back(message);
    }
}

/// The application's handle on the actor.
pub struct Mailbox<P: PublicKey, B: Backend>(mailbox::Sender<Event<P, B>>);

impl<P: PublicKey, B: Backend> Clone for Mailbox<P, B> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<P: PublicKey, B: Backend> Mailbox<P, B> {
    /// The node has entered the term of `party`, which the turn at height `opened` began, and its newest
    /// final header has `height`. A validator that has left enters with a party that cannot sign.
    pub fn enter(&self, party: Party<P, B>, opened: u64, height: u64) -> Feedback {
        self.0.enqueue(Event::Enter { party, opened, height })
    }

    /// The node has accepted the turn that ends its term, or halts. All short-lived keys are dropped.
    pub fn leave(&self) -> Feedback {
        self.0.enqueue(Event::Leave)
    }

    /// The node keeps links to these peers beside the members. After a restart the application names here each
    /// validator that has left and is not yet released, since the actor keeps no addresses on disk.
    pub fn linked(&self, peers: Vec<P>) -> Feedback {
        self.0.enqueue(Event::Linked(peers))
    }

    /// The chain lists these encapsulation keys for the term with this domain, whose turn has the height `opened`, and
    /// `own` is the seed of this node's key.
    pub fn listed(&self, domain: Digest, opened: u64, keys: Vec<Vec<u8>>, own: Option<Lasting>) -> Feedback {
        self.0.enqueue(Event::Listed { domain, opened, keys, own })
    }

    /// The node's own consensus holds this header as final.
    pub fn finalized(&self, height: u64, header: Digest, domain: Digest) -> Feedback {
        self.0.enqueue(Event::Finalized { height, header, domain })
    }
}

/// The node of `chain-epochs` tells the actor of terms and final headers.
impl<P: PublicKey, B: Backend> Observer<P, B> for Mailbox<P, B> {
    fn entered(&mut self, place: Party<P, B>, origin: &Header, tip: &Header) {
        self.enter(place, origin.height, tip.height);
    }

    fn finalized(&mut self, header: &Header) {
        Mailbox::finalized(self, header.height, header.digest(), header.domain);
    }

    fn left(&mut self) {
        self.leave();
    }
}

/// The actor.
pub struct Actor<E, P, B, S, R, O>
where
    E: Clock + Spawner + CryptoRng + Metrics,
    P: PublicKey,
    B: Backend,
    S: Scheme,
    R: Root,
{
    context: ContextCell<E>,
    config: Config,
    setup: S::Setup,
    me: Digest,
    root_key: Option<Vec<u8>>,
    reporter: O,
    mailbox: mailbox::Receiver<Event<P, B>>,
    node: Option<Running<S, P, B, R>>,
    /// The peers by the digests of their identities.
    peers: BTreeMap<Digest, P>,
    /// The part of the root between two terms.
    part: Option<R>,
    /// The last short message of another term from each peer.
    early: BTreeMap<P, Vec<u8>>,
    /// The pieces so far of a long message from each peer.
    pieces: BTreeMap<Digest, ([u8; 4], Vec<u8>)>,
    /// The number of the last message, which starts at random.
    sent: u32,
    /// The actor's time, and the last reading of the system's clock.
    clock: (u64, u64),
}

impl<E, P, B, S, R, O> Actor<E, P, B, S, R, O>
where
    E: Clock + Spawner + CryptoRng + Metrics,
    P: PublicKey,
    B: Backend,
    S: Scheme,
    R: Root,
    O: Reporter<Activity = Out>,
{
    /// The actor and its mailbox. `part` is the node's part of the root, and `reporter` gets each card and signature that has passed.
    pub fn new(
        mut context: E,
        config: Config,
        setup: S::Setup,
        me: &P,
        part: Option<R>,
        root_key: Option<Vec<u8>>,
        reporter: O,
        mailbox_size: NonZeroUsize,
    ) -> (Self, Mailbox<P, B>) {
        let (sender, mailbox) = mailbox::new(context.child("mailbox"), mailbox_size);
        let (sent, wall) = (context.next_u32(), context.current().epoch_millis());
        let actor = Self {
            context: ContextCell::new(context),
            config,
            setup,
            me: identity(me.as_ref()),
            root_key,
            reporter,
            mailbox,
            node: None,
            peers: BTreeMap::new(),
            part,
            early: BTreeMap::new(),
            pieces: BTreeMap::new(),
            sent,
            clock: (wall, wall),
        };
        (actor, Mailbox(sender))
    }

    /// Starts the actor on its channel.
    pub fn start(
        mut self,
        network: (impl Sender<PublicKey = P>, impl Receiver<PublicKey = P>),
    ) -> Handle<()> {
        spawn_cell!(self.context, self.run(network.0, network.1))
    }

    fn now(&mut self) -> u64 {
        advance(&mut self.clock, self.context.current().epoch_millis())
    }

    async fn run(
        mut self,
        mut sender: impl Sender<PublicKey = P>,
        mut receiver: impl Receiver<PublicKey = P>,
    ) {
        // One long computation of the signer runs at a time, off this task, and replays of the root beside it.
        let (finished, mut results) = mpsc::unbounded_channel::<(Digest, Done, bool)>();
        let (mut working, mut ticked) = (false, self.now());
        select_loop! {
            self.context,
            on_start => {
                if let Some(node) = self.node.as_mut().filter(|_| !working)
                    && let Some(work) = node.work()
                {
                    let (domain, finished) = (*node.domain(), finished.clone());
                    let task = move |_| async move { drop(finished.send((domain, work.run(), false))) };
                    self.context.child("work").shared(true).spawn(task);
                    working = true;
                }
                if let Some(node) = self.node.as_mut()
                    && let Some(work) = node.replay()
                {
                    let (domain, finished) = (*node.domain(), finished.clone());
                    let task = move |_| async move { drop(finished.send((domain, work.run(), true))) };
                    self.context.child("replay").shared(true).spawn(task);
                }
                let due = self.node.as_ref().and_then(|node| node.deadline()).unwrap_or(u64::MAX);
                let left = due.min(ticked + TICK).max(ticked + 1).saturating_sub(self.now());
                let wake = UNIX_EPOCH + Duration::from_millis(self.clock.1 + left);
            },
            on_stopped => {},
            Some(event) = self.mailbox.recv() else break => self.event(event, &mut sender),
            Some((domain, done, replay)) = results.recv() else break => {
                working &= replay;
                self.result(domain, done, replay, &mut sender);
            },
            _ = self.context.sleep_until(wake) => {
                ticked = self.now();
                self.tick(ticked, &mut sender);
            },
            Ok((peer, message)) = receiver.recv() else break => self.message(peer, message.as_ref(), &mut sender),
        }
    }

    fn result(&mut self, domain: Digest, done: Done, replay: bool, sender: &mut impl Sender<PublicKey = P>) {
        ct::wiped!(STACK, {
            let now = self.now();
            if let Some(node) = self.node.as_mut().filter(|node| *node.domain() == domain) {
                let rng = self.context.as_present_mut();
                let out = if replay { node.found(done, now, rng) } else { node.done(done, now, rng) };
                self.emit(out, sender);
            }
        })
    }

    fn tick(&mut self, now: u64, sender: &mut impl Sender<PublicKey = P>) {
        ct::wiped!(STACK, {
            if let Some(node) = &mut self.node {
                let out = node.tick(now, self.context.as_present_mut());
                self.emit(out, sender);
            }
        })
    }

    fn close(&mut self) {
        self.pieces.clear();
        if let Some(node) = self.node.take() {
            self.part = node.close();
            self.part.iter_mut().for_each(Root::rest);
        }
    }

    fn event(&mut self, event: Event<P, B>, sender: &mut impl Sender<PublicKey = P>) {
        ct::wiped!(STACK, {
            let now = self.now();
            match event {
                Event::Enter { party, opened, height } => {
                    self.close();
                    let members = party.voters().participants().iter();
                    self.peers.extend(members.map(|peer| (identity(peer.as_ref()), peer.clone())));
                    let (config, part, key) = (self.config.clone(), self.part.take(), self.root_key.clone());
                    let rng = self.context.as_present_mut();
                    match Node::new(config, &self.setup, party, self.me, opened, height, part, key, rng) {
                        Ok(node) => self.node = Some(Box::new(node)),
                        Err(part) => self.part = part,
                    }
                    for (peer, message) in std::mem::take(&mut self.early) {
                        self.message(peer, &message, sender);
                    }
                }
                Event::Leave => self.close(),
                Event::Linked(peers) => {
                    self.peers.extend(peers.into_iter().map(|peer| (identity(peer.as_ref()), peer)));
                }
                Event::Listed { domain, opened, keys, own } => {
                    let own = own.as_ref().map(|seed| &***seed);
                    self.node.iter_mut().for_each(|node| node.listed(&domain, opened, &keys, own));
                    self.part.iter_mut().for_each(|part| part.listed(&domain, opened, &keys, own));
                }
                Event::Finalized { height, header, domain } => {
                    if let Some(node) = &mut self.node {
                        let out = node.finalized(height, header, &domain, now, self.context.as_present_mut());
                        self.emit(out, sender);
                    }
                }
            }
        })
    }

    fn message(&mut self, peer: P, message: &[u8], sender: &mut impl Sender<PublicKey = P>) {
        ct::wiped!(STACK, {
            let now = self.now();
            match &mut self.node {
                Some(node) if message.starts_with(&node.domain()[..8]) => {
                    let from = identity(peer.as_ref());
                    let whole = match message.get(8) {
                        Some(&PIECE) => join(self.pieces.entry(from).or_default(), &message[9..]),
                        _ => Some(message.to_vec()),
                    };
                    let Some(message) = whole else {
                        return;
                    };
                    let out = node.message(&from, &message, now, self.context.as_present_mut());
                    self.peers.entry(from).or_insert(peer);
                    self.emit(out, sender);
                }
                _ if message.len() <= EARLY => {
                    self.early.insert(peer, message.to_vec());
                }
                _ => {}
            }
        })
    }

    fn emit(&mut self, out: Vec<Out>, sender: &mut impl Sender<PublicKey = P>) {
        let Some(node) = &self.node else {
            return;
        };
        for item in out {
            match item {
                Out::Send(to, message) => {
                    let to: Vec<P> = to.iter().filter_map(|id| self.peers.get(id).cloned()).collect();
                    self.sent = self.sent.wrapping_add(1);
                    for piece in split(message.encode(node.domain()), self.sent) {
                        sender.send(Recipients::Some(to.clone()), piece, false);
                    }
                }
                item => {
                    self.reporter.report(item);
                }
            }
        }
    }
}

/// The actor's time follows the system's clock forward, and goes on from where it stood if that clock is
/// set back.
fn advance((time, last): &mut (u64, u64), wall: u64) -> u64 {
    (*time, *last) = (*time + wall.saturating_sub(*last), wall);
    *time
}

/// A long message in pieces: the eight bytes of the term, the tag, the number of the message, the index,
/// a mark on the last, data.
fn split(message: Vec<u8>, number: u32) -> Vec<Vec<u8>> {
    if message.len() <= PIECE_BYTES {
        return vec![message];
    }
    let last = (message.len() - 1) / PIECE_BYTES;
    let piece = |(index, data): (usize, &[u8])| {
        let (index, end) = ((index as u16).to_be_bytes(), [u8::from(index == last)]);
        [&message[..8], &[PIECE], &number.to_be_bytes(), &index, &end, data].concat()
    };
    message.chunks(PIECE_BYTES).enumerate().map(piece).collect()
}

/// Adds a piece, and gives the message once it is whole. A gap drops the message.
fn join((known, held): &mut ([u8; 4], Vec<u8>), piece: &[u8]) -> Option<Vec<u8>> {
    let (number, piece) = piece.split_first_chunk()?;
    let ([high, low, last], data) = piece.split_first_chunk()?;
    let at = usize::from(u16::from_be_bytes([*high, *low])) * PIECE_BYTES;
    if at == 0 {
        (*known, *held) = (*number, Vec::new());
    }
    if number != known || at != held.len() || at + data.len() > LONGEST {
        *held = Vec::new();
        return None;
    }
    held.extend_from_slice(data);
    (*last == 1).then(|| std::mem::take(held))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn time_goes_on_when_the_clock_is_set_back() {
        let mut clock = (1000, 1000);
        assert_eq!([1100, 100, 200].map(|wall| advance(&mut clock, wall)), [1100, 1100, 1200]);
    }

    #[test]
    fn pieces_join_in_order_and_of_one_message_alone() {
        let message: Vec<u8> = (0..3 * PIECE_BYTES + 5).map(|i| (i % 251) as u8).collect();
        let pieces = [split(message.clone(), 1), split(message.clone(), 2)].concat();
        assert!(pieces.len() == 8 && pieces.iter().all(|piece| piece.len() <= MAX_MESSAGE));
        let feed = |order: &[usize]| {
            let mut held = Default::default();
            order.iter().filter_map(|i| join(&mut held, &pieces[*i][9..])).last()
        };
        assert_eq!(feed(&[0, 1, 2, 3]), Some(message.clone()));
        assert_eq!(feed(&[0, 1, 4, 5, 6, 7]), Some(message));
        assert_eq!(feed(&[0, 2, 3]), None);
        assert_eq!(feed(&[0, 1, 6, 7]), None);
    }
}
