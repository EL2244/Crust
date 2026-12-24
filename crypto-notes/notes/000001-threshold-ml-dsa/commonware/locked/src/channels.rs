//! Wrappers under the engine's channels, and the layout of certificates for the relay.

use crate::cut;
use bytes::Bytes;
use chain_relay::{Layout, layout::Shape};
use commonware_actor::{Feedback, Unreliable};
use commonware_codec::{Encode, varint::UInt};
use commonware_macros::select;
use commonware_p2p::{CheckedSender, LimitedSender, Message, Receiver, Recipients};
use commonware_runtime::{IoBuf, IoBufs};
use commonware_utils::channel::mpsc;
use std::{num::NonZeroUsize, time::SystemTime};

/// Under the vote channel: the zeros at the end of a message travel as their number, in two bytes.
#[derive(Clone, Debug)]
pub struct Trim<C>(pub C);

impl<C: LimitedSender> LimitedSender for Trim<C> {
    type PublicKey = C::PublicKey;
    type Checked<'a>
        = Trim<C::Checked<'a>>
    where
        Self: 'a;

    fn check(&mut self, recipients: Recipients<Self::PublicKey>) -> Result<Self::Checked<'_>, SystemTime> {
        Ok(Trim(self.0.check(recipients)?))
    }
}

impl<C: CheckedSender> CheckedSender for Trim<C> {
    type PublicKey = C::PublicKey;

    fn recipients(&self) -> Vec<Self::PublicKey> {
        self.0.recipients()
    }

    fn send(self, message: impl Into<IoBufs> + Send, priority: bool) -> Unreliable<Feedback> {
        self.0.send(IoBuf::from(cut::shorten(message.into().coalesce().as_ref())), priority)
    }
}

impl<C: Receiver> Receiver for Trim<C> {
    type Error = C::Error;
    type PublicKey = C::PublicKey;

    /// A message with no valid count passes as it is, and the engine judges it.
    async fn recv(&mut self) -> Result<Message<Self::PublicKey>, Self::Error> {
        let (peer, message) = self.0.recv().await?;
        Ok((peer, cut::restore(message.as_ref()).map_or(message, IoBuf::from)))
    }

    fn capacity(&self) -> NonZeroUsize {
        self.0.capacity()
    }
}

enum Item {
    Formed(Bytes),
    Work(Box<dyn FnOnce() + Send>),
}

/// Where the scheme puts the certificates that it forms.
#[derive(Clone)]
pub struct Outbox {
    sender: mpsc::UnboundedSender<Item>,
    multiplexed: bool,
}

/// The other end.
#[derive(Debug)]
pub struct Inbox {
    formed: mpsc::UnboundedReceiver<Item>,
    /// Keeps the queue open when no scheme is left.
    _open: mpsc::UnboundedSender<Item>,
}

impl Outbox {
    /// `multiplexed` tells that a multiplexer whose subchannel is the epoch stands above the channel.
    pub fn new(multiplexed: bool) -> (Self, Inbox) {
        let (sender, formed) = mpsc::unbounded_channel();
        (Self { sender: sender.clone(), multiplexed }, Inbox { formed, _open: sender })
    }

    pub(crate) fn put(&self, epoch: u64, certificate: &[u8]) {
        let prefix = if self.multiplexed { UInt(epoch).encode() } else { Bytes::new() };
        let _ = self.sender.send(Item::Formed([&prefix[..], certificate].concat().into()));
    }

    pub(crate) fn run(&self, work: impl FnOnce() + Send + 'static) {
        let _ = self.sender.send(Item::Work(Box::new(work)));
    }
}

/// Under the certificate channel: it hands the engine the certificates of its own scheme, as messages from itself.
#[derive(Debug)]
pub struct Deliver<C: Receiver> {
    channel: C,
    me: C::PublicKey,
    inbox: Inbox,
}

impl<C: Receiver> Deliver<C> {
    /// Wraps the receiving end.
    pub const fn new(channel: C, me: C::PublicKey, inbox: Inbox) -> Self {
        Self { channel, me, inbox }
    }
}

impl<C: Receiver> Receiver for Deliver<C> {
    type Error = C::Error;
    type PublicKey = C::PublicKey;

    async fn recv(&mut self) -> Result<Message<Self::PublicKey>, Self::Error> {
        loop {
            select! {
                item = self.inbox.formed.recv() => match item.expect("a sender is kept") {
                    Item::Formed(bytes) => return Ok((self.me.clone(), IoBuf::from(bytes))),
                    Item::Work(work) => work(),
                },
                message = self.channel.recv() => return message,
            }
        }
    }

    fn capacity(&self) -> NonZeroUsize {
        self.channel.capacity()
    }
}

/// How the relay cuts certificates. It stands under [`Trim`], and sees short votes.
#[derive(Clone, Copy, Debug)]
pub struct Cut;

impl Layout for Cut {
    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        cut::frame(n, body)
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        cut::shape(n, frame)
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        cut::part(signature)
    }
}
