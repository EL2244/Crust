//! The handle by which operators, clients and marshal reach a node.

use crate::block::Block;
use crate::rules::{Change, Members};
use crate::wire::Turn;
use bytes::Bytes;
use chain_core::{Digest, header::Header};
use chain_scheme::{Signature, VoteKey};
use commonware_actor::{
    Feedback,
    mailbox::{Policy, Sender},
};
use commonware_consensus::{Reporter, marshal::Update};
use commonware_cryptography::{Digested, PublicKey};
use commonware_utils::{acknowledgement::Exact, channel::oneshot};
use std::collections::VecDeque;

/// Where a node stands.
#[derive(Clone)]
pub struct Status<P: PublicKey> {
    /// The digest of genesis.
    pub genesis: Digest,
    /// The header of the newest final block that the node has taken.
    pub tip: Header,
    /// The header that named the committee of the next height.
    pub origin: Header,
    /// That committee.
    pub members: Members<P>,
    /// Whether no turn waits for a quorum of attestations. Consensus may still wait for the form to be ready.
    pub entered: bool,
    /// Whether the node has entered the term as a signer, with the key that the committee lists for it.
    pub signer: bool,
}

/// One member's approval of a change.
#[derive(Clone)]
pub struct Approval {
    /// The domain of the term in which it counts.
    pub domain: Digest,
    /// The member's index.
    pub index: u32,
    /// The signature.
    pub signature: Signature,
}

/// A header with the list of finalize votes on its proposal.
#[derive(Clone)]
pub struct Finalized {
    /// The header.
    pub header: Header,
    /// The view of the proposal.
    pub view: u64,
    /// The parent view of the proposal.
    pub parent: u64,
    /// The list.
    pub list: Bytes,
}

pub(crate) enum Request<P: PublicKey> {
    Final(Digested<Block<P>>, Exact),
    Status(oneshot::Sender<Status<P>>),
    Offer(oneshot::Sender<Option<VoteKey>>),
    Approve(Change<P>, oneshot::Sender<Option<Approval>>),
    Submit(Change<P>, Vec<Approval>, oneshot::Sender<bool>),
    Block(u64, oneshot::Sender<Option<Digested<Block<P>>>>),
    Turn(u64, oneshot::Sender<Option<Turn<P>>>),
    Finalized(oneshot::Sender<Option<Finalized>>),
    Attested(usize, oneshot::Sender<Option<(Header, Bytes)>>),
}

impl<P: PublicKey> Policy for Request<P> {
    type Overflow = VecDeque<Self>;

    fn handle(overflow: &mut VecDeque<Self>, message: Self) {
        overflow.push_back(message);
    }
}

/// The handle. Each call gives `None` or false if the node has stopped.
#[derive(Clone)]
pub struct Mailbox<P: PublicKey>(pub(crate) Sender<Request<P>>);

impl<P: PublicKey> Mailbox<P> {
    async fn ask<T>(&self, request: impl FnOnce(oneshot::Sender<T>) -> Request<P>) -> Option<T> {
        let (sender, receiver) = oneshot::channel();
        let _ = self.0.enqueue(request(sender));
        receiver.await.ok()
    }

    /// Where the node stands.
    pub async fn status(&self) -> Option<Status<P>> {
        self.ask(Request::Status).await
    }

    /// Draws and stores a key for a change to list, in place of an earlier offer. It is refused while the
    /// recorded change or a pending turn lists that offer for this node, and in the term of the offer's mark.
    pub async fn offer(&self) -> Option<VoteKey> {
        self.ask(Request::Offer).await?
    }

    /// Signs `change` with the running key, if it passes [`crate::rules::State::approves`] and lists for this node
    /// no key or the one that it offers. This is the operator's call.
    pub async fn approve(&self, change: Change<P>) -> Option<Approval> {
        self.ask(|reply| Request::Approve(change, reply)).await?
    }

    /// Hands in a change with the approvals of a quorum. It is true if they count now.
    pub async fn submit(&self, change: Change<P>, approvals: Vec<Approval>) -> bool {
        self.ask(|reply| Request::Submit(change, approvals, reply)).await.unwrap_or(false)
    }

    /// The final block at `height`.
    pub async fn block(&self, height: u64) -> Option<Digested<Block<P>>> {
        self.ask(|reply| Request::Block(height, reply)).await?
    }

    /// The first attested turn above `height`.
    pub async fn turn_above(&self, height: u64) -> Option<Turn<P>> {
        self.ask(|reply| Request::Turn(height, reply)).await?
    }

    /// The newest final header, if the node holds a finalization of it.
    pub async fn finalized(&self) -> Option<Finalized> {
        self.ask(Request::Finalized).await?
    }

    /// The newest header of the running term with `count` attestations, as a list.
    pub async fn attested(&self, count: usize) -> Option<(Header, Bytes)> {
        self.ask(|reply| Request::Attested(count, reply)).await?
    }
}

impl<P: PublicKey> Reporter for Mailbox<P> {
    type Activity = Update<Block<P>>;

    fn report(&mut self, update: Self::Activity) -> Feedback {
        match update {
            Update::Block(block, acknowledgement) => self.0.enqueue(Request::Final(block, acknowledgement)),
            Update::Tip(..) => Feedback::Ok,
        }
    }
}
