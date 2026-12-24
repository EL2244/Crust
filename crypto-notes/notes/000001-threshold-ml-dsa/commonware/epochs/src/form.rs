//! The certificate scheme and the elector of each epoch.

use crate::{block::Block, elector::InTurn, rules::State, store::Seed};
use bytes::Bytes;
use chain_core::{committee::Committee, header::Header, label::Label};
use chain_scheme::{Backend, Digest48, List, Party, VoteKey, simplex};
use commonware_actor::Feedback;
use commonware_consensus::{
    Reporter,
    marshal::{Identifier, core::Mailbox, standard::Standard},
    simplex::{
        elector,
        scheme::Scheme,
        types::{Activity, Context, Finalization},
    },
    types::{Epoch, Round},
};
use commonware_cryptography::{
    Digested, Digestible, PublicKey,
    certificate::{self, Scoped, Verifier},
};
use commonware_utils::sync::Mutex;
use futures::future::{BoxFuture, FutureExt, ready};
use std::{
    collections::{BTreeMap, VecDeque},
    sync::Arc,
};

/// The secret of the service that was drawn beside a vote key, if the node holds this key.
pub type Held<'a> = &'a dyn Fn(&VoteKey) -> Option<Box<Seed>>;

/// A test of a block.
pub type Fits<P> = Box<dyn FnOnce(&Block<P>) -> bool + Send>;

/// The node's store of blocks, for a form that fetches blocks by itself.
pub trait Blocks<P: PublicKey>: Send + Sync {
    /// Whether the node holds the block with this digest. It then keeps the block for this round, if it fits.
    fn holds(&self, round: Round, digest: Digest48, fits: Fits<P>) -> BoxFuture<'static, bool>;

    /// Takes a block that was proposed in this round. Consensus tests it like any other.
    fn take(&self, round: Round, block: Block<P>) -> BoxFuture<'static, ()>;
}

/// Marshal, and the newest finalizations that consensus has reported to it.
#[derive(Clone)]
pub(crate) struct Store<P: PublicKey, S: Scheme<Digest48, PublicKey = P>> {
    marshal: Mailbox<S, Standard<Block<P>>>,
    recent: Arc<Mutex<VecDeque<Finalization<S, Digest48>>>>,
}

impl<P: PublicKey, S: Scheme<Digest48, PublicKey = P>> Store<P, S> {
    pub(crate) fn new(marshal: Mailbox<S, Standard<Block<P>>>) -> Self {
        Store { marshal, recent: Arc::default() }
    }
}

impl<P: PublicKey, S: Scheme<Digest48, PublicKey = P>> Reporter for Store<P, S> {
    type Activity = Activity<S, Digest48>;

    fn report(&mut self, activity: Self::Activity) -> Feedback {
        if let Activity::Finalization(finalization) = activity {
            let mut recent = self.recent.lock();
            recent.push_front(finalization);
            recent.truncate(16);
        }
        Feedback::Ok
    }
}

impl<P: PublicKey, S: Scheme<Digest48, PublicKey = P>> Store<P, S> {
    async fn keep(mut self, round: Round, block: Digested<Block<P>>) {
        let digest = block.digest();
        let _ = self.marshal.verified(round, block).await;
        // Its finalization may have come first, and a final block above it may wait for it.
        let own = self.recent.lock().iter().find(|held| held.proposal.payload == digest).cloned();
        if let Some(finalization) = own {
            self.marshal.report(Activity::Finalization(finalization));
        }
        if let Some((height, _)) = self.marshal.get_info(Identifier::Latest).await
            && let Some(finalization) = self.marshal.get_finalization(height).await
        {
            self.marshal.report(Activity::Finalization(finalization));
        }
    }
}

impl<P: PublicKey, S: Scheme<Digest48, PublicKey = P>> Blocks<P> for Store<P, S> {
    fn holds(&self, round: Round, digest: Digest48, fits: Fits<P>) -> BoxFuture<'static, bool> {
        let store = self.clone();
        async move {
            // A block in the buffer of broadcasts can be pushed out by its sender.
            let Some(block) = store.marshal.get_block(&digest).await else { return false };
            if fits(block.inner()) {
                store.keep(round, block).await;
            }
            true
        }
        .boxed()
    }

    fn take(&self, round: Round, block: Block<P>) -> BoxFuture<'static, ()> {
        let digest = block.digest();
        self.clone().keep(round, Digested::precomputed(block, digest)).boxed()
    }
}

/// How an epoch's votes and certificates are formed around a party in the term's committee.
pub trait Form<P: PublicKey, B: Backend>: Clone + Send + Sync + 'static {
    /// The number under which genesis names this form. Lists with no service have 0.
    const NAME: u32;
    /// Whether the form runs only on a chain with distinct extra bytes. A form that wraps another copies it.
    const DISTINCT: bool = false;
    /// Whether the form runs only under `Params::addressed`. A form that wraps another copies it.
    const ADDRESSED: bool = false;

    /// The certificate scheme.
    type Scheme: Scheme<Digest48, PublicKey = P>;
    /// The elector.
    type Elector: elector::Config<Self::Scheme>;

    /// The scheme of `epoch` as seen from `party`.
    fn scheme(&self, epoch: Epoch, party: Party<P, B>) -> Self::Scheme;

    /// The elector of `epoch`.
    fn elector(&self, epoch: Epoch) -> Self::Elector;

    /// The list that a certificate holds, for light clients.
    fn list(certificate: &<Self::Scheme as Verifier>::Certificate) -> Option<Bytes>;

    // A form that keeps records in blocks overrides the calls below.

    /// The scheme under which certificates of `epoch` are stored and fetched after finality.
    fn stored(&self, epoch: Epoch, party: Party<P, B>) -> Self::Scheme {
        self.scheme(epoch, party)
    }

    /// Whether the engine of `epoch` can start. The node asks again on each tick.
    fn ready(&self, _epoch: Epoch) -> bool {
        true
    }

    /// The bytes that go with a vote key, from the secret of the service that was drawn beside it.
    fn extra(&self, _service: &Seed) -> Bytes {
        Bytes::new()
    }

    /// Whether such bytes are well formed. It is asked of genesis, and of each post and mark in messages
    /// and blocks.
    fn extra_valid(&self, _extra: &[u8]) -> bool {
        true
    }

    /// The head of the payload of a new block, or `None` if the node cannot propose.
    fn build(&self, _context: &Context<Digest48, P>, _parent: &Header) -> Option<Bytes> {
        Some(Bytes::new())
    }

    /// The node has built this block as leader.
    fn proposes(&self, _context: &Context<Digest48, P>, _block: &Block<P>) {}

    /// Whether the block may stand on its parent, which passed before. It reads the chain alone.
    fn step(&self, _block: &Digested<Block<P>>, _after: &State<P>) -> bool {
        true
    }

    /// The voter's own tests of a block that passed `step`. They may wait.
    fn holds(&self, _context: &Context<Digest48, P>, _block: &Block<P>) -> BoxFuture<'static, bool> {
        ready(true).boxed()
    }

    /// The label that a turn to `next` carries on a labelled chain. The call starts the work, and comes first
    /// when the quiet heights begin. The node awaits it for genesis and for turns on certified parents alone.
    fn label(&self, _next: Committee) -> BoxFuture<'static, Label> {
        ready([0; 64]).boxed()
    }

    /// The same label, for a turn on the certified block of the round `parent`. Honest leaders propose on the
    /// block of the highest round, so its label is needed first.
    fn label_on(&self, next: Committee, _parent: Round) -> BoxFuture<'static, Label> {
        self.label(next)
    }

    /// The node has taken a final block, and acknowledges it when this ends.
    fn finalized(
        &self,
        _block: &Digested<Block<P>>,
        _after: &State<P>,
        _held: Held,
    ) -> BoxFuture<'static, ()> {
        ready(()).boxed()
    }

    /// The node starts on an empty chain store. A form whose records belong to that store forgets them here.
    fn fresh(&self) {}

    /// The node opens its store of blocks to the form.
    fn attach(&self, _blocks: Arc<dyn Blocks<P>>) {}

    /// The node starts. `origin` is the payload of the turn from which it began, or nothing.
    fn resume(
        &self,
        _tip: &Header,
        _state: &State<P>,
        _origin: &Bytes,
        _held: Held,
    ) -> BoxFuture<'static, ()> {
        ready(()).boxed()
    }

    /// The node halts, or starts on a dead chain store, and takes no further block. A form with secrets erases them
    /// here. The node waits for this before its keys settle. After a crash `resume` can follow on the same stores.
    fn halts(&self) -> BoxFuture<'static, ()> {
        ready(()).boxed()
    }
}

/// Lists alone, with leaders in turn.
#[derive(Clone, Debug)]
pub struct Lists;

impl<P: PublicKey, B: Backend> Form<P, B> for Lists {
    const NAME: u32 = 0;

    type Scheme = simplex::Scheme<P, B>;
    type Elector = InTurn;

    fn scheme(&self, _: Epoch, party: Party<P, B>) -> Self::Scheme {
        simplex::Scheme::new(party)
    }

    fn elector(&self, _: Epoch) -> Self::Elector {
        InTurn::default()
    }

    fn list(certificate: &List) -> Option<Bytes> {
        Some(certificate.bytes().clone())
    }
}

/// The schemes under which marshal checks certificates. They hold no secret, and an epoch gets one only once
/// the node knows its voters.
pub(crate) struct Verifiers<S> {
    by_epoch: Arc<Mutex<BTreeMap<Epoch, Arc<S>>>>,
}

// Written out, because a derive would ask for `S: Clone`.
impl<S> Clone for Verifiers<S> {
    fn clone(&self) -> Self {
        Self { by_epoch: Arc::clone(&self.by_epoch) }
    }
}

impl<S> Verifiers<S> {
    pub(crate) fn new() -> Self {
        Self { by_epoch: Arc::new(Mutex::new(BTreeMap::new())) }
    }

    /// Adds `epoch`, and keeps the two epochs before it.
    pub(crate) fn insert(&self, epoch: Epoch, scheme: S) {
        let mut schemes = self.by_epoch.lock();
        schemes.retain(|held, _| held.get() + 2 >= epoch.get());
        schemes.insert(epoch, Arc::new(scheme));
    }
}

impl<S: certificate::Scheme> certificate::Provider for Verifiers<S> {
    type Scope = Epoch;
    type Scheme = S;

    fn scoped(&self, epoch: Epoch) -> Option<Scoped<S>> {
        let scheme = Arc::clone(self.by_epoch.lock().get(&epoch)?);
        Some(Scoped::scheme(scheme))
    }
}
