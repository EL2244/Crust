//! The application under consensus: it builds blocks and tests them against the rules.

use crate::block::Block;
use crate::form::Form;
use crate::pool;
use crate::rules::{Item, Members, Params, State, committee};
use bytes::Bytes;
use chain_core::header::{epoch, is_last};
use chain_core::label::Label;
use chain_scheme::{Backend, Digest48};
use commonware_actor::Feedback;
use commonware_consensus::{
    Application, Reporter,
    marshal::{
        ancestry::Ancestry,
        core::{DigestFallback, Mailbox},
        standard::Standard,
    },
    simplex::types::{Activity, Context},
    types::Round,
};
use commonware_cryptography::{Digested, Digestible, PublicKey};
use commonware_runtime::{
    Clock, Handle, Metrics, Spawner, Supervisor,
    telemetry::metrics::{
        MetricsExt as _,
        histogram::{Buckets, Timed},
    },
};
use commonware_utils::sync::Mutex;
use futures::{StreamExt, future::BoxFuture};
use std::{
    collections::{BTreeMap, HashMap},
    marker::PhantomData,
    mem::replace,
    sync::Arc,
};

/// The most states that are kept. Others are computed again from the newest final block.
const STATES: usize = 64;

struct Shared<P: PublicKey> {
    /// The height of the newest final block that the node has taken.
    tip: u64,
    /// The states after that block and after valid blocks above it.
    states: HashMap<Digest48, (u64, State<P>)>,
    /// Items that wait for a block.
    pool: Vec<Item<P>>,
}

/// What the node and the application share.
#[derive(Clone)]
pub(crate) struct Ledger<P: PublicKey>(Arc<Mutex<Shared<P>>>);

impl<P: PublicKey> Ledger<P> {
    pub(crate) fn new() -> Self {
        Ledger(Arc::new(Mutex::new(Shared { tip: 0, states: HashMap::new(), pool: Vec::new() })))
    }

    /// The state after the block with this digest, if it is known.
    pub(crate) fn state(&self, digest: &Digest48) -> Option<State<P>> {
        self.0.lock().states.get(digest).map(|(_, state)| state.clone())
    }

    /// Takes a final block: lower states go, and so do items that can no longer count.
    pub(crate) fn finalize(
        &self,
        params: &Params,
        height: u64,
        digest: Digest48,
        state: &State<P>,
        turn: bool,
    ) {
        let mut shared = self.0.lock();
        shared.tip = height;
        shared.states.retain(|_, (at, _)| *at > height);
        shared.states.insert(digest, (height, state.clone()));
        pool::prune(&mut shared.pool, params, state, turn);
    }

    /// Whether the pool holds an item for the same place, or a change with at least that number.
    pub(crate) fn holds(&self, item: &Item<P>) -> bool {
        pool::holds(&self.0.lock().pool, item)
    }

    /// Adds a valid item. A change replaces a waiting one.
    pub(crate) fn offer(&self, item: Item<P>) {
        pool::offer(&mut self.0.lock().pool, item);
    }

    /// Drops the ready marks, which belong to one change.
    pub(crate) fn drop_marks(&self) {
        pool::drop_marks(&mut self.0.lock().pool);
    }
}

/// Whether the extra bytes of `item` are well formed.
pub(crate) fn formed<P: PublicKey, B: Backend>(form: &impl Form<P, B>, item: &Item<P>) -> bool {
    match item {
        Item::Post { extra, .. } | Item::Ready { extra, .. } => form.extra_valid(extra),
        Item::Change { .. } => true,
    }
}

/// The form's tests of a block that has passed the rules.
pub(crate) fn passes<P: PublicKey, B: Backend>(
    form: &impl Form<P, B>,
    block: &Digested<Block<P>>,
    after: &State<P>,
) -> bool {
    block.inner().items().iter().all(|item| formed(form, item)) && form.step(block, after)
}

/// The application. Its payload is filler of a set size.
pub(crate) struct App<P: PublicKey, B, F> {
    form: F,
    params: Params,
    payload: usize,
    ledger: Ledger<P>,
    types: PhantomData<fn() -> B>,
}

impl<P: PublicKey, B, F: Clone> Clone for App<P, B, F> {
    fn clone(&self) -> Self {
        let (form, ledger) = (self.form.clone(), self.ledger.clone());
        App { form, params: self.params, payload: self.payload, ledger, types: PhantomData }
    }
}

/// The state after a block, or why there is none.
enum Resolved<P: PublicKey> {
    State(State<P>),
    Invalid,
    /// The block lies at or below a final height on another branch, or its ancestors are out of reach.
    Unknown,
}

impl<P: PublicKey, B: Backend, F: Form<P, B>> App<P, B, F> {
    pub(crate) fn new(form: F, params: Params, payload: usize, ledger: Ledger<P>) -> Self {
        App { form, params, payload, ledger, types: PhantomData }
    }

    /// The label that a block which names `named` must carry.
    fn label(&self, named: Option<&Members<P>>) -> Option<BoxFuture<'static, Label>> {
        let next = committee(&self.params, named.filter(|_| self.params.labelled)?)?;
        Some(self.form.label(next))
    }

    /// The state after the first block of `ancestry`. It walks down to a block whose state is known,
    /// and tests each block on the way up.
    async fn resolve(&self, mut ancestry: impl Ancestry<Block<P>>) -> Resolved<P> {
        let mut above = Vec::new();
        let (mut parent, mut state) = loop {
            let Some(block) = ancestry.next().await else { return Resolved::Unknown };
            if let Some(state) = self.ledger.state(&block.digest()) {
                break (block, state);
            }
            if block.inner().header().height <= self.ledger.0.lock().tip {
                // A block that the walk has passed may have become final meanwhile.
                let known = |block: &Digested<Block<P>>| self.ledger.state(&block.digest());
                let Some(at) = above.iter().position(|block| known(block).is_some()) else {
                    return Resolved::Unknown;
                };
                above.truncate(at + 1);
                let block = above.pop().expect("the block is there");
                let Some(state) = known(&block) else { return Resolved::Unknown };
                break (block, state);
            }
            above.push(block);
        };
        while let Some(block) = above.pop() {
            let inner = block.inner();
            let (low, high) = (parent.inner().header(), inner.header());
            match state.step(&self.params, low, high, inner.items(), inner.named(), inner.extras()) {
                Some(next) if passes(&self.form, &block, &next) => state = next,
                _ => return Resolved::Invalid,
            }
            if self.params.labelled && !high.is_turn() && self.params.room(high.height + 1) == 0 {
                let ending = epoch(self.params.length, high.height + 1);
                drop(self.label(state.turn(&self.params, ending).as_ref()));
            }
            let mut shared = self.ledger.0.lock();
            if shared.states.len() >= STATES {
                let tip = shared.tip;
                shared.states.retain(|_, (at, _)| *at == tip);
            }
            if high.height > shared.tip {
                shared.states.insert(block.digest(), (high.height, state.clone()));
            }
            drop(shared);
            parent = block;
        }
        Resolved::State(state)
    }

    /// Awaits the label of the turn at `height` on the first block of `ancestry`, the block of `round`.
    async fn await_turn(&self, ancestry: impl Ancestry<Block<P>>, height: u64, round: Round) {
        let named = match self.resolve(ancestry).await {
            Resolved::State(state) => state.turn(&self.params, epoch(self.params.length, height)),
            _ => None,
        };
        if let Some(next) = named.and_then(|named| committee(&self.params, &named)) {
            self.form.label_on(next, round).await;
        }
    }
}

/// Awaits the label of a turn as soon as consensus certifies its parent, in any view. A voter that was not shown
/// this parent would else ask for the label only in the view of the turn.
pub(crate) struct Parents<E, P: PublicKey, B: Backend, F: Form<P, B>> {
    context: Arc<E>,
    app: App<P, B, F>,
    marshal: Mailbox<F::Scheme, Standard<Block<P>>>,
    fetches: Timed,
    /// One task for each certified block, from the last final one on. Each engine has a list of its own.
    tasks: Arc<Mutex<Option<Tasks>>>,
}

type Tasks = BTreeMap<Round, Handle<()>>;

impl<E: Metrics, P: PublicKey, B: Backend, F: Form<P, B>> Parents<E, P, B, F> {
    pub(crate) fn new(
        context: E,
        app: App<P, B, F>,
        marshal: Mailbox<F::Scheme, Standard<Block<P>>>,
    ) -> Self {
        let fetches = context.histogram("fetch_duration", "seconds to fetch an ancestor", Buckets::LOCAL);
        Parents {
            context: Arc::new(context),
            app,
            marshal,
            fetches: Timed::new(fetches),
            tasks: Arc::new(Mutex::new(Some(Tasks::new()))),
        }
    }

    /// Ends all tasks when the node leaves an epoch, since each keeps its request for a label alive. The list
    /// closes, so a late report of the engine that has ended starts no task.
    pub(crate) async fn leave(&mut self) {
        let ended = replace(&mut self.tasks, Arc::new(Mutex::new(Some(Tasks::new())))).lock().take();
        for task in ended.unwrap_or_default().into_values() {
            task.abort();
            let _ = task.await;
        }
    }
}

impl<E, P: PublicKey, B: Backend, F: Form<P, B>> Clone for Parents<E, P, B, F> {
    fn clone(&self) -> Self {
        let (context, app, marshal) = (self.context.clone(), self.app.clone(), self.marshal.clone());
        Parents { context, app, marshal, fetches: self.fetches.clone(), tasks: self.tasks.clone() }
    }
}

impl<E: Spawner + Supervisor + Clock, P: PublicKey, B: Backend, F: Form<P, B>> Reporter
    for Parents<E, P, B, F>
{
    type Activity = Activity<F::Scheme, Digest48>;

    fn report(&mut self, activity: Self::Activity) -> Feedback {
        let (round, digest) = match &activity {
            Activity::Certification(held) => (held.proposal.round, held.proposal.payload),
            Activity::Finalization(held) => (held.proposal.round, held.proposal.payload),
            _ => return Feedback::Ok,
        };
        let mut tasks = self.tasks.lock();
        let Some(tasks) = tasks.as_mut() else { return Feedback::Ok };
        if matches!(activity, Activity::Finalization(_)) {
            let open = tasks.split_off(&round);
            replace(tasks, open).values().for_each(Handle::abort);
        }
        if tasks.contains_key(&round) {
            return Feedback::Ok;
        }
        let (clock, app, marshal) = (self.context.clone(), self.app.clone(), self.marshal.clone());
        let fetches = self.fetches.clone();
        let task = self.context.child("parent").spawn(move |_| async move {
            let Ok(parent) = marshal.subscribe_by_digest(digest, DigestFallback::Wait).await else { return };
            let above = parent.inner().header().height.checked_add(1);
            // The wait for a label can be long, so the task keeps no block.
            drop(parent);
            if let Some(height) = above.filter(|height| is_last(app.params.length, *height))
                && let Some(ancestry) = marshal.ancestry(clock, (DigestFallback::Wait, digest), fetches).await
            {
                app.await_turn(ancestry, height, round).await;
            }
        });
        tasks.insert(round, task);
        Feedback::Ok
    }
}

impl<E, P, B, F> Application<E> for App<P, B, F>
where
    E: Send + 'static,
    P: PublicKey,
    B: Backend,
    F: Form<P, B>,
{
    type SigningScheme = F::Scheme;
    type Context = Context<Digest48, P>;
    type Block = Block<P>;
    type Input = ();

    async fn propose(
        &mut self,
        (_, context): (E, Self::Context),
        ancestry: impl Ancestry<Block<P>>,
        _: (),
    ) -> Option<Digested<Block<P>>> {
        let parent = ancestry.clone().next().await?;
        let Resolved::State(before) = self.resolve(ancestry).await else { return None };
        let mut state = before.clone();
        let (params, height) = (&self.params, parent.inner().header().height + 1);
        let domain = state.term.domain;
        let (mut items, mut named) = (Vec::new(), None);
        if is_last(params.length, height) {
            named = state.turn(params, epoch(params.length, height));
        } else {
            let waiting = self.ledger.0.lock().pool.clone();
            items = pool::fill(params, &mut state, height, &waiting);
        }
        let mut filler = vec![0; self.payload];
        let view = context.round.view().get().to_be_bytes();
        let head = view.len().min(filler.len());
        filler[..head].copy_from_slice(&view[..head]);
        let payload = [&self.form.build(&context, parent.inner().header())?[..], &filler].concat();
        if payload.len() > params.max_payload {
            return None;
        }
        let extras = named.as_ref().map_or(Vec::new(), |next| state.extras_of(params, next));
        let named = (named, extras);
        let block = Block::with_extras(
            params,
            height,
            parent.digest().0,
            domain,
            items,
            named,
            Bytes::from(payload),
        )?;
        let block = match self.label(block.named()) {
            Some(label) => block.labelled(label.await),
            None => block,
        };
        // Consensus does not ask a leader to verify its own block, so it passes the test here.
        let (low, high) = (parent.inner().header(), block.header());
        let after = before.step(params, low, high, block.items(), block.named(), block.extras())?;
        let digest = block.digest();
        let block = Digested::precomputed(block, digest);
        passes(&self.form, &block, &after).then_some(())?;
        self.form.proposes(&context, block.inner());
        Some(block)
    }

    async fn verify(&mut self, (_, context): (E, Self::Context), ancestry: impl Ancestry<Block<P>>) -> bool {
        let Some(block) = ancestry.clone().next().await else { return futures::future::pending().await };
        match self.resolve(ancestry).await {
            Resolved::State(_) => {
                let due = match self.label(block.inner().named()) {
                    Some(label) => Some(label.await),
                    None => None,
                };
                due == block.inner().label().map(|(label, _)| label)
                    && self.form.holds(&context, block.inner()).await
            }
            Resolved::Invalid => false,
            // No verdict is owed: consensus has passed this height, or is shutting down.
            Resolved::Unknown => futures::future::pending().await,
        }
    }
}
