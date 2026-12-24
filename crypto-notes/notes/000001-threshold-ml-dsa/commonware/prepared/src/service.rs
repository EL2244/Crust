//! The form of a chain of terms whose epochs read prepared tables.

use crate::actor::Actor;
use crate::board::{Board, Entry, Record, Roots, max_entry};
use crate::fields::{Fields, Opened, Prepared};
use crate::hash;
use crate::journal::{self, Journal, Pick};
use crate::{FromTable, WithSeed};
use bytes::Bytes;
use chain_core::{
    committee::faults,
    header::{Header, epoch, is_last},
};
use chain_epochs::{
    Block, Form, Params,
    form::{Blocks, Held},
    rules::{Item, Members, State},
    store::Seed,
};
use chain_scheme::{Backend, Digest48, Party, simplex};
use chain_seeded::{Pair, pair};
use commonware_codec::{Decode, Encode};
use commonware_consensus::{
    simplex::types::Context,
    types::{Epoch, Round, View},
};
use commonware_cryptography::{Digested, Digestible, PublicKey};
use commonware_p2p::{Blocker, Receiver, Sender};
use commonware_runtime::{Clock, Handle, Metrics, Spawner, Storage, Supervisor};
use commonware_utils::{
    channel::{mpsc, oneshot},
    sync::{Mutex, MutexGuard},
};
use futures::future::{BoxFuture, FutureExt, pending, ready};
use rand_core::CryptoRng;
use std::{
    collections::{BTreeMap, HashMap},
    sync::{Arc, atomic::Ordering::SeqCst},
    time::Duration,
};
use varve::{
    Identity, Listing, Plan, Setup, Voter, ext, field,
    setup::{MAX_PARTIES, TAIL, WIDTH},
    wire::{CAPSULE, Digest},
};
use varve_keys::Key;
use zeroize::Zeroizing;

/// The bytes that go with a vote key: an ML-DSA-65 key for sessions and an ML-KEM-1024 key.
pub const LISTING: usize = chain_core::KEY + CAPSULE;

/// The keys for sessions, from the secret that is drawn, stored and erased beside a vote key.
pub fn identity(seed: &[u8; 32]) -> (Identity, Bytes) {
    ct::wiped!(16384, {
        let signing = Zeroizing::new(hash::signing(seed));
        let secret = Zeroizing::new(hash::secret(seed));
        let (identity, listing) = Identity::new(&signing, &secret).expect("key generation ends");
        let mut bytes = listing.verifying;
        bytes.extend_from_slice(&listing.encapsulation);
        (identity, Bytes::from(bytes))
    })
}

/// Whether the bytes have the form of a listing, with two keys that a set-up takes.
fn listing_valid(extra: &[u8]) -> bool {
    extra.len() == LISTING
        && ext::kem_key_valid(&extra[chain_core::KEY..])
        && ext::lasting_key(&extra[..chain_core::KEY]).is_some()
}

/// The two keys of each listing.
fn split(listings: &[Bytes]) -> Option<Vec<Listing>> {
    let (mut out, mut whole) = (Vec::new(), true);
    for i in 0..listings.len() {
        let bytes: &[u8] = &listings[i];
        whole = whole && bytes.len() >= chain_core::KEY;
        if whole {
            let (verifying, encapsulation) = (&bytes[..chain_core::KEY], &bytes[chain_core::KEY..]);
            out.push(Listing { verifying: verifying.to_vec(), encapsulation: encapsulation.to_vec() });
        }
    }
    if whole { Some(out) } else { None }
}

/// The set-up for `epoch`, made under the domain of the epoch before it.
pub fn setup(plan: Plan, domain: &Digest, epoch: u64, listings: &[Bytes]) -> Option<Setup> {
    let mut name = [0; 32];
    name[..16].copy_from_slice(&domain[..16]);
    name[16..24].copy_from_slice(&epoch.to_be_bytes());
    Setup::new(&name, plan, &split(listings)?)
}

/// The most bytes of a table with its join list, among n members at most.
fn largest(plan: &Plan, n: usize) -> usize {
    let f = faults(n);
    let entries = WIDTH * n * plan.rows() + plan.pairs_len() * f * (2 * f + 1);
    field::packed_len(entries) + plan.rows() + CAPSULE * (f * (2 * f + 1) + 5 * n)
}

/// Whether this height is the last one before the quiet heights.
fn opens(params: &Params, height: u64) -> bool {
    params.room(height) > 0 && params.room(height + 1) == 0
}

/// The most bytes of the head of a payload, where `room` bounds the entries, or one alone exceeds it.
pub fn max_record(members: usize, room: usize) -> usize {
    1024 + room.max(max_entry(members))
}

/// The settings. The parameters, the plan and the window are constants of the chain.
#[derive(Clone)]
pub struct Config<P> {
    /// The node's identity.
    pub me: P,
    /// The constants of the chain of terms. A session runs in the quiet heights, which leave at
    /// least two heights of the epoch, and `extra` is [`LISTING`].
    pub params: Params,
    /// The views of an epoch that get seeds and keys.
    pub plan: Plan,
    /// The heights until a deadline. Half of them must bring an honest entry into a final block, and
    /// must cover the streams of a stage and one step.
    pub window: u64,
    /// The bytes of entries that a leader puts in a block.
    pub room: usize,
    /// The step of the actor's clock, at least two delays of the network.
    pub tick: Duration,
    /// The time for which a voter holds its vote on a block while a session runs. It gives heights a
    /// least distance in time, and may be zero.
    pub pace: Duration,
    /// The time after which a member erases its part in a session that has not ended. It is the same
    /// for all, and covers the quiet heights with a timeout for each view.
    pub lifetime: Duration,
    /// The prefix of the partitions for the board and the tables. The board stays when the chain store is emptied.
    pub partition: String,
}

/// An epoch's set-up, roots and members.
#[derive(Clone)]
pub(crate) struct Coming<P> {
    pub setup: Arc<Setup>,
    pub roots: Roots,
    pub names: Arc<Vec<P>>,
}

#[allow(clippy::large_enum_variant)]
pub(crate) enum Request<P: PublicKey> {
    Stored(oneshot::Sender<Option<Vec<u8>>>),
    Named(u64, Coming<P>, oneshot::Sender<()>),
    Pause(oneshot::Sender<bool>),
    Attach(Arc<dyn Blocks<P>>),
    /// The node votes, among these voters, for the block with this height, view, digest and encoding.
    Voted(Arc<Vec<P>>, u64, u64, Digest, Bytes),
    Final {
        after: After<P>,
        joins: Option<(u16, Arc<Identity>)>,
        store: Option<Vec<u8>>,
        reply: oneshot::Sender<()>,
    },
    Halt(oneshot::Sender<()>),
}

#[derive(Clone)]
pub(crate) struct After<P> {
    pub height: u64,
    pub board: Board,
    /// The parties of the session.
    pub names: Arc<Vec<P>>,
    /// The voters on the next height.
    pub voters: Arc<Vec<P>>,
}

fn list<P: PublicKey>(members: &Members<P>) -> Arc<Vec<P>> {
    Arc::new(members.iter().cloned().collect())
}

pub(crate) struct Inner<P: PublicKey> {
    boards: HashMap<Digest, After<P>>,
    journal: Journal,
    roots: BTreeMap<u64, Roots>,
    /// The newest set-up, with its domain, epoch and listings.
    #[allow(clippy::type_complexity)]
    setup: Option<((Digest, u64, Vec<Bytes>), Arc<Setup>)>,
    identities: BTreeMap<u64, (u16, Arc<Identity>)>,
    /// The first valid entry for each open place.
    pub pool: Vec<Entry>,
    #[cfg(feature = "mocks")]
    pub cheat: Option<Arc<dyn crate::mocks::Cheat>>,
    #[cfg(feature = "mocks")]
    blocks: Option<Arc<dyn Blocks<P>>>,
    pub tables: BTreeMap<u64, Arc<Prepared>>,
    /// The join lists that give the runs of these tables.
    pub joins: BTreeMap<u64, Bytes>,
    pub keys: BTreeMap<u64, Arc<Vec<Option<Key>>>>,
}

impl<P: PublicKey> Inner<P> {
    /// Whether the pool holds an entry for this place. Roots share one place.
    pub(crate) fn holds(&self, entry: &Entry) -> bool {
        crate::desk::gate::pooled(&self.pool, entry)
    }

    pub(crate) fn offer(&mut self, entry: &Entry) {
        if !self.holds(entry) {
            self.pool.push(entry.clone());
        }
    }
}

#[derive(Clone)]
pub(crate) struct Shared<P: PublicKey>(Arc<Mutex<Inner<P>>>);

impl<P: PublicKey> Shared<P> {
    pub(crate) fn new() -> Self {
        Shared(Arc::new(Mutex::new(Inner {
            boards: HashMap::new(),
            journal: Journal::new(0, Board::default().to_bytes(), 0),
            roots: BTreeMap::new(),
            setup: None,
            identities: BTreeMap::new(),
            pool: Vec::new(),
            #[cfg(feature = "mocks")]
            cheat: None,
            #[cfg(feature = "mocks")]
            blocks: None,
            tables: BTreeMap::new(),
            joins: BTreeMap::new(),
            keys: BTreeMap::new(),
        })))
    }

    pub(crate) fn lock(&self) -> MutexGuard<'_, Inner<P>> {
        self.0.lock()
    }
}

/// Lists with Varve, as a form of `chain-epochs`, and the handle to seeds and keys.
#[derive(Clone)]
pub struct Service<P: PublicKey, const H: usize> {
    config: Config<P>,
    shared: Shared<P>,
    opened: Opened,
    actor: mpsc::UnboundedSender<Request<P>>,
}

/// Starts the actor on a channel of its own. The handle ends when it stops.
pub fn start<E, P, const H: usize>(
    context: E,
    config: Config<P>,
    blocker: impl Blocker<PublicKey = P>,
    channel: (impl Sender<PublicKey = P>, impl Receiver<PublicKey = P>),
) -> (Service<P, H>, Handle<()>)
where
    E: Spawner + Supervisor + Clock + Storage + Metrics + CryptoRng,
    P: PublicKey,
{
    let params = &config.params;
    assert!(params.extra == LISTING, "listings go with the vote keys");
    assert!(params.quiet + 2 <= params.length, "an epoch has heights before the quiet ones");
    assert!(params.max_members <= MAX_PARTIES.min(3 * H), "fields have room for f + 1 helpers");
    assert!(params.max_payload >= max_record(params.max_members, config.room), "a payload holds a record");
    assert!(config.window >= 2, "a window has two halves");
    assert!(!params.distinct, "a copied listing must not keep a post out");
    assert!(
        largest(&config.plan, params.max_members) < 1 << 31,
        "the largest table fits the code of fragments"
    );
    // An epoch has as many views as heights or more, so each keyed view is passed before it ends.
    let last = config.plan.keyed(config.plan.count.saturating_sub(1)) as u64;
    assert!(config.plan.count == 0 || last <= params.length, "keyed views lie within the epoch");
    let shared = Shared::new();
    let (actor, requests) = mpsc::unbounded_channel();
    let service =
        Service { config: config.clone(), shared: shared.clone(), opened: Opened::default(), actor };
    (service, context.spawn(move |context| Actor::run(context, config, shared, blocker, channel, requests)))
}

/// The record at the head of a payload.
pub fn record(payload: &Bytes) -> Option<Record> {
    Record::from_head(payload)
}

impl<P: PublicKey, const H: usize> Service<P, H> {
    /// Makes this node cheat, in tests.
    #[cfg(feature = "mocks")]
    pub fn cheat(&self, cheat: Option<Arc<dyn crate::mocks::Cheat>>) {
        self.shared.lock().cheat = cheat;
    }

    /// Whether the node's store holds this block, in tests.
    #[cfg(feature = "mocks")]
    pub async fn holds_block(&self, digest: Digest48) -> bool {
        let blocks = self.shared.lock().blocks.clone();
        let round = Round::new(Epoch::new(0), View::new(0));
        blocks.expect("the node has started").holds(round, digest, Box::new(|_| false)).await
    }

    /// The seed of a recent round, from a side half that passed.
    pub fn seed(&self, round: Round) -> Option<[u8; 32]> {
        Some(self.opened.get(round)?.0)
    }

    /// The table of the running or the next epoch.
    pub fn table(&self, epoch: u64) -> Option<Arc<Prepared>> {
        self.shared.lock().tables.get(&epoch).cloned()
    }

    /// The key of a keyed view, once a final block names its root.
    pub fn key(&self, round: Round) -> Option<Key> {
        let rank = self.config.plan.rank(usize::try_from(round.view().get()).ok()?)?;
        self.shared.lock().keys.get(&round.epoch().get())?[rank].clone()
    }

    /// The decapsulation key of a recent keyed view that has opened.
    pub fn unlock(&self, round: Round) -> Option<varve_keys::Opened> {
        let (key, (_, tail)) = (self.key(round)?, self.opened.get(round)?);
        let value = [vec![0; WIDTH], field::unpack(&tail, TAIL)?].concat();
        key.open(&key.released(&value)?)
    }

    /// The members of the epoch after the one that holds `height`, as the quiet heights fix them.
    fn coming(&self, height: u64, state: &State<P>) -> Option<(Arc<Setup>, Members<P>, Vec<Bytes>)> {
        let (params, at) = (&self.config.params, epoch(self.config.params.length, height));
        let (members, listings) = match state.turn(params, at) {
            Some(next) => (next.clone(), state.extras_of(params, &next)),
            None => (state.term.members.clone(), state.term.extras.clone()),
        };
        // Rival blocks in a row that open the same session share its set-up.
        let key = (state.term.domain, at, listings);
        if let Some((_, setup)) = self.shared.lock().setup.as_ref().filter(|(known, _)| *known == key) {
            return Some((setup.clone(), members, key.2));
        }
        let Some(setup) = setup(self.config.plan, &key.0, at + 1, &key.2).map(Arc::new) else {
            tracing::warn!(epoch = at + 1, "no session: the plan or the size of the committee does not fit");
            return None;
        };
        self.shared.lock().setup = Some((key.clone(), setup.clone()));
        Some((setup, members, key.2))
    }

    fn opens(&self, height: u64) -> bool {
        opens(&self.config.params, height)
    }

    /// Takes this node's keys for the sessions and votes of an epoch, if the chain lists them. The call `held`
    /// may leave a copy of their secret, so the frames are wiped.
    fn join(
        &self,
        epoch: u64,
        members: &Members<P>,
        listings: &[Bytes],
        held: Held,
    ) -> Option<(u16, Arc<Identity>)> {
        ct::wiped!(16384, {
            let at = members.position(&self.config.me)?;
            let (identity, listing) = identity(held(members.value(at)?).as_ref()?);
            if listings.get(at) != Some(&listing) {
                tracing::error!(epoch, "the chain lists other keys for this node's sessions");
                return None;
            }
            let mine = (at as u16 + 1, Arc::new(identity));
            self.shared.lock().identities.insert(epoch, mine.clone());
            Some(mine)
        })
    }

    /// The views and seeds that a block must show, or `None` if the node lacks a seed.
    fn shown(&self, context: &Context<Digest48, P>, built: bool) -> Option<Record> {
        let (epoch, view, parent) =
            (context.round.epoch(), context.round.view().get(), context.parent.0.get());
        let mut record = Record { view, parent, ..Record::default() };
        self.opened.pin(Round::new(epoch, context.parent.0), built);
        if self.shared.lock().tables.contains_key(&epoch.get()) {
            for view in record.seeded(&self.config.plan) {
                record.seeds.push(self.seed(Round::new(epoch, View::new(view)))?);
            }
        }
        Some(record)
    }

    fn ask<T: Send + 'static>(
        &self,
        request: impl FnOnce(oneshot::Sender<T>) -> Request<P>,
    ) -> BoxFuture<'static, T> {
        let (sender, receiver) = oneshot::channel();
        let _ = self.actor.send(request(sender));
        async move {
            match receiver.await {
                Ok(answer) => answer,
                Err(_) => pending().await,
            }
        }
        .boxed()
    }
}

impl<P: PublicKey, B: Backend, const H: usize> Form<P, B> for Service<P, H> {
    const NAME: u32 = 3;

    type Scheme = WithSeed<simplex::Scheme<P, B>, H>;
    type Elector = FromTable;

    fn scheme(&self, epoch: Epoch, party: Party<P, B>) -> Self::Scheme {
        let (members, shared) = (party.voters().participants().clone(), self.shared.lock());
        let side = match shared.tables.get(&epoch.get()) {
            None => Fields::empty(epoch, members, party.me()),
            Some(prepared) => {
                let Prepared { setup, table } = &**prepared;
                let (mine, joins) = (shared.identities.get(&epoch.get()), &shared.joins[&epoch.get()]);
                let voter =
                    mine.and_then(|(j, me)| Voter::on(setup, me, *j, &table.head, &table.capsules, joins));
                Fields::new(epoch, members, party.me(), prepared.clone(), voter, self.opened.clone())
                    .expect("the table was made for this committee")
            }
        };
        Pair::new(simplex::Scheme::new(party), side).expect("both halves have one committee")
    }

    fn elector(&self, _: Epoch) -> FromTable {
        FromTable::new(self.opened.clone())
    }

    fn list(certificate: &pair::Certificate<simplex::Scheme<P, B>, Fields<P, H>>) -> Option<Bytes> {
        Some(certificate.main.bytes().clone())
    }

    fn stored(&self, epoch: Epoch, party: Party<P, B>) -> Self::Scheme {
        let side = Fields::unchecked(epoch, party.voters().participants().clone());
        Pair::for_certificates(simplex::Scheme::new(party), side)
    }

    fn ready(&self, epoch: Epoch) -> bool {
        let shared = self.shared.lock();
        let named = shared.roots.get(&epoch.get()).is_some_and(|roots| roots.table.is_some());
        !named || shared.tables.contains_key(&epoch.get())
    }

    fn extra(&self, seed: &Seed) -> Bytes {
        identity(seed).1
    }

    fn extra_valid(&self, extra: &[u8]) -> bool {
        listing_valid(extra)
    }

    fn build(&self, context: &Context<Digest48, P>, parent: &Header) -> Option<Bytes> {
        if B::faulted().load(SeqCst) {
            return None;
        }
        #[cfg(feature = "mocks")]
        if self.shared.lock().cheat.as_ref().is_some_and(|cheat| cheat.mute()) {
            return None;
        }
        let (After { board, .. }, pool) = {
            let shared = self.shared.lock();
            (shared.boards.get(&parent.digest())?.clone(), shared.pool.clone())
        };
        let mut record = self.shown(context, true)?;
        let height = parent.height + 1;
        if is_last(self.config.params.length, height) {
            record.next = board.next();
        } else if let Some(session) = board.session {
            record.entries = session.fill(height, &pool, self.config.room);
            #[cfg(feature = "mocks")]
            if let Some(cheat) = &self.shared.lock().cheat {
                record.entries.retain(|entry| cheat.includes(entry));
            }
        }
        Some(record.to_bytes().into())
    }

    fn proposes(&self, context: &Context<Digest48, P>, block: &Block<P>) {
        let Some(parent) = self.shared.lock().boards.get(&block.header().parent).cloned() else { return };
        let (height, view) = (block.header().height, context.round.view().get());
        let _ =
            self.actor.send(Request::Voted(parent.voters, height, view, block.digest().0, block.encode()));
    }

    fn step(&self, block: &Digested<Block<P>>, after: &State<P>) -> bool {
        let header = block.inner().header();
        let parent = {
            let shared = self.shared.lock();
            if shared.boards.contains_key(&block.digest().0) {
                return true;
            }
            shared.boards.get(&header.parent).cloned()
        };
        let formed = block.inner().items().iter().all(|item| match item {
            Item::Post { extra, .. } | Item::Ready { extra, .. } => Form::<P, B>::extra_valid(self, extra),
            Item::Change { .. } => true,
        });
        let (Some(parent), Some(record), true) = (parent, record(block.inner().payload()), formed) else {
            return false;
        };
        let opens = if self.opens(header.height) { self.coming(header.height, after) } else { None };
        let names = opens.as_ref().map_or(parent.names, |(_, members, _)| list(members));
        let last = is_last(self.config.params.length, header.height);
        let opens = opens.map(|(setup, ..)| setup);
        let Some(board) = parent.board.step(self.config.window, header.height, last, opens, &record) else {
            return false;
        };
        let voters = if last { list(&after.term.members) } else { parent.voters };
        let height = header.height;
        self.shared.lock().boards.insert(block.digest().0, After { height, board, names, voters });
        true
    }

    fn holds(&self, context: &Context<Digest48, P>, block: &Block<P>) -> BoxFuture<'static, bool> {
        let Some(record) = record(block.payload()) else { return ready(false).boxed() };
        let parent = self.shared.lock().boards.get(&block.header().parent).cloned();
        let Some(parent) = parent else { return pending().boxed() };
        let Some(due) = self.shown(context, false) else { return pending().boxed() };
        let (height, view) = (block.header().height, record.view);
        if !record.shows(&due) {
            return ready(false).boxed();
        }
        let _ =
            self.actor.send(Request::Voted(parent.voters, height, view, block.digest().0, block.encode()));
        let runs = parent.board.session.is_some_and(|session| !session.done());
        if runs && !self.config.pace.is_zero() { self.ask(Request::Pause) } else { ready(true).boxed() }
    }

    fn finalized(&self, block: &Digested<Block<P>>, after: &State<P>, held: Held) -> BoxFuture<'static, ()> {
        let (height, length) = (block.inner().header().height, self.config.params.length);
        let coming = if self.opens(height) { self.coming(height, after) } else { None };
        let mine = coming
            .and_then(|(_, next, listings)| self.join(epoch(length, height) + 1, &next, &listings, held));
        if let Some(record) = record(block.inner().payload()) {
            self.opened.settle(Round::new(Epoch::new(epoch(length, height)), View::new(record.view)));
        }
        let mut shared = self.shared.lock();
        let taken = shared.boards[&block.digest().0].clone();
        let board = &taken.board;
        shared.boards.retain(|digest, after| after.height > height || *digest == block.digest().0);
        if is_last(length, height) {
            let next = epoch(length, height) + 1;
            shared.roots.insert(next, board.running);
            shared.roots.retain(|at, _| *at >= next);
            shared.identities.retain(|at, _| *at >= next);
            shared.tables.retain(|at, _| *at >= next);
            shared.joins.retain(|at, _| *at >= next);
            shared.keys.retain(|at, _| *at + 1 >= next);
        }
        let write = shared.journal.finalized(height, board.to_bytes());
        let mark = shared.journal.mark();
        let store = write.map(|(before, after)| (height, mark, before, after).encode().to_vec());
        let joins = mine.filter(|_| shared.journal.joins(height));
        drop(shared);
        self.ask(|reply| Request::Final { after: taken, joins, store, reply })
    }

    fn attach(&self, blocks: Arc<dyn Blocks<P>>) {
        #[cfg(feature = "mocks")]
        self.shared.lock().blocks.replace(blocks.clone());
        let _ = self.actor.send(Request::Attach(blocks));
    }

    /// # Panics
    ///
    /// Panics if the board is missing or does not fit, unless the tip is the block from which the node began.
    fn resume(&self, tip: &Header, state: &State<P>, origin: &Bytes, held: Held) -> BoxFuture<'static, ()> {
        let (term, height, digest) = (&state.term, tip.height, tip.digest());
        let running = epoch(self.config.params.length, height + 1);
        let before = if running == term.first_epoch { &term.origin.domain } else { &term.domain };
        let setup = setup(self.config.plan, before, running, &term.extras).map(Arc::new);
        self.join(running, &term.members, &term.extras, held);
        let coming = if self.config.params.room(height + 1) == 0 { self.coming(height, state) } else { None };
        let (names, voters) =
            (list(coming.as_ref().map_or(&term.members, |(_, next, _)| next)), list(&term.members));
        if let Some((_, members, listings)) = &coming {
            self.join(running + 1, members, listings, held);
        }
        let first =
            Board { running: record(origin).map(|record| record.next).unwrap_or_default(), session: None };
        let start = if origin.is_empty() { 0 } else { term.origin.height };
        let service = self.clone();
        async move {
            let stored = service.ask(Request::Stored).await.map(|bytes| {
                let any = ((), (), (..).into(), (..).into());
                <(u64, u64, Bytes, Bytes)>::decode_cfg(Bytes::from(bytes), &any).expect("the store decodes")
            });
            let session = coming.as_ref().map(|(setup, ..)| setup);
            let seen = stored.as_ref().map_or(0, |stored| stored.1);
            let picked = journal::pick(stored.as_ref().map(|stored| stored.0), height, start);
            let read = |bytes: Bytes| Board::from_bytes(&bytes, session).expect("the store decodes");
            let (at, board) = match (&picked, stored) {
                (Pick::Before, Some((at, _, before, _))) => (at, read(before)),
                (Pick::After, Some((at, _, _, after))) => (at, read(after)),
                (Pick::First, _) => (height, first),
                _ => panic!("the board does not fit: keep it, and start on an empty chain store"),
            };
            let bytes = board.to_bytes();
            let journal = Journal::new(at, bytes.clone(), seen);
            let record = (at, journal.mark(), bytes.clone(), bytes).encode().to_vec();
            let store = matches!(picked, Pick::First).then_some(record);
            let after = After { height, board, names, voters: voters.clone() };
            {
                let mut shared = service.shared.lock();
                shared.journal = journal;
                shared.roots.insert(running, after.board.running);
                shared.boards.insert(digest, after.clone());
            }
            if let Some(setup) = setup {
                let coming = Coming { setup, roots: after.board.running, names: voters };
                service.ask(|reply| Request::Named(running, coming, reply)).await;
            }
            service.ask(|reply| Request::Final { after, joins: None, store, reply }).await;
        }
        .boxed()
    }

    fn halts(&self) -> BoxFuture<'static, ()> {
        self.shared.lock().identities.clear();
        let (reply, left) = oneshot::channel();
        let _ = self.actor.send(Request::Halt(reply));
        // An actor that has stopped holds no secret, and a step that it began holds its own until it ends.
        left.map(drop).boxed()
    }
}

#[cfg(all(test, feature = "mocks", target_os = "linux"))]
mod tests {
    use super::*;
    use chain_scheme::VoteKey;
    use commonware_cryptography::{Signer, ed25519::PrivateKey};
    use std::{fs::File, hint::black_box, os::unix::fs::FileExt};

    static SEED: [u8; 32] = *b"these 32 bytes stand for a seed.";

    /// Whether eight bytes of the seed stay in the frames of f, which runs below some room.
    fn stays(f: &(dyn Fn() + Sync)) -> bool {
        #[inline(never)]
        fn below(f: &dyn Fn()) {
            let room = [0u8; 4096];
            black_box(&room);
            black_box(f)();
            black_box(&room);
        }
        let mut found = false;
        crate::leftovers::left(|| {
            let (memory, mut stack) = (File::open("/proc/self/mem").unwrap(), vec![0; 1 << 20]);
            below(f);
            memory.read_exact_at(&mut stack, &raw const memory as u64 - (1 << 20)).unwrap();
            found = stack.windows(8).any(|bytes| SEED.chunks(8).any(|part| part == bytes));
        });
        found
    }

    #[test]
    fn a_listing_with_a_blank_signing_key_is_not_posted() {
        let listing = identity(&SEED).1;
        assert!(listing_valid(&listing));
        for byte in [0, 255] {
            let blank = [&[byte; chain_core::KEY][..], &listing[chain_core::KEY..]].concat();
            assert!(!listing_valid(&blank));
        }
    }

    #[test]
    fn joining_wipes_the_copies_of_the_secret_for_sessions() {
        let (me, tick) = (PrivateKey::from_seed(0).public_key(), Duration::from_secs(1));
        let members = Members::from_iter_dedup([(me.clone(), VoteKey::new([0; chain_core::KEY]))]);
        let params = Params {
            length: 10,
            refresh: 0,
            quiet: 8,
            extra: LISTING,
            distinct: false,
            labelled: false,
            addressed: false,
            form: 3,
            max_members: 4,
            max_items: 8,
            max_payload: 1 << 20,
        };
        let (plan, pace, lifetime, partition) = (Plan::plain(4), tick, tick, String::new());
        let config = Config { me, params, plan, window: 4, room: 64, tick, pace, lifetime, partition };
        let actor = mpsc::unbounded_channel().0;
        let service = Service::<_, 2> { config, shared: Shared::new(), opened: Opened::default(), actor };
        let stored = Box::new(Zeroizing::new(SEED));
        let held = |_: &VoteKey| Some(Box::new(black_box((*stored).clone())));
        for (listing, listed) in [(identity(&SEED).1, true), (Bytes::new(), false)] {
            let join = || service.join(1, &members, std::slice::from_ref(&listing), black_box(&held as Held));
            assert!(!stays(&|| assert_eq!(join().is_some(), listed)));
        }
        assert!(stays(&|| _ = black_box(&{ SEED })), "the control: a copy is seen");
    }
}
