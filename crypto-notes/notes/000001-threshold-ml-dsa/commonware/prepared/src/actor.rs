//! The actor that takes part in sessions, and fetches and serves their data.

use crate::board::{Counted, Entry, Parties, Post, Roots, Session, Stage, only};
use crate::desk::{
    Chain,
    gate::{Gate, Verdict, listed, vouches},
    heard::{Heard, Told},
    needs::Needs,
    room::{Code, Out, Room},
    shelf::{self, Delivery, Reply, Shelf, Shown},
    slots::{Shard, Slots},
};
use crate::fields::Prepared;
use crate::posts;
use crate::service::{After, Coming, Config, Request, Shared, record};
use crate::streams::{
    self, AGAIN, BLOCK, BUNDLE, HEAD, KEYS, Message, Name, PART, SHARD, Shards, TABLE, Wanted, fragment,
    max_fragment,
};
use bytes::Bytes;
use chain_core::header::is_last;
use chain_epochs::{Block, form::Blocks};
use chain_scheme::{Backend, Digest48, Plain};
use commonware_codec::{Decode, Encode};
use commonware_consensus::{
    BoundedBlock,
    types::{Epoch, Round, View},
};
use commonware_cryptography::{Digestible, PublicKey};
use commonware_macros::select;
use commonware_p2p::{Blocker, Receiver, Recipients, Sender};
use commonware_runtime::{
    Blob, Clock, Error, Handle, Metrics, ReadOptions, Spawner, Storage, Supervisor, WriteOptions,
};
use commonware_storage::metadata::{self, Metadata};
use commonware_utils::{
    channel::{mpsc, oneshot},
    sequence::U64,
};
use rand_core::CryptoRng;
use std::{
    collections::{BTreeMap, VecDeque},
    sync::{Arc, atomic::Ordering::SeqCst},
    time::{Duration, SystemTime},
};
use tracing::{debug, info, warn};
use varve::{Abort, Carry, Identity, Setup, Step, Table, count, log, wire::Digest};
use varve_keys::{End, Step as KeyStep};
use zeroize::Zeroizing;

const ONLY: U64 = U64::new(0);
/// The ticks between repeats.
const REPEAT: u64 = 8;

/// A member of one phase.
enum Member {
    Table(Box<varve::Member>),
    Keys(Box<varve_keys::Member>),
}

impl Member {
    /// The step and the context of the last post.
    fn posted(&self) -> (u8, Digest) {
        match self {
            Member::Table(member) => (member.posted().0.map_or(0, |step| step as u8), member.posted().1),
            Member::Keys(member) => (member.posted().0.map_or(0, |step| step as u8), member.posted().1),
        }
    }
}

/// What a piece of work gives.
#[allow(clippy::large_enum_variant)]
enum Made {
    Post(Member, Vec<u8>, Beside),
    Table(varve::Done),
    Keys(End),
    /// The member stopped. The others may still make the table, and then need it for the keys.
    Stopped(Abort, Option<Carry>),
}

/// A head with its digest, and the parts with theirs.
type Named = (Bytes, Digest, Vec<(Digest, Bytes)>);

fn name_post(reply: &[u8]) -> Option<Named> {
    let (signed, parts) = posts::split(reply)?;
    let digest = posts::digest(&signed);
    Some((signed, digest, parts.into_iter().map(|part| (log::part_digest(&part), part)).collect()))
}

/// A table and its join list.
type Joined = (Arc<Prepared>, Bytes);

/// A table as it is stored, and as it is read.
struct Stored {
    bytes: Bytes,
    prepared: Arc<Prepared>,
    joins: Bytes,
}

impl Stored {
    /// The table with this root, if its join list gives its run.
    fn read(setup: Arc<Setup>, root: &Digest, bytes: Bytes) -> Option<Stored> {
        let (joins, table) = posts::unstore(&bytes)?;
        let table = Table::from_bytes(&setup, root, table)?;
        let joins = count::names(&table.head.sid, &table.head.run, joins).then(|| bytes.slice_ref(joins))?;
        Some(Stored { bytes, prepared: Arc::new(Prepared { setup, table }), joins })
    }
}

/// What is made beside a post: its names, and the table that it signs, on disk.
#[derive(Default)]
struct Beside {
    named: Option<Named>,
    table: Option<Stored>,
}

/// Opens a file once no other task has it open.
async fn open<C: Storage + Clock>(context: &C, partition: &str, root: &Digest) -> (C::Blob, u64) {
    loop {
        match context.open(partition, root).await {
            Err(Error::BlobAlreadyOpen(..)) => context.sleep(Duration::from_millis(10)).await,
            other => return other.expect("the file opens"),
        }
    }
}

async fn load(context: &(impl Storage + Clock), partition: &str, root: &Digest) -> Bytes {
    let (blob, size) = open(context, partition, root).await;
    let read = blob.read_at(0, size as usize, ReadOptions::default()).await;
    Bytes::copy_from_slice(read.expect("the file reads").coalesce().as_ref())
}

async fn save(context: &(impl Storage + Clock), partition: &str, root: &Digest, bytes: Bytes) {
    let (blob, _) = open(context, partition, root).await;
    match blob.write_at(0, bytes, WriteOptions::SYNC).await {
        // The end of the epoch has removed the file.
        Ok(()) | Err(Error::BlobMissing(..)) => {}
        Err(error) => panic!("the file is not written: {error}"),
    }
}

/// One step of a member, away from the actor's loop.
fn work(member: Member, setup: &Setup, identity: &Identity, incoming: &[u8]) -> Result<Made, Abort> {
    let step = member.posted().0;
    match member {
        Member::Table(mut member) if step == Step::Show as u8 => {
            member.finish(setup, incoming).map(Made::Table)
        }
        Member::Keys(mut member) if step == KeyStep::Show as u8 || step == KeyStep::Reveal as u8 => {
            member.finish(setup, incoming).map(Made::Keys)
        }
        Member::Table(mut member) => Ok(match member.round(setup, identity, incoming) {
            Ok(reply) => Made::Post(Member::Table(member), reply, Beside::default()),
            Err(abort) => Made::Stopped(abort, member.take_carry()),
        }),
        Member::Keys(mut member) => {
            let reply = member.round(setup, identity, incoming)?;
            Ok(Made::Post(Member::Keys(member), reply, Beside::default()))
        }
    }
}

/// Whether a piece of a session has its digest. Other pieces are tested where they are installed.
fn named((kind, digest): Name, bytes: &[u8]) -> bool {
    match kind {
        HEAD => posts::digest(bytes) == digest,
        PART => log::part_digest(bytes) == digest,
        BUNDLE => posts::bundle_digest(bytes) == digest,
        _ => true,
    }
}

/// A failed signature is a fault of this machine.
fn mark(made: &Result<Made, Abort>) {
    let failed = matches!(made, Err(Abort::Signing) | Ok(Made::Stopped(Abort::Signing, _)));
    Plain::faulted().fetch_or(failed, SeqCst);
}

/// Whether a post of party j bears a valid signature, if its step signs under the listed key.
fn passes(setup: &Setup, j: u16, step: u8, named: &Option<Named>) -> bool {
    let lasting = vouches(step) || step == Step::Join as u8;
    !lasting || named.as_ref().is_some_and(|(signed, ..)| listed(setup, step, j, signed))
}

/// This node's part in the session. All of it lives in memory, and ends with the epoch.
struct Party {
    j: u16,
    setup: Arc<Setup>,
    identity: Arc<Identity>,
    member: Option<Member>,
    /// The time at which all of this is erased at the latest.
    ends: SystemTime,
    /// The round of the member's last post.
    round: u16,
    carry: Option<Carry>,
    #[cfg(feature = "mocks")]
    fresh: Zeroizing<[u8; 32]>,
    #[cfg(feature = "mocks")]
    last: Digest,
    /// Closed rounds that wait for their data.
    closed: VecDeque<(u16, Counted)>,
    /// The newest own entry of each kind, root and signature on a root.
    entries: BTreeMap<Stage, Entry>,
    root: Option<Entry>,
    vouch: Option<Bytes>,
    /// The last round for which a bundle was begun.
    shown: u16,
}

/// What coding gives, away from the actor's loop.
enum Coded<P> {
    /// The own fragment of a piece, for which this peer asked first.
    Fragment(P, Name, u64, Bytes),
    /// The slot and shards of a piece after this peer's fragment, what they gave, and the session at the start.
    Shards(P, Name, (u64, Shards), Option<Option<Vec<u8>>>, Option<Digest>),
    /// A piece from its maker, if it has its digest, and the session at the start.
    Whole(P, Name, Option<Vec<u8>>, Option<Digest>),
    /// The parts in the bundle of a round and sender, if they are those that it owes.
    Bundle(Shown, u64, Option<Vec<(Digest, Bytes)>>),
    /// The table of an epoch with this root, if the bytes give it.
    Table(u64, Digest, Option<Stored>),
    /// The own bundle for a post, and its digest.
    Shown(Post, Bytes, Digest),
    /// A root that has passed in this session, beside these roots.
    Root(Digest, Roots, Entry),
    /// Whether the store holds a block.
    Held(Told, bool),
}

pub(crate) struct Actor<E: Clock + Storage + Metrics + Supervisor, P: PublicKey, S, X> {
    context: E,
    config: Config<P>,
    shared: Shared<P>,
    sender: S,
    blocker: X,
    store: Option<Metadata<E, U64, Vec<u8>>>,
    chain: Chain<P>,
    blocks: Option<Arc<dyn Blocks<P>>>,
    heard: Heard<P>,
    party: Option<Party>,
    job: Option<Handle<Result<Made, Abort>>>,
    gate: Gate<P>,
    shelf: Shelf<P>,
    slots: Slots<P, Shards>,
    room: Room<P>,
    /// A block or a piece came, so that waiting requests may find an answer.
    retry: bool,
    coded: mpsc::UnboundedSender<Coded<P>>,
    /// Something came that may let the node go on.
    news: bool,
    ticks: u64,
    /// The tick at which the last own entry left. A leader that lags drops it, so it soon leaves again.
    issued: u64,
    /// Tables that have been read or are being read, and those who wait for the end of this.
    tables: BTreeMap<Digest, (u64, Option<Joined>)>,
    starts: Vec<oneshot::Sender<()>>,
}

impl<E, P, S, X> Actor<E, P, S, X>
where
    E: Spawner + Supervisor + Clock + Storage + Metrics + CryptoRng,
    P: PublicKey,
    S: Sender<PublicKey = P>,
    X: Blocker<PublicKey = P>,
{
    async fn open(
        context: E,
        config: Config<P>,
        shared: Shared<P>,
        (sender, blocker): (S, X),
        coded: mpsc::UnboundedSender<Coded<P>>,
    ) -> Self {
        let partition = format!("{}-board", config.partition);
        let store = metadata::Config { partition, codec_config: ((..).into(), ()) };
        let store = Metadata::init(context.child("board"), store).await.expect("the store opens");
        // The store keeps two files. Both hold the newest record, so the loss of one brings back no older one.
        let store = store.sync().await.expect("the store syncs");
        let (names, voters, named) = Default::default();
        let heard = Heard::new(config.params.length, Block::<P>::max_encode_size(&config.params));
        let room = Room::new(config.me.clone());
        Actor {
            context,
            config,
            shared,
            sender,
            blocker,
            store: Some(store),
            chain: Chain { height: 0, session: None, names, voters, named },
            blocks: None,
            heard,
            party: None,
            job: None,
            gate: Gate::new(),
            shelf: Shelf::new(),
            slots: Slots::new(),
            room,
            retry: false,
            coded,
            news: false,
            ticks: 0,
            issued: 0,
            tables: BTreeMap::new(),
            starts: Vec::new(),
        }
    }

    pub(crate) async fn run(
        context: E,
        config: Config<P>,
        shared: Shared<P>,
        blocker: X,
        (sender, mut receiver): (S, impl Receiver<PublicKey = P>),
        mut requests: mpsc::UnboundedReceiver<Request<P>>,
    ) {
        let (tick, (coded, mut results)) = (config.tick, mpsc::unbounded_channel());
        let mut actor = Actor::open(context, config, shared, (sender, blocker), coded).await;
        let mut deadline = actor.context.current() + tick;
        loop {
            let job = &mut actor.job;
            select! {
                request = requests.recv() => {
                    let Some(request) = request else { break };
                    actor.on_request(request).await;
                },
                made = async {
                    match job {
                        Some(job) => job.await,
                        None => futures::future::pending().await,
                    }
                } => {
                    actor.job = None;
                    let Ok(made) = made else { break };
                    actor.on_made(made).await;
                    actor.news = true;
                },
                _ = actor.context.sleep_until(deadline) => {
                    actor.on_tick().await;
                    deadline = actor.context.current() + tick;
                },
                coded = results.recv() => {
                    let Some(coded) = coded else { break };
                    actor.on_coded(coded).await;
                },
                received = receiver.recv() => {
                    let Ok((from, bytes)) = received else { break };
                    match Message::decode_cfg(bytes, &()) {
                        Ok(message) => actor.on_message(from, message).await,
                        Err(_) => {
                            commonware_p2p::block!(actor.blocker, from, "malformed message");
                        }
                    }
                },
            }
            if std::mem::take(&mut actor.news) {
                actor.settle();
            }
        }
    }

    /// Short messages and blocks go ahead of other chunks. After a fault in signing under any key, nothing leaves.
    fn send(&mut self, to: Recipients<P>, message: &Message) {
        if !Plain::faulted().load(SeqCst) {
            let behind =
                matches!(message, Message::Chunk(name, ..) if streams::lane(*name) & !AGAIN != BLOCK);
            self.sender.send(to, message.encode(), !behind);
        }
    }

    fn ask(&mut self, requests: Vec<(P, Message)>) {
        for (peer, request) in requests {
            self.send(Recipients::One(peer), &request);
        }
    }

    fn fresh(&mut self) -> Zeroizing<[u8; 32]> {
        let mut bytes = Zeroizing::new([0; 32]);
        self.context.fill_bytes(&mut *bytes);
        bytes
    }

    async fn on_request(&mut self, request: Request<P>) {
        match request {
            Request::Stored(reply) => {
                let _ = reply.send(self.store.as_ref().and_then(|store| store.get(&ONLY).cloned()));
            }
            Request::Named(epoch, coming, reply) => {
                self.name(epoch, coming).await;
                self.starts.push(reply);
                self.news = true;
            }
            Request::Attach(blocks) => self.blocks = Some(blocks),
            Request::Voted(voters, height, view, digest, bytes) => {
                let size = bytes.len() as u32;
                self.heard.voted((view, (height, digest)));
                self.shelf.vote(voters, height, digest, bytes);
                #[cfg(feature = "mocks")]
                if self.shared.lock().cheat.as_ref().is_some_and(|cheat| cheat.hoards()) {
                    return;
                }
                self.send(Recipients::All, &Message::Have(height, view, digest, size));
            }
            Request::Pause(reply) => {
                let pace = self.config.pace;
                self.context.child("pace").spawn(move |context| async move {
                    context.sleep(pace).await;
                    let _ = reply.send(true);
                });
            }
            Request::Final { after, joins, store, reply } => {
                if let Some(bytes) = store {
                    let held = self.store.take().expect("no write was cut short");
                    let held = held.put_sync(ONLY, bytes).await.expect("the store syncs");
                    self.store = Some(held.sync().await.expect("the store syncs"));
                }
                self.on_final(after, joins).await;
                (self.retry, self.news) = (true, true);
                let _ = reply.send(());
            }
            Request::Halt(reply) => {
                self.leave().await;
                let _ = reply.send(());
            }
        }
    }

    async fn on_final(&mut self, after: After<P>, joins: Option<(u16, Arc<Identity>)>) {
        let height = after.height;
        (self.chain.height, self.chain.session) = (height, after.board.session);
        (self.chain.names, self.chain.voters) = (after.names, after.voters);
        self.heard.finalized(height);
        let session = self.chain.session.as_ref();
        self.shared.lock().pool.retain(|entry| session.is_some_and(|session| session.awaits(entry)));
        let Some(session) = self.chain.session.clone() else {
            if !is_last(self.config.params.length, height) {
                return;
            }
            // The epoch has ended, and with it the session's secrets.
            self.leave().await;
            self.gate.clear();
            self.room.close();
            self.slots.close();
            let (news, asks) = self.heard.begin(&self.chain);
            self.news |= news;
            asks.into_iter().for_each(|key| self.look_up(key));
            self.shelf.streams.close();
            let running = (height + 1) / self.config.params.length;
            self.chain.named.retain(|epoch, _| *epoch >= running);
            self.tables.retain(|_, (epoch, _)| *epoch >= running);
            self.shelf.close(running);
            if let Some(old) = running.checked_sub(1) {
                let _ = self.context.remove(&format!("{}-tables-{old}", self.config.partition), None).await;
            }
            return;
        };
        let epoch = height / self.config.params.length + 1;
        if let Some((j, identity)) = joins
            && let fresh = self.fresh()
            && let Some(member) = varve::Member::at(&session.setup, &identity, j, &fresh)
        {
            self.party = Some(Party {
                j,
                setup: session.setup.clone(),
                identity,
                member: None,
                ends: self.context.current() + self.config.lifetime,
                round: 0,
                carry: None,
                #[cfg(feature = "mocks")]
                fresh,
                #[cfg(feature = "mocks")]
                last: [0; 48],
                closed: VecDeque::new(),
                entries: BTreeMap::new(),
                root: None,
                vouch: None,
                shown: 0,
            });
            self.start(Member::Table(Box::new(member)), Vec::new());
        }
        if self.chain.named.get(&epoch).map(|coming| coming.roots) != Some(session.roots) {
            let names = self.chain.names.clone();
            self.name(epoch, Coming { setup: session.setup.clone(), roots: session.roots, names }).await;
            if let Some(party) = self.party.as_mut().filter(|_| session.roots.keys.is_none()) {
                party.vouch = None;
            }
        }
        let Some(party) = &mut self.party else { return };
        if let Some(posts) = &session.closed {
            party.closed.push_back((session.round - 1, posts.clone()));
        }
        let (me, working) = (party.j, self.working());
        self.shelf.finalized(&session, height, me, working);
    }

    /// The round of the member's last post, if it still takes part.
    fn working(&self) -> Option<u16> {
        let party = self.party.as_ref()?;
        (party.member.is_some() || self.job.is_some()).then_some(party.round)
    }

    /// The name of the running session.
    fn sid(&self) -> Option<Digest> {
        Some(self.chain.session.as_ref()?.setup.sid)
    }

    fn put(&mut self, name: Name, bytes: Bytes, at: u64) {
        self.shelf.put(name, bytes, at);
        self.news = true;
    }

    /// Loads or seeks the table and the keys that the chain names for an epoch.
    async fn name(&mut self, epoch: u64, coming: Coming<P>) {
        let Roots { table, keys, .. } = coming.roots;
        self.chain.named.insert(epoch, coming);
        let mut roots = Vec::from_iter(table);
        if table.is_none() {
            // A table that this node stored before a restart.
            let names = self.context.scan(&self.folder(epoch)).await.unwrap_or_default();
            roots.extend(names.into_iter().filter_map(|name| Digest::try_from(name).ok()));
        }
        for root in roots {
            match self.tables.get(&root) {
                Some((_, Some((prepared, joins)))) if table.is_some() => {
                    let mut shared = self.shared.lock();
                    shared.joins.insert(epoch, joins.clone());
                    shared.tables.entry(epoch).or_insert(prepared.clone());
                }
                None if !self.slots.seeks(&(TABLE, root)) => self.read(epoch, root, None),
                _ => {}
            }
        }
        if let Some(root) = keys {
            let stored = match self.shelf.data(&(KEYS, root)) {
                Some(bytes) => bytes,
                None => load(&self.context, &self.folder(epoch), &root).await,
            };
            if self.install((KEYS, root), epoch, &stored) == Some(true) {
                self.put((KEYS, root), stored, epoch);
            }
        }
    }

    fn folder(&self, epoch: u64) -> String {
        format!("{}-tables-{epoch}", self.config.partition)
    }

    /// Reads a table from the disk, or from these bytes, which are then stored.
    fn read(&mut self, epoch: u64, root: Digest, fetched: Option<Bytes>) {
        let Some(setup) = self.chain.named.get(&epoch).map(|coming| coming.setup.clone()) else { return };
        self.tables.insert(root, (epoch, None));
        self.news = true;
        let (folder, coded) = (self.folder(epoch), self.coded.clone());
        self.context.child("read").shared(true).spawn(move |context| async move {
            let bytes = match &fetched {
                Some(bytes) => bytes.clone(),
                None => load(&context, &folder, &root).await,
            };
            let stored = Stored::read(setup, &root, bytes);
            if let Some(bytes) = fetched.filter(|_| stored.is_some()) {
                save(&context, &folder, &root, bytes).await;
            }
            let _ = coded.send(Coded::Table(epoch, root, stored));
        });
    }

    async fn hold(&mut self, epoch: u64, Stored { bytes, prepared, joins }: Stored) {
        let root = prepared.table.root();
        self.tables.insert(root, (epoch, Some((prepared, joins))));
        self.put((TABLE, root), bytes, epoch);
        self.retry = true;
        self.rename(epoch).await;
    }

    async fn keep(&mut self, name: Name, at: u64, bytes: Vec<u8>) {
        let bytes = Bytes::from(bytes);
        if name.0 == KEYS {
            save(&self.context, &self.folder(at), &name.1, bytes.clone()).await;
        }
        self.put(name, bytes, at);
        self.retry |= name.0 == KEYS;
    }

    /// Tests keys or a block against the digest, and hands them on. Other kinds pass with no test here.
    /// `None` if the node lacks the table to test keys, and for each block that has the digest.
    fn install(&mut self, (kind, digest): Name, epoch: u64, bytes: &[u8]) -> Option<bool> {
        let digest = &digest;
        match kind {
            ..=TABLE => Some(true),
            BLOCK => {
                let block = Block::<P>::decode_cfg(bytes.to_vec(), &self.config.params).ok();
                let Some(block) = block.filter(|block| block.digest().0 == *digest) else {
                    return Some(false);
                };
                let epoch = Epoch::new(block.header().height / self.config.params.length);
                let view = record(block.payload())?.view;
                let round = Round::new(epoch, View::new(view));
                self.heard.taken((view, (block.header().height, *digest))).then_some(())?;
                let taken = self.blocks.as_ref()?.take(round, block);
                self.context.child("take").spawn(move |_| taken);
                None
            }
            _ => {
                let prepared = self.shared.lock().tables.get(&epoch).cloned()?;
                let run = &prepared.table.head.run;
                let Some(keys) = posts::decode_keys(&prepared.setup, digest, run, bytes) else {
                    return Some(false);
                };
                if self.chain.named.get(&epoch).is_some_and(|coming| coming.roots.keys == Some(*digest)) {
                    self.shared.lock().keys.insert(epoch, Arc::new(keys));
                }
                Some(true)
            }
        }
    }

    /// Gives the member these posts, each with its sender, head and part.
    fn start(&mut self, member: Member, held: Vec<(u16, Bytes, Bytes)>) {
        let (Some(party), Some(session)) = (&self.party, &self.chain.session) else { return };
        if Plain::faulted().load(SeqCst) {
            return;
        }
        let (setup, identity) = (session.setup.clone(), party.identity.clone());
        let folder = self.folder(self.chain.height / self.config.params.length + 1);
        self.job = Some(self.context.child("work").shared(true).spawn(move |context| async move {
            let mut incoming = Vec::new();
            held.iter().for_each(|(j, signed, part)| log::entry(*j, signed, part, &mut incoming));
            let mut made = work(member, &setup, &identity, &incoming);
            if let Ok(Made::Post(member, reply, beside)) = &mut made {
                if let Member::Table(member) = member
                    && let Some(table) = member.table()
                {
                    // A table is on disk before the signature on its root leaves.
                    let joins = member.joins().unwrap_or_default();
                    let (root, bytes) = (table.root(), Bytes::from(posts::store(joins, &table.to_bytes())));
                    save(&context, &folder, &root, bytes.clone()).await;
                    beside.table = Stored::read(setup, &root, bytes);
                    Plain::faulted().fetch_or(beside.table.is_none(), SeqCst);
                }
                beside.named = name_post(reply);
            }
            made
        }));
    }

    /// Signs an own entry and sends it.
    fn issue(&mut self, setup: &Setup, entry: Entry) {
        let coins = self.fresh();
        let Some(party) = self.party.as_mut().filter(|_| !Plain::faulted().load(SeqCst)) else { return };
        let (place, entry) = (entry.place(), entry.sign(setup, &party.identity, &coins));
        let entry = entry.filter(|entry| entry.authentic(setup));
        Plain::faulted().fetch_or(entry.is_none(), SeqCst);
        if let (Some((_, stage, _)), Some(entry)) = (place, entry) {
            party.entries.insert(stage, entry.clone());
            self.issued = self.ticks;
            self.shared.lock().offer(&entry);
            self.send(Recipients::All, &Message::Entry(entry));
        }
    }

    async fn on_made(&mut self, made: Result<Made, Abort>) {
        let Some(session) = self.chain.session.clone() else { return };
        let (setup, epoch) = (&session.setup, self.chain.height / self.config.params.length + 1);
        mark(&made);
        let Some(party) = &mut self.party else { return };
        match made {
            Err(abort) => warn!(?abort, round = party.round, "left the session"),
            Ok(Made::Stopped(abort, carry)) => {
                warn!(?abort, round = party.round, "left the session");
                party.carry = carry;
            }
            Ok(Made::Post(mut member, _reply, Beside { named, table })) => {
                let (step, _context) = member.posted();
                if let (Member::Table(member), Some(table)) = (&mut member, table) {
                    party.carry = member.take_carry();
                    self.hold(epoch, table).await;
                } else if let Member::Keys(member) = &member
                    && let Some(keys) = member.keys()
                {
                    // So are keys.
                    self.keep((KEYS, keys.root()), epoch, posts::encode_keys(keys)).await;
                    self.rename(epoch).await;
                }
                let Some(party) = &mut self.party else { return };
                party.member = Some(member);
                party.round += 1;
                // A signature under the listed key is tested before it leaves.
                if !passes(setup, party.j, step, &named) {
                    return Plain::faulted().store(true, SeqCst);
                }
                #[cfg(feature = "mocks")]
                let named = match self.shared.lock().cheat.clone() {
                    Some(cheat) => {
                        let own = (&**setup, &*party.identity, party.j, &*party.fresh, &mut party.last);
                        crate::mocks::alter(Some(&*cheat), own, _context, _reply)
                            .and_then(|new| name_post(&new))
                    }
                    None => named,
                };
                let Some((signed, digest, parts)) = named else { return };
                let (round, sender) = (party.round, party.j);
                if vouches(step) {
                    self.gate.own(step, sender, signed.clone());
                    party.vouch = Some(signed);
                } else {
                    let post = Post { step, size: signed.len() as u32, digest };
                    self.own((HEAD, digest), signed, step, session.participants);
                    for (reader, (digest, part)) in (1..).zip(parts) {
                        self.own((PART, digest), part, step, only(reader));
                    }
                    self.issue(setup, Entry::Post { round, sender, post, signature: Bytes::new() });
                }
                debug!(step, "posted");
            }
            Ok(Made::Table(done)) => {
                let root = done.table.root();
                let cover = posts::cover(setup, &done.table).into();
                party.root = Some(Entry::Root { root, cover, proof: done.proof.into() });
                info!(epoch, dealers = done.table.head.dealers.len(), "made a table");
            }
            Ok(Made::Keys(End::Keys(keys, proof))) => {
                party.root =
                    Some(Entry::Root { root: keys.root(), cover: Bytes::new(), proof: proof.into() });
                info!(epoch, "made keys");
            }
            Ok(Made::Keys(End::Void { named, silent, carry })) => {
                info!(epoch, ?named, ?silent, "void batch");
                party.carry = Some(carry);
            }
        }
        self.announce(false);
    }

    async fn rename(&mut self, epoch: u64) {
        if let Some(coming) = self.chain.named.get(&epoch).cloned() {
            self.name(epoch, coming).await;
        }
    }

    /// Holds a piece of the node's own making, which these readers may draw whole.
    fn own(&mut self, name: Name, bytes: Bytes, _step: u8, readers: Parties) {
        #[cfg(feature = "mocks")]
        let readers = match self.shared.lock().cheat.clone() {
            Some(cheat) => readers & !cheat.hides(name.0, _step),
            None => readers,
        };
        let round = self.party.as_ref().map_or(0, |party| party.round);
        self.shelf.grant(name, readers, round);
        self.put(name, bytes, round.into());
    }

    /// Sends the node's entries whose places are open, and its signature on a root. A root is long,
    /// so only f + 1 members send it before the next repeat.
    fn announce(&mut self, again: bool) {
        let (Some(party), Some(session)) = (&self.party, &self.chain.session) else { return };
        let own = party.entries.values().filter(|_| again).chain(&party.root);
        let own = own.filter(|entry| session.awaits(entry));
        let sends = again || usize::from(party.j) <= session.setup.f + 1;
        let mut messages: Vec<Message> = own.cloned().map(Message::Entry).collect();
        messages.extend(party.vouch.clone().filter(|_| !session.done()).map(Message::Vouch));
        #[cfg(feature = "mocks")]
        if let Some(cheat) = &self.shared.lock().cheat {
            messages.retain(|message| !matches!(message, Message::Vouch(signed) if cheat.keeps(signed[4])));
        }
        for message in messages {
            if let Message::Entry(entry) = &message {
                self.shared.lock().offer(entry);
            }
            if sends || matches!(message, Message::Vouch(_)) {
                self.send(Recipients::All, &message);
            }
        }
    }

    async fn on_tick(&mut self) {
        self.ticks += 1;
        let requests = self.shelf.streams.tick();
        self.ask(requests);
        if self.party.as_ref().is_some_and(|party| self.context.current() >= party.ends) {
            warn!("the session has lasted too long, and its secrets are erased");
            self.leave().await;
        }
        if self.ticks.is_multiple_of(REPEAT) || self.ticks == self.issued + 3 {
            self.announce(true);
        }
    }

    /// Drops all secrets of the session. A step that runs cannot be stopped, so it is waited for, and a
    /// signature under the listed key is tested for a fault.
    async fn leave(&mut self) {
        if let Some(job) = self.job.take()
            && let Ok(made) = job.await
        {
            mark(&made);
            if let (Some(party), Ok(Made::Post(member, _, beside))) = (&self.party, &made) {
                let passes = passes(&party.setup, party.j, member.posted().0, &beside.named);
                Plain::faulted().fetch_or(!passes, SeqCst);
            }
        }
        self.party = None;
    }

    async fn on_message(&mut self, from: P, message: Message) {
        match message {
            Message::Want(name, at, count, again) => {
                self.arm();
                let (asked, mut out) = (((at, count, again), self.ticks, self.ticks), Out::new());
                self.room.want(&mut self.shelf, &self.chain, (&from, name), asked, &mut out);
                self.act(out);
            }
            Message::Chunk(name, total, at, bytes) => {
                let (total, at) = (total as usize, at as usize);
                let (requests, whole) = self.shelf.streams.take(&from, name, total, at, &bytes);
                self.ask(requests.into_iter().map(|request| (from.clone(), request)).collect());
                let name = (name.0 & !AGAIN, name.1);
                match whole {
                    Some(bytes) if name.0 & SHARD != 0 => {
                        self.slots.arrive(from, (name.0 & !SHARD, name.1), bytes);
                        self.decode();
                    }
                    Some(bytes) => {
                        let (coded, sid) = (self.coded.clone(), self.sid());
                        self.context.child("test").shared(true).spawn(move |_| async move {
                            let bytes = named(name, &bytes).then_some(bytes);
                            let _ = coded.send(Coded::Whole(from, name, bytes, sid));
                        });
                    }
                    None => {}
                }
            }
            Message::Vouch(signed) => {
                self.news |= self.gate.vouch(&self.chain, &from, signed, self.ticks / REPEAT);
            }
            Message::Entry(entry) => self.on_entry(from, entry),
            Message::Have(height, view, digest, size) => {
                let key = (view, (height, digest));
                let (news, ask) = self.heard.have(&self.chain, &from, key, size);
                self.news |= news;
                if ask {
                    self.look_up(key);
                }
            }
        }
    }

    /// Asks the store whether it holds an announced block.
    fn look_up(&mut self, key @ (view, (height, digest)): Told) {
        let Some(blocks) = &self.blocks else { return };
        let round = Round::new(Epoch::new(height / self.config.params.length), View::new(view));
        let fits = move |block: &Block<P>| {
            block.header().height == height && record(block.payload()).is_some_and(|own| own.view == view)
        };
        let (holds, coded) = (blocks.holds(round, Digest48(digest), Box::new(fits)), self.coded.clone());
        self.context.child("holds").spawn(move |_| async move {
            let _ = coded.send(Coded::Held(key, holds.await));
        });
    }

    /// A cheating node serves as its test asks.
    fn arm(&mut self) {
        #[cfg(feature = "mocks")]
        {
            self.room.cheat = self.shared.lock().cheat.clone();
        }
    }

    /// Sends chunks, and starts jobs of coding.
    fn act(&mut self, out: Out<P>) {
        self.ask(out.sends);
        for Code { peer, piece, n, k, data, turn } in out.jobs {
            let coded = self.coded.clone();
            self.context.child("code").shared(true).spawn(move |_| async move {
                let _ = coded.send(Coded::Fragment(peer, piece, turn, fragment(n, k, &data)));
            });
        }
    }

    fn decode(&mut self) {
        for Shard { peer, name, mut shards, slot, n, k, bytes } in self.slots.decode(&self.shelf, &self.chain)
        {
            let (coded, sid) = (self.coded.clone(), self.sid());
            self.context.child("decode").shared(true).spawn(move |_| async move {
                let taken = shards.take(n, k, bytes.into());
                let taken = taken.map(|piece| piece.filter(|bytes| named(name, bytes)));
                let _ = coded.send(Coded::Shards(peer, name, (slot, shards), taken, sid));
            });
        }
    }

    async fn on_coded(&mut self, coded: Coded<P>) {
        match coded {
            Coded::Fragment(peer, name, turn, bytes) => {
                self.arm();
                let out =
                    self.room.made(&mut self.shelf, &self.chain, (peer, name, bytes), (turn, self.ticks));
                self.act(out);
            }
            Coded::Shards(peer, name, (slot, shards), taken, sid) => {
                self.slots.back(name, slot, shards);
                // A piece of a session that has ended is dropped.
                let ended = name.0 < TABLE && sid != self.sid();
                match (taken, self.shelf.committee(&self.chain, name).filter(|_| !ended)) {
                    (None, _) => {
                        commonware_p2p::block!(self.blocker, peer, "false fragment");
                    }
                    (Some(Some(bytes)), Some((at, ..))) if name.0 == TABLE => {
                        self.read(at, name.1, Some(bytes.into()));
                    }
                    (Some(Some(bytes)), Some((at, ..))) if self.install(name, at, &bytes) == Some(true) => {
                        self.keep(name, at, bytes).await;
                    }
                    _ => {}
                }
                self.news |= name.0 == BLOCK;
                self.decode();
            }
            Coded::Whole(peer, name, bytes, sid) => {
                let Some(bytes) = bytes else {
                    commonware_p2p::block!(self.blocker, peer, "false data");
                    return;
                };
                // A piece may be of the next round, and one of a session that has ended is dropped.
                if let Some(session) = self.chain.session.as_ref().filter(|_| sid == self.sid()) {
                    let at = u64::from(session.round) + 1;
                    self.put(name, bytes.into(), at);
                }
            }
            Coded::Bundle(key, turn, parts) => self.news |= self.shelf.unbundled(key, turn, parts),
            // The epoch has ended while the table was read, and its partition may have come back.
            Coded::Table(epoch, ..) if !self.chain.named.contains_key(&epoch) => {
                let _ = self.context.remove(&self.folder(epoch), None).await;
            }
            Coded::Table(epoch, _, Some(stored)) => self.hold(epoch, stored).await,
            Coded::Table(_, root, None) => {
                self.tables.remove(&root);
                self.news = true;
            }
            Coded::Shown(post, bundle, digest) => {
                let (Some(session), Some(party)) = (self.chain.session.clone(), &self.party) else { return };
                let (sender, size, signature) = (party.j, bundle.len() as u32, Bytes::new());
                let Some(at) = session.post(sender).filter(|at| at.post == post) else { return };
                self.own((BUNDLE, digest), bundle, at.post.step, session.participants);
                let entry = Entry::Show { round: session.round, sender, size, digest, signature };
                #[cfg(feature = "mocks")]
                let cheat = self.shared.lock().cheat.clone();
                #[cfg(feature = "mocks")]
                let Some(entry) = crate::mocks::claim(cheat.as_deref(), &session, entry, &mut false) else {
                    return;
                };
                self.issue(&session.setup, entry);
            }
            Coded::Root(sid, roots, entry) => {
                let same = |session: &Session| (session.setup.sid, session.roots) == (sid, roots);
                if self.chain.session.as_ref().is_some_and(same) {
                    self.shared.lock().offer(&entry);
                }
            }
            Coded::Held(key, held) => self.news |= self.heard.held(key, held),
        }
    }

    /// Pools the first valid entry for each place, from its signer. A root may come from any member.
    /// A peer that is an epoch or a phase apart sends entries that fail here, so none is blamed, and
    /// after a failed entry, or any tested root, no more of that kind is taken from it in the interval.
    fn on_entry(&mut self, from: P, entry: Entry) {
        let now = self.ticks / REPEAT;
        if !self.gate.admits(&self.chain, &self.shared.lock().pool, &from, &entry, now) {
            return;
        }
        let Some(session) = &self.chain.session else { return };
        match self.gate.judge(session, &from, &entry, now) {
            Verdict::Tested => {
                let (mut session, height, coded) = (session.clone(), self.chain.height, self.coded.clone());
                self.context.child("root").shared(true).spawn(move |_| async move {
                    let (sid, roots) = (session.setup.sid, session.roots);
                    if session.apply(height, &entry) {
                        let _ = coded.send(Coded::Root(sid, roots, entry));
                    }
                });
            }
            Verdict::Pooled => {
                self.shared.lock().offer(&entry);
                self.news = true;
            }
            Verdict::Refused => {}
        }
    }

    /// Sends the receipt or the show of the running stage, once it is due.
    fn respond(&mut self, session: &Session) {
        let Some(party) = &self.party else { return };
        let round = session.round;
        if party.entries.get(&session.stage).and_then(Entry::place).is_some_and(|(at, ..)| at == round) {
            return;
        }
        let (reply, jobs) = self.shelf.reply(session, party.j);
        for job in jobs {
            let coded = self.coded.clone();
            self.context.child("unbundle").shared(true).spawn(move |_| async move {
                let _ = coded.send(Coded::Bundle(job.key, job.turn, job.run()));
            });
        }
        match reply {
            Reply::Nothing => {}
            Reply::Show(post, parts) => {
                if self.party.as_mut().is_some_and(|party| std::mem::replace(&mut party.shown, round) < round)
                {
                    let coded = self.coded.clone();
                    self.context.child("show").shared(true).spawn(move |_| async move {
                        let bundle = posts::bundle(&parts);
                        let digest = posts::bundle_digest(&bundle);
                        let _ = coded.send(Coded::Shown(post, bundle.into(), digest));
                    });
                }
            }
            #[allow(unused_mut)]
            Reply::Receipt(entry, mut waits) => {
                #[cfg(feature = "mocks")]
                let Some(entry) =
                    crate::mocks::claim(self.shared.lock().cheat.as_deref(), session, entry, &mut waits)
                else {
                    return;
                };
                if !waits || self.chain.height >= session.since + self.config.window / 2 {
                    self.issue(&session.setup, entry);
                }
            }
        }
    }

    /// The streams that the node needs now.
    fn wanted(&self) -> Wanted<P> {
        let (ready, pool) = {
            let shared = self.shared.lock();
            (shared.tables.clone(), shared.pool.clone())
        };
        let mut needs = Needs::new(self.config.me.clone(), max_fragment);
        needs.roots(&self.shelf, &self.chain, &ready, &self.tables);
        needs.blocks(&self.chain, &self.heard);
        if let (Some(session), Some(party)) = (&self.chain.session, &self.party) {
            let held = (&self.shelf, &self.chain.names[..], session);
            needs.session(held, (party.j, self.working()), &party.closed, &pool);
        }
        needs.wanted
    }

    /// Does all that has become possible.
    fn settle(&mut self) {
        if self.tables.values().all(|(_, read)| read.is_some()) {
            for reply in self.starts.drain(..) {
                let _ = reply.send(());
            }
        }
        if let Some(session) = self.chain.session.clone() {
            self.respond(&session);
        }
        if self.job.is_none() {
            self.go_on();
        }
        let wanted = self.wanted();
        self.slots.seek(&wanted);
        let requests = self.shelf.streams.keep(wanted);
        self.ask(requests);
        if std::mem::take(&mut self.retry) {
            self.arm();
            let out = self.room.retry(&mut self.shelf, &self.chain, self.ticks);
            self.act(out);
        }
        self.news = false;
    }

    /// Ends a member whose data no peer has to serve any more.
    fn give_up(&mut self) {
        let Some(party) = &mut self.party else { return };
        warn!(round = party.round, "left the session for lack of data");
        if let Some(Member::Table(mut member)) = party.member.take() {
            party.carry = member.take_carry();
        }
    }

    /// Gives the member its next delivery, if it is due.
    fn go_on(&mut self) {
        let (Some(session), Some(party)) = (self.chain.session.clone(), &mut self.party) else { return };
        let (setup, reader) = (&session.setup, party.j);
        if session.roots.table.is_some()
            && let Some(Member::Table(member)) = &mut party.member
        {
            // The root may be final before this member has ended. It still takes part in the keys.
            party.carry = party.carry.take().or(member.take_carry());
            party.member = None;
        }
        if session.done() {
            party.member = None;
        }
        let Some(step) = party.member.as_ref().map(|member| member.posted().0) else {
            // A batch of keys starts once a final block names the table.
            let epoch = self.chain.height / self.config.params.length + 1;
            let prepared = self.shared.lock().tables.get(&epoch).cloned();
            if let Some(prepared) = prepared.filter(|_| !session.done())
                && let Some(carry) = party.carry.take()
            {
                if carry.batch() == 1 {
                    party.round = session.named - 1;
                }
                let active = !carry.faulty().contains(&reader);
                let member = varve_keys::Member::new(setup, reader, &prepared.table, carry);
                if let Some(member) = member.ok().filter(|_| active) {
                    self.start(Member::Keys(Box::new(member)), Vec::new());
                }
            }
            return;
        };
        #[cfg(feature = "mocks")]
        if self.shared.lock().cheat.as_ref().is_some_and(|cheat| cheat.stalls(step)) {
            return;
        }
        let held = if vouches(step) {
            let Some(held) = self.gate.quorum(step, &party.vouch, setup.t) else { return };
            held
        } else {
            let Some((round, counted)) = shelf::due(&mut party.closed, party.round) else { return };
            match self.shelf.deliver(setup, &counted, reader, session.round.saturating_sub(round)) {
                Delivery::Due(held) => held,
                Delivery::Lapsed => return self.give_up(),
                Delivery::Waits => return,
            }
        };
        let party = self.party.as_mut().expect("it was there");
        if let Some(member) = party.member.take() {
            self.start(member, held);
        }
    }
}

#[cfg(test)]
#[path = "../tests/actor/checks.rs"]
mod checks;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::board::Board;
    use crate::service::{LISTING, identity, setup};
    use commonware_cryptography::{Signer as _, ed25519::PrivateKey};
    use commonware_p2p::simulated::{self, Network};
    use commonware_runtime::{Quota, Runner as _, deterministic};
    use commonware_utils::{NZU32, NZUsize};

    #[test]
    fn a_file_that_is_being_written_is_waited_for() {
        deterministic::Runner::default().start(|context| async move {
            let (blob, _) = context.open("tables", &[7; 48]).await.unwrap();
            context.child("writer").spawn(move |context| async move {
                context.sleep(Duration::from_millis(150)).await;
                blob.write_at(0, vec![1; 9], WriteOptions::SYNC).await.unwrap();
            });
            assert_eq!(load(&context, "tables", &[7; 48]).await, vec![1; 9]);
        });
    }

    /// A part comes whole, and another part and the table of epoch 1 in fragments, just before these blocks. Their jobs
    /// end after them. It gives whether the node then holds each part, and whether it reads the table.
    fn held_after(blocks: &'static [(u64, Option<u64>)]) -> [bool; 3] {
        deterministic::Runner::default().start(|context| async move {
            let ids: Vec<_> = (0..4).map(|i| PrivateKey::from_seed(i).public_key()).collect();
            let net = simulated::Config {
                max_size: 1 << 20,
                max_peers_per_set: NZUsize!(4),
                disconnect_on_block: true,
                tracked_peer_sets: NZUsize!(1),
            };
            let (network, oracle) = Network::new_with_peers(context.child("net"), net, ids.clone()).await;
            network.start();
            let blocker = oracle.control(ids[0].clone());
            let sender = blocker.register(0, Quota::per_second(NZU32!(99))).await.unwrap().0;
            let params = chain_epochs::Params {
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
            let (me, plan, tick) = (ids[0].clone(), varve::Plan::plain(4), Duration::from_secs(1));
            let (pace, lifetime, partition) = (tick, tick, "p".to_string());
            let config = Config { me, params, plan, window: 4, room: 64, tick, pace, lifetime, partition };
            let (coded, mut results) = mpsc::unbounded_channel();
            let mut actor = Actor::open(context, config, Shared::new(), (sender, blocker), coded).await;
            let listings: Vec<_> = (0..4).map(|i| identity(&[i; 32]).1).collect();
            let names = Arc::new(ids.clone());
            let table = (TABLE, [9; 48]);
            let after = |height: u64, epoch: Option<u64>| {
                let open = |epoch| {
                    let mut session =
                        Session::open(Arc::new(setup(plan, &[1; 48], epoch, &listings).unwrap()), 1);
                    session.roots.table = (epoch == 1).then_some(table.1);
                    session
                };
                let board = Board { running: Roots::default(), session: epoch.map(open) };
                After { height, board, names: names.clone(), voters: names.clone() }
            };
            let [whole, cut] = [1, 2].map(|byte| Bytes::from(vec![byte; 100]));
            let [one, two] = [&whole, &cut].map(|part| (PART, log::part_digest(part)));
            let shards = [two, table].map(|name| (name.0 | SHARD, name.1));
            let streams = [(1, one), (1, shards[0]), (2, shards[0]), (1, shards[1]), (2, shards[1])];
            let wanted: Wanted<_> =
                streams.iter().map(|(i, name)| ((ids[*i].clone(), *name), (1, 999))).collect();
            actor.slots.seek(&wanted);
            actor.shelf.streams.keep(wanted);
            actor.on_final(after(7, Some(1)), None).await;
            let chunk = |name, bytes: Bytes| Message::Chunk(name, bytes.len() as u32, 0, bytes);
            for shard in shards {
                actor.on_message(ids[1].clone(), chunk(shard, fragment(4, 2, &cut))).await;
                actor.on_coded(results.recv().await.unwrap()).await;
            }
            for shard in shards {
                actor.on_message(ids[2].clone(), chunk(shard, fragment(4, 3, &cut))).await;
            }
            actor.on_message(ids[1].clone(), chunk(one, whole)).await;
            let mut late = Vec::new();
            for _ in 0..3 {
                late.extend(results.recv().await);
            }
            for (height, epoch) in blocks {
                actor.on_final(after(*height, *epoch), None).await;
            }
            assert!(actor.tables.is_empty());
            for coded in late {
                actor.on_coded(coded).await;
            }
            assert!(oracle.blocked().await.unwrap().is_empty());
            [actor.shelf.holds(&one), actor.shelf.holds(&two), actor.tables.contains_key(&table.1)]
        })
    }

    #[test]
    fn late_pieces_of_an_ended_session_are_dropped() {
        assert_eq!(held_after(&[(8, Some(1))]), [true; 3]);
        assert_eq!(held_after(&[(8, Some(1)), (9, None)]), [false, false, true]);
        assert_eq!(held_after(&[(8, Some(1)), (9, None), (10, None), (11, Some(2))]), [false, false, true]);
    }
}
