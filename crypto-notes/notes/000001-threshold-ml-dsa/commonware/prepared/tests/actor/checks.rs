//! The actor of party 1 among four, driven call by call. Each refusal has a twin that passes.

use super::*;
use crate::board::{Board, Place, Record, max_part};
use crate::service::{LISTING, identity, setup, start};
use chain_epochs::{Form, Params, form::Fits};
use commonware_cryptography::{
    Signer as _,
    ed25519::{PrivateKey, PublicKey as Id},
};
use commonware_p2p::simulated::{self, Control, Link, Network, Oracle};
use commonware_runtime::{
    Quota, Runner as _,
    deterministic::{Context, Runner},
};
use commonware_utils::{NZU32, NZUsize, probability};
use futures::{
    FutureExt as _,
    future::{BoxFuture, ready},
    poll,
};
use std::sync::{Mutex, PoisonError, RwLock};
use varve::Plan;

const LENGTH: u64 = 100;
const JOIN: u8 = Step::Join as u8;
const DEAL: u8 = Step::Deal as u8;
const SHOW: u8 = Step::Show as u8;

struct Rig {
    actor: Actor<Context, Id, simulated::Sender<Id, Context>, Control<Id, Context>>,
    results: mpsc::UnboundedReceiver<Coded<Id>>,
    oracle: Oracle<Id, Context>,
    inboxes: Vec<simulated::Receiver<Id>>,
    ids: Arc<Vec<Id>>,
    identities: Vec<Arc<Identity>>,
    /// The set-ups for the epochs 1 and 2.
    setups: [Arc<Setup>; 2],
    height: u64,
}

/// The mark of a fault is common to the process, so a test that may set it runs alone among these.
static MARK: RwLock<()> = RwLock::new(());

fn rig<F: Future<Output = ()>>(test: impl FnOnce(Rig) -> F) {
    let _shared = MARK.read().unwrap_or_else(PoisonError::into_inner);
    Runner::default().start(|context| async move { test(Rig::new(context).await).await });
}

/// Whether the test has set the mark.
fn marks<F: Future<Output = ()>>(test: impl FnOnce(Rig) -> F) -> bool {
    struct Clears;
    impl Drop for Clears {
        fn drop(&mut self) {
            Plain::faulted().store(false, SeqCst);
        }
    }
    let (_alone, _clears) = (MARK.write().unwrap_or_else(PoisonError::into_inner), Clears);
    Runner::default().start(|context| async move { test(Rig::new(context).await).await });
    Plain::faulted().load(SeqCst)
}

impl Rig {
    async fn new(context: Context) -> Rig {
        let ids: Vec<_> = (0..4).map(|i| PrivateKey::from_seed(i).public_key()).collect();
        let net = simulated::Config {
            max_size: 1 << 20,
            max_peers_per_set: NZUsize!(4),
            disconnect_on_block: false,
            tracked_peer_sets: NZUsize!(1),
        };
        let (network, oracle) = Network::new_with_peers(context.child("net"), net, ids.clone()).await;
        network.start();
        let (blocker, quota) = (oracle.control(ids[0].clone()), Quota::per_second(NZU32!(9999)));
        let sender = blocker.register(0, quota).await.unwrap().0;
        let mut inboxes = Vec::new();
        for id in &ids[1..] {
            let (latency, jitter) = (Duration::from_millis(1), Duration::ZERO);
            let link = Link { latency, jitter, success_rate: probability!(1.0) };
            oracle.add_link(ids[0].clone(), id.clone(), link).await.unwrap();
            inboxes.push(oracle.control(id.clone()).register(0, quota).await.unwrap().1);
        }
        let params = Params {
            length: LENGTH,
            refresh: 0,
            quiet: LENGTH - 2,
            extra: LISTING,
            distinct: false,
            labelled: false,
            addressed: false,
            form: 3,
            max_members: 4,
            max_items: 8,
            max_payload: 1 << 20,
        };
        let (plan, tick) = (Plan { first: 2, count: 1, ..Plan::plain(4) }, Duration::from_secs(1));
        let (me, pace, lifetime, partition) = (ids[0].clone(), tick, 999 * tick, "p".to_string());
        let config = Config { me, params, plan, window: 40, room: 64, tick, pace, lifetime, partition };
        let (coded, results) = mpsc::unbounded_channel();
        let actor = Actor::open(context, config, Shared::new(), (sender, blocker), coded).await;
        let (identities, listings): (Vec<_>, Vec<_>) = (0..4).map(|i| identity(&[i; 32])).unzip();
        let setups = [1, 2].map(|epoch| Arc::new(setup(plan, &[1; 48], epoch, &listings).unwrap()));
        let identities = identities.into_iter().map(Arc::new).collect();
        Rig { actor, results, oracle, inboxes, ids: Arc::new(ids), identities, setups, height: 0 }
    }

    fn setup(&self) -> Arc<Setup> {
        self.setups[((self.height + 1) / LENGTH) as usize].clone()
    }

    /// The session after the next block, which begins this stage with these posts.
    fn session(&self, round: u16, stage: Stage, posts: &[(u16, Place)]) -> Session {
        let mut session = Session::open(self.setup(), self.height + 1);
        (session.round, session.stage) = (round, stage);
        posts.iter().for_each(|(j, place)| session.posts[usize::from(*j) - 1] = Some(*place));
        session
    }

    async fn take(&mut self, session: Option<Session>, joins: Option<(u16, Arc<Identity>)>) {
        self.height += 1;
        let (board, names) = (Board { running: Roots::default(), session }, self.ids.clone());
        let after = After { height: self.height, board, names: names.clone(), voters: names };
        let reply = oneshot::channel().0;
        self.actor.on_request(Request::Final { after, joins, store: None, reply }).await;
        self.settle();
    }

    /// The next block is final.
    async fn block(&mut self, round: u16, stage: Stage, posts: &[(u16, Place)]) {
        self.take(Some(self.session(round, stage, posts)), None).await;
    }

    /// The last block of the epoch is final.
    async fn end(&mut self) {
        self.height += LENGTH - 2 - self.height % LENGTH;
        self.take(None, None).await;
    }

    /// A session opens, and the node makes its join.
    async fn open(&mut self) -> Result<Made, Abort> {
        let joins = Some((1, self.identities[0].clone()));
        self.take(Some(self.session(1, Stage::Posts, &[])), joins).await;
        self.actor.job.take().expect("a step").await.unwrap()
    }

    /// The same, and the node takes no further step.
    async fn join(&mut self) {
        let _ = self.open().await;
        self.jobs().await;
    }

    fn party(&mut self) -> &mut Party {
        self.actor.party.as_mut().unwrap()
    }

    fn settle(&mut self) {
        if std::mem::take(&mut self.actor.news) {
            self.actor.settle();
        }
    }

    async fn made(&mut self, made: Result<Made, Abort>) {
        self.actor.on_made(made).await;
        self.actor.settle();
    }

    async fn from(&mut self, j: u16, message: Message) {
        self.actor.on_message(self.ids[usize::from(j) - 1].clone(), message).await;
        self.settle();
    }

    /// Party j serves a whole stream.
    async fn give(&mut self, j: u16, name: Name, bytes: &[u8]) {
        self.from(j, Message::Chunk(name, bytes.len() as u32, 0, Bytes::copy_from_slice(bytes))).await;
    }

    /// Party j serves its fragment of these bytes under the name of a piece.
    async fn shard(&mut self, j: u16, (kind, digest): Name, bytes: &[u8]) {
        self.give(j, (kind | SHARD, digest), &fragment(4, j, bytes)).await;
    }

    async fn ask(&mut self, j: u16, (kind, digest): Name) {
        self.from(j, Message::Want((kind | SHARD, digest), 0, 4, 0)).await;
    }

    /// The results of the jobs that have begun, which the actor has not seen yet.
    async fn jobs(&mut self) -> Vec<Coded<Id>> {
        self.actor.context.sleep(Duration::from_millis(20)).await;
        std::iter::from_fn(|| self.results.try_recv().ok()).collect()
    }

    async fn hand(&mut self, results: Vec<Coded<Id>>) {
        for coded in results {
            self.actor.on_coded(coded).await;
            self.settle();
        }
    }

    /// Lets all jobs end.
    async fn work(&mut self) {
        loop {
            let results = self.jobs().await;
            if results.is_empty() {
                return;
            }
            self.hand(results).await;
        }
    }

    /// What party j has received since the last call.
    async fn sent(&mut self, j: u16) -> Vec<Message> {
        self.actor.context.sleep(Duration::from_millis(20)).await;
        let inbox = &mut self.inboxes[usize::from(j) - 2];
        let next = || Message::decode_cfg(inbox.recv().now_or_never()?.unwrap().1, &()).ok();
        std::iter::from_fn(next).collect()
    }

    async fn chunks(&mut self, j: u16) -> Vec<Digest> {
        let name = |message| if let Message::Chunk(name, ..) = message { Some(name.1) } else { None };
        self.sent(j).await.into_iter().filter_map(name).collect()
    }

    async fn blocked(&self) -> Vec<u16> {
        let place = |peer| self.ids.iter().position(|id| *id == peer).unwrap() as u16 + 1;
        self.oracle.blocked().await.unwrap().into_iter().map(|(_, peer)| place(peer)).collect()
    }

    fn pool(&self) -> Vec<Entry> {
        self.actor.shared.lock().pool.clone()
    }

    fn holds(&self, name: Name) -> bool {
        self.actor.shelf.holds(&name)
    }

    /// A post of party j under its listed key.
    fn seal(&self, j: u16, step: u8, body: &[u8], parts: &[Vec<u8>]) -> Bytes {
        let key = self.identities[usize::from(j) - 1].signing_key();
        posts::split(&log::seal(key, j, &self.setup().sid, step, body, parts, &[0; 32]).unwrap()).unwrap().0
    }

    /// A dealing of party j with parts of this length, the first for the node.
    fn dealing(&self, j: u16, length: usize) -> (Place, Bytes, Vec<Vec<u8>>) {
        let parts: Vec<_> = (0..4).map(|reader| vec![16 * j as u8 + reader; length]).collect();
        let signed = self.seal(j, DEAL, &[], &parts);
        let post = Post { step: DEAL, size: signed.len() as u32, digest: posts::digest(&signed) };
        (Place { post, heads: 0, owed: 0, show: None, bundles: 0 }, signed, parts)
    }

    /// The node holds the dealing of party 2, which owes party 3 its part and has named the bundle.
    fn shown(&mut self) -> (Place, Vec<u8>, Name) {
        let (place, signed, parts) = self.dealing(2, 9);
        let bundle = posts::bundle(&[parts[2].clone().into()]);
        let show = Some((bundle.len() as u32, posts::bundle_digest(&bundle)));
        self.actor.put(head(&place), signed, 2);
        self.actor.put(part(&parts[0]), parts[0].clone().into(), 2);
        (Place { heads: 0b1011, owed: only(3), show, ..place }, bundle, part(&parts[2]))
    }

    /// All parties run the session on an ideal log. It gives them with their signatures on the root.
    fn run(&self) -> Vec<(varve::Member, Vec<u8>)> {
        let setup = self.setup();
        let at = |(j, me): (u16, &Arc<Identity>)| varve::Member::at(&setup, me, j, &[9; 32]).unwrap();
        let (mut members, mut replies): (Vec<_>, _) =
            ((1..).zip(&self.identities).map(at).collect(), Vec::new());
        while members[0].posted().0 != Some(Step::Show) {
            let steps = (1..).zip(&mut members).zip(&self.identities);
            replies = steps
                .map(|((j, member), me)| member.round(&setup, me, &log::deliver(&replies, j)).unwrap())
                .collect();
        }
        members.into_iter().zip(replies).collect()
    }

    /// They go on to make the keys. It gives party 1 with its signature on their root.
    fn keys(&self) -> (varve_keys::Member, Vec<u8>) {
        let (setup, (members, mut replies)): (_, (Vec<_>, Vec<_>)) =
            (self.setup(), self.run().into_iter().unzip());
        let next = |(j, mut member): (u16, varve::Member)| {
            let done = member.finish(&setup, &log::deliver(&replies, j)).unwrap();
            varve_keys::Member::new(&setup, j, &done.table, done.carry.unwrap()).ok().unwrap()
        };
        let mut members: Vec<_> = (1..).zip(members).map(next).collect();
        replies.clear();
        while members[0].posted().0 != Some(KeyStep::Show) {
            let steps = (1..).zip(&mut members).zip(&self.identities);
            replies = steps
                .map(|((j, member), me)| member.round(&setup, me, &log::deliver(&replies, j)).unwrap())
                .collect();
        }
        (members.swap_remove(0), replies.swap_remove(0))
    }

    /// A table with its join list, as it is stored, and the entry for its root.
    fn table(&self) -> (Stored, Entry) {
        let (mut members, replies): (Vec<_>, Vec<_>) = self.run().into_iter().unzip();
        let joins = members[0].joins().unwrap().to_vec();
        let done = members[0].finish(&self.setup(), &log::deliver(&replies, 1)).unwrap();
        let (root, cover) = (done.table.root(), posts::cover(&self.setup(), &done.table).into());
        let bytes = posts::store(&joins, &done.table.to_bytes()).into();
        let stored = Stored::read(self.setup(), &root, bytes).unwrap();
        (stored, Entry::Root { root, cover, proof: done.proof.into() })
    }

    /// The parties whose signatures on this root the node keeps.
    fn vouched(&self, signed: &Bytes) -> Vec<u16> {
        let held = self.actor.gate.quorum(signed[4], &Some(signed.clone()), 0).unwrap();
        held.into_iter().map(|(j, ..)| j).collect()
    }

    async fn ticks(&mut self, count: u64) {
        for _ in 0..count {
            self.actor.on_tick().await;
        }
    }
}

fn head(place: &Place) -> Name {
    (HEAD, place.post.digest)
}

fn part(bytes: &[u8]) -> Name {
    (PART, log::part_digest(bytes))
}

/// The same bytes, with one bit near the end changed if `spoiled`.
fn spoil(bytes: &[u8], spoiled: bool) -> Vec<u8> {
    let mut bytes = bytes.to_vec();
    let at = bytes.len() - 5;
    bytes[at] ^= u8::from(spoiled);
    bytes
}

#[test]
fn an_own_entry_leaves_only_if_its_signature_passes() {
    for faulty in [false, true] {
        let marked = marks(|mut rig| async move {
            rig.join().await;
            rig.party().identity = rig.identities[usize::from(faulty)].clone();
            rig.block(1, Stage::Heads, &[]).await;
            assert_eq!([rig.pool().is_empty(), rig.sent(2).await.is_empty()], [faulty; 2]);
        });
        assert_eq!(marked, faulty);
    }
}

/// The join and the signatures on both roots. A post that the member drops as it leaves is tested too.
#[test]
fn an_own_post_under_the_listed_key_leaves_only_if_its_signature_passes() {
    for (step, faulty, leaves) in (0..12).map(|k| ([JOIN, SHOW, 0][k / 4], k & 1 != 0, k & 2 != 0)) {
        let marked = marks(|mut rig| async move {
            let Ok(Made::Post(mut member, mut reply, _)) = rig.open().await else { panic!("a join") };
            if step == SHOW {
                let (shows, signed) = rig.run().swap_remove(0);
                (member, reply) = (Member::Table(Box::new(shows)), signed);
            } else if step != JOIN {
                let (shows, signed) = rig.keys();
                (member, reply) = (Member::Keys(Box::new(shows)), signed);
            }
            let reply = spoil(&reply, faulty);
            let beside = Beside { named: name_post(&reply), table: None };
            let made = Ok(Made::Post(member, reply.clone(), beside));
            if leaves {
                rig.actor.job = Some(rig.actor.context.child("job").spawn(move |_| async move { made }));
                return rig.end().await;
            }
            rig.made(made).await;
            let kept = rig.party().vouch.is_some() || rig.holds((HEAD, posts::digest(&reply)));
            assert_eq!([kept, !rig.sent(2).await.is_empty()], [!faulty; 2]);
        });
        assert_eq!(marked, faulty);
    }
}

#[test]
fn a_step_that_cannot_sign_is_a_fault() {
    for (abort, fault) in [(Abort::TooFew, false), (Abort::Signing, true)] {
        for form in 0..3 {
            let marked = marks(|mut rig| async move {
                rig.join().await;
                match form {
                    0 => rig.made(Err(abort)).await,
                    1 => rig.made(Ok(Made::Stopped(abort, None))).await,
                    _ => {
                        let job = rig.actor.context.child("job").spawn(move |_| async move { Err(abort) });
                        rig.actor.job = Some(job);
                        rig.end().await;
                    }
                }
            });
            assert_eq!(marked, fault);
        }
    }
}

#[test]
fn a_halt_waits_for_the_running_step() {
    rig(|mut rig| async move {
        rig.join().await;
        let (start, step) = (rig.actor.context.current(), Duration::from_secs(1));
        rig.actor.job = Some(rig.actor.context.child("job").spawn(move |context| async move {
            context.sleep(step).await;
            Err(Abort::TooFew)
        }));
        let ((reply, left), clock) = (oneshot::channel(), rig.actor.context.child("clock"));
        let left = async { left.await.map(|()| clock.current()) };
        let ((), left) = futures::join!(rig.actor.on_request(Request::Halt(reply)), left);
        assert!(left.unwrap() >= start + step && rig.actor.party.is_none());
    });
}

#[test]
fn a_halt_waits_for_the_actor_unless_it_has_stopped() {
    for stopped in [false, true] {
        rig(|rig| async move {
            let blocker = rig.oracle.control(rig.ids[0].clone());
            let channel = blocker.register(1, Quota::per_second(NZU32!(9))).await.unwrap();
            let (context, partition) = (&rig.actor.context, "other".to_string());
            let config = Config { partition, ..rig.actor.config.clone() };
            let (service, actor) = start::<_, _, 2>(context.child("other"), config, blocker, channel);
            if stopped {
                actor.abort();
                let _ = actor.await;
            }
            let mut halts = Form::<Id, Plain>::halts(&service);
            assert_eq!(poll!(&mut halts).is_ready(), stopped);
            if !stopped {
                halts.await;
            }
        });
    }
}

#[test]
fn no_step_begins_after_a_fault() {
    for fault in [false, true] {
        marks(|mut rig| async move {
            Plain::faulted().store(fault, SeqCst);
            let joins = Some((1, rig.identities[0].clone()));
            rig.take(Some(rig.session(1, Stage::Posts, &[])), joins).await;
            assert_eq!(rig.actor.job.is_none(), fault);
        });
    }
}

/// The chain names a table and keys. The keys lie on disk or come in fragments, and the table may be lacking.
#[test]
fn keys_are_kept_only_if_the_table_has_tested_them() {
    for (stored, case) in
        [true, false].into_iter().flat_map(|at| ["true", "false", "no table"].map(|c| (at, c)))
    {
        rig(|mut rig| async move {
            let (table, folder) = (rig.table().0, rig.actor.folder(1));
            let (root, run) = (table.prepared.table.root(), table.prepared.table.head.run);
            let keys = varve_keys::hash::keys_root(
                &rig.setup().sid,
                &run,
                &varve_keys::hash::key_leaf(&run, 2, &[]),
            );
            // The view has no key. The false form adds a step to its path.
            let bytes = if case == "false" { [&[0, 1][..], &[0; 48]].concat() } else { vec![0, 0] };
            if stored {
                save(&rig.actor.context, &folder, &keys, bytes.clone().into()).await;
            }
            if !stored || case != "no table" {
                save(&rig.actor.context, &folder, &root, table.bytes.clone()).await;
            }
            let mut session = rig.session(20, Stage::Posts, &[]);
            session.roots = Roots { table: Some(root), size: table.bytes.len() as u32, keys: Some(keys) };
            rig.take(Some(session), None).await;
            rig.work().await;
            if !stored {
                rig.shard(2, (KEYS, keys), &bytes).await;
                rig.work().await;
                rig.shard(3, (KEYS, keys), &bytes).await;
                if case == "no table" {
                    rig.actor.shared.lock().tables.clear();
                }
                rig.work().await;
                let file = load(&rig.actor.context, &folder, &keys).await;
                assert_eq!(file.is_empty(), case != "true");
            }
            let taken = rig.actor.shared.lock().keys.contains_key(&1);
            assert_eq!([taken, rig.holds((KEYS, keys))], [case == "true"; 2], "{stored} {case}");
            assert!(rig.blocked().await.is_empty());
        });
    }
}

/// Party 4 asks for a fragment of keys that the node still lacks.
#[test]
fn a_request_for_keys_is_served_once_they_are_rebuilt() {
    rig(|mut rig| async move {
        let (table, folder) = (rig.table().0, rig.actor.folder(1));
        let (root, run) = (table.prepared.table.root(), table.prepared.table.head.run);
        let leaf = varve_keys::hash::key_leaf(&run, 2, &[]);
        let keys = varve_keys::hash::keys_root(&rig.setup().sid, &run, &leaf);
        save(&rig.actor.context, &folder, &root, table.bytes.clone()).await;
        let mut session = rig.session(20, Stage::Posts, &[]);
        session.roots = Roots { table: Some(root), size: table.bytes.len() as u32, keys: Some(keys) };
        rig.take(Some(session), None).await;
        rig.work().await;
        rig.ask(4, (KEYS, keys)).await;
        for j in [2, 3] {
            assert!(rig.chunks(4).await.is_empty());
            rig.shard(j, (KEYS, keys), &[0, 0]).await;
            rig.work().await;
        }
        assert_eq!(rig.chunks(4).await, [keys]);
    });
}

/// A part that came under a larger bound is not named, and nothing is waited for in its place.
#[test]
fn a_receipt_names_no_part_above_the_bound_of_its_step() {
    for (more, named) in [(0, 0b110), (1, 0b100)] {
        rig(|mut rig| async move {
            rig.join().await;
            let most = max_part(&rig.setup(), DEAL);
            let mut posts = Vec::new();
            for (j, length) in [(2, most + more), (3, most)] {
                let (place, signed, parts) = rig.dealing(j, length);
                rig.actor.put(head(&place), signed, 2);
                rig.actor.put(part(&parts[0]), parts[0].clone().into(), 2);
                posts.push((j, place));
            }
            rig.block(2, Stage::Heads, &posts).await;
            let [Entry::Heads { heads, parts, .. }] = rig.pool()[..] else { panic!("one receipt") };
            assert_eq!((heads, parts), (0b110, named));
        });
    }
}

#[test]
fn a_piece_is_held_only_under_its_digest() {
    for (kind, spoiled) in [HEAD, PART, BUNDLE].into_iter().flat_map(|kind| [(kind, false), (kind, true)]) {
        rig(|mut rig| async move {
            rig.join().await;
            let (name, bytes) = if kind == BUNDLE {
                let (place, bundle, _) = rig.shown();
                rig.block(2, Stage::Bundles, &[(2, place)]).await;
                ((BUNDLE, place.show.unwrap().1), bundle)
            } else {
                let (place, signed, parts) = rig.dealing(2, 9);
                if kind == PART {
                    rig.actor.put(head(&place), signed.clone(), 2);
                }
                rig.block(2, Stage::Heads, &[(2, place)]).await;
                if kind == PART {
                    (part(&parts[0]), parts[0].clone())
                } else {
                    (head(&place), signed.to_vec())
                }
            };
            rig.give(2, name, &spoil(&bytes, spoiled)).await;
            rig.work().await;
            assert_eq!((rig.holds(name), rig.blocked().await.is_empty()), (!spoiled, !spoiled), "{kind}");
        });
    }
}

/// Parties 3 and 4 hold the head of party 2. They serve its fragments, those of other bytes, or a false one.
#[test]
fn a_rebuilt_piece_is_held_only_under_its_digest() {
    for case in ["true", "other bytes", "false fragment"] {
        rig(|mut rig| async move {
            rig.join().await;
            let (place, signed, _) = rig.dealing(2, 9);
            rig.block(2, Stage::Shows, &[(2, Place { heads: 0b1110, ..place })]).await;
            let bytes = spoil(&signed, case == "other bytes");
            rig.shard(3, head(&place), &bytes).await;
            let own = spoil(&fragment(4, 4, &bytes), case == "false fragment");
            rig.give(4, (HEAD | SHARD, place.post.digest), &own).await;
            rig.work().await;
            assert_eq!(rig.holds(head(&place)), case == "true");
            assert_eq!(rig.blocked().await, if case == "false fragment" { vec![4] } else { vec![] });
        });
    }
}

#[test]
fn a_signature_on_a_root_is_taken_from_its_signer_once() {
    rig(|mut rig| async move {
        rig.join().await;
        let [two, three, four] = [2, 3, 4].map(|j| rig.seal(j, SHOW, &[7; 48], &[]));
        rig.from(2, Message::Vouch(two.clone())).await;
        assert_eq!(rig.vouched(&two), [2]);
        // The first valid one stays.
        let other = rig.seal(2, SHOW, &[8; 48], &[]);
        rig.from(2, Message::Vouch(other.clone())).await;
        assert_eq!((rig.vouched(&two), rig.vouched(&other)), (vec![2], vec![]));
        // A valid post of another step, and one that names parts, are no such signatures and cost no test.
        for unfit in [rig.seal(3, JOIN, &[7; 48], &[]), rig.seal(3, SHOW, &[7; 48], &vec![Vec::new(); 4])] {
            rig.from(3, Message::Vouch(unfit.clone())).await;
            assert!(rig.vouched(&unfit).is_empty());
        }
        rig.from(3, Message::Vouch(three.clone())).await;
        assert_eq!(rig.vouched(&two), [2, 3]);
        // After one that is relayed or false, no other is tested in the interval.
        for refused in [three, spoil(&four, true).into()] {
            rig.from(4, Message::Vouch(refused)).await;
            rig.from(4, Message::Vouch(four.clone())).await;
            assert_eq!(rig.vouched(&two), [2, 3]);
            rig.ticks(REPEAT).await;
        }
        rig.from(4, Message::Vouch(four)).await;
        assert_eq!(rig.vouched(&two), [2, 3, 4]);
        rig.end().await;
        assert!(rig.vouched(&two).is_empty());
    });
}

#[test]
fn a_member_ends_on_a_quorum_of_signatures_on_its_own_root() {
    rig(|mut rig| async move {
        rig.join().await;
        let mut shows = rig.run();
        let (member, reply) = shows.remove(0);
        let root = posts::body(&reply).unwrap().to_vec();
        let beside = Beside { named: name_post(&reply), table: None };
        rig.made(Ok(Made::Post(Member::Table(Box::new(member)), reply, beside))).await;
        let (other, later) = (rig.seal(3, SHOW, &[7; 48], &[]), rig.seal(3, KeyStep::Show as u8, &root, &[]));
        for (j, signed) in [(2, shows[0].1.clone().into()), (3, other), (3, later)] {
            rig.from(j, Message::Vouch(signed)).await;
            assert!(rig.actor.job.is_none());
        }
        rig.from(4, Message::Vouch(shows[2].1.clone().into())).await;
        assert!(matches!(rig.actor.job.take().unwrap().await, Ok(Ok(Made::Table(_)))));
    });
}

#[test]
fn a_root_is_pooled_only_if_it_passes_in_the_running_session() {
    for case in ["true", "false", "late"] {
        rig(|mut rig| async move {
            rig.join().await;
            let Entry::Root { root, cover, proof } = rig.table().1 else { unreachable!() };
            let first =
                Entry::Root { root, cover: cover.clone(), proof: spoil(&proof, case == "false").into() };
            rig.from(2, Message::Entry(first)).await;
            let tested = rig.jobs().await;
            if case == "late" {
                rig.end().await;
                rig.join().await;
            }
            rig.hand(tested).await;
            assert_eq!(rig.pool().len(), usize::from(case == "true"));
            if case == "false" {
                // One root for each peer and interval goes to a test.
                for (ticks, pooled) in [(0, 0), (REPEAT, 1)] {
                    rig.ticks(ticks).await;
                    let again = Entry::Root { root, cover: cover.clone(), proof: proof.clone() };
                    rig.from(2, Message::Entry(again)).await;
                    rig.work().await;
                    assert_eq!(rig.pool().len(), pooled);
                }
            }
        });
    }
}

/// The node holds the heads of parties 2 and 3, which stand. Each lacks that of the other, and party 4 lacks both.
async fn standing(rig: &mut Rig) -> [Name; 2] {
    rig.join().await;
    let mut posts = Vec::new();
    for j in [2, 3] {
        let key = rig.identities[0].signing_key();
        let signed = log::seal(key, j, &[0; 48], JOIN, &[], &[], &[0; 32]).unwrap();
        let post = Post { step: JOIN, size: signed.len() as u32, digest: posts::digest(&signed) };
        rig.actor.put((HEAD, post.digest), signed.into(), 2);
        posts.push((j, Place { post, heads: only(1) | only(j), owed: 0, show: None, bundles: 0 }));
    }
    rig.block(1, Stage::Shows, &posts).await;
    [head(&posts[0].1), head(&posts[1].1)]
}

#[test]
fn a_holder_codes_one_piece_at_a_time_for_a_peer_and_each_piece_once() {
    rig(|mut rig| async move {
        let [one, two] = standing(&mut rig).await;
        for (j, name) in [(4, one), (4, two), (3, one)] {
            rig.ask(j, name).await;
        }
        let first = rig.jobs().await;
        assert_eq!(first.len(), 1);
        rig.hand(first).await;
        assert_eq!((rig.chunks(3).await, rig.chunks(4).await), (vec![one.1], vec![one.1]));
        rig.work().await;
        assert_eq!(rig.chunks(4).await, [two.1]);
        // Side by side for two peers.
        rig.end().await;
        standing(&mut rig).await;
        rig.ask(2, two).await;
        rig.ask(3, one).await;
        assert_eq!(rig.jobs().await.len(), 2);
    });
}

/// The same head stands again in the next session.
#[test]
fn a_fragment_for_an_ended_session_is_dropped_and_bars_no_other() {
    rig(|mut rig| async move {
        let [one, _] = standing(&mut rig).await;
        rig.ask(4, one).await;
        let late = rig.jobs().await;
        rig.end().await;
        standing(&mut rig).await;
        rig.ask(4, one).await;
        let new = rig.jobs().await;
        assert_eq!((late.len(), new.len()), (1, 1));
        rig.hand(late).await;
        assert_eq!(rig.chunks(4).await.len(), 0);
        rig.hand(new).await;
        assert_eq!(rig.chunks(4).await, [one.1]);
    });
}

/// The fragment of party 3 is at work while the piece is given up and sought again.
#[test]
fn shards_count_only_in_the_slot_from_which_they_came() {
    for again in [false, true] {
        rig(|mut rig| async move {
            rig.join().await;
            let (place, signed, _) = rig.dealing(2, 9);
            let posts = [(2, Place { heads: 0b1110, ..place })];
            rig.block(2, Stage::Shows, &posts).await;
            rig.shard(3, head(&place), &signed).await;
            let late = rig.jobs().await;
            if again {
                rig.block(3, Stage::Posts, &[]).await;
                // The holder confirms the withdrawal.
                rig.give(4, (HEAD | SHARD, place.post.digest), &[]).await;
                rig.block(3, Stage::Shows, &posts).await;
            }
            rig.hand(late).await;
            rig.shard(4, head(&place), &signed).await;
            let last = rig.jobs().await;
            assert_eq!(last.len(), 1);
            rig.hand(last).await;
            assert_eq!(rig.holds(head(&place)), !again);
        });
    }
}

/// The fragment of party 4 waits behind that of party 3.
#[test]
fn waiting_fragments_go_with_their_session() {
    for ends in [false, true] {
        rig(|mut rig| async move {
            rig.join().await;
            let (place, signed, _) = rig.dealing(2, 9);
            let posts = [(2, Place { heads: 0b1110, ..place })];
            rig.block(2, Stage::Shows, &posts).await;
            rig.shard(3, head(&place), &signed).await;
            rig.shard(4, head(&place), &signed).await;
            let late = rig.jobs().await;
            assert_eq!(late.len(), 1);
            if ends {
                rig.end().await;
                rig.join().await;
                rig.block(2, Stage::Shows, &posts).await;
            }
            rig.hand(late).await;
            assert_eq!(rig.jobs().await.is_empty(), ends);
        });
    }
}

/// The same show stands again in the next session, while the first test of its bundle runs.
#[test]
fn the_test_of_a_bundle_counts_only_in_its_own_round() {
    rig(|mut rig| async move {
        rig.join().await;
        let (place, bundle, owed) = rig.shown();
        let (mut tests, name) = (Vec::new(), (BUNDLE, place.show.unwrap().1));
        for again in [false, true] {
            if again {
                let held = [head(&place), name].map(|name| (name, rig.actor.shelf.data(&name).unwrap()));
                rig.end().await;
                rig.join().await;
                held.into_iter().for_each(|(name, bytes)| rig.actor.put(name, bytes, 2));
            } else {
                rig.actor.put(name, bundle.clone().into(), 2);
            }
            rig.block(2, Stage::Bundles, &[(2, place)]).await;
            tests.push(rig.jobs().await);
        }
        for (results, counts) in tests.into_iter().zip([false, true]) {
            assert_eq!(results.len(), 1);
            rig.hand(results).await;
            assert_eq!(rig.holds(owed), counts);
        }
    });
}

/// The node owes party 3 a part, and its bundle is made while the round closes and it owes another.
#[test]
fn an_own_bundle_is_shown_only_for_its_own_post() {
    for late in [false, true] {
        rig(|mut rig| async move {
            rig.join().await;
            let mut bundles = Vec::new();
            for round in 2..3 + u16::from(late) {
                let (place, signed, parts) = rig.dealing(1, usize::from(round));
                rig.actor.put(head(&place), signed, 3);
                rig.actor.put(part(&parts[2]), parts[2].clone().into(), 3);
                rig.block(round, Stage::Shows, &[(1, Place { heads: 0b1111, owed: only(3), ..place })]).await;
                bundles.push(rig.jobs().await);
            }
            for (results, shown) in bundles.into_iter().zip([!late, true]) {
                assert_eq!(results.len(), 1);
                rig.hand(results).await;
                assert_eq!(rig.pool().len(), usize::from(shown));
            }
        });
    }
}

#[test]
fn an_entry_leaves_again_after_three_ticks_and_then_at_intervals() {
    rig(|mut rig| async move {
        let join = rig.open().await;
        rig.ticks(2).await;
        rig.made(join).await;
        let mut sent = vec![rig.sent(2).await.len()];
        for _ in 3..=16 {
            rig.ticks(1).await;
            sent.push(rig.sent(2).await.len());
        }
        assert_eq!(sent, [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]);
    });
}

/// A store that holds no block, and notes those that it is given.
#[derive(Default)]
struct Taken(Mutex<Vec<(Round, Digest)>>);

impl Blocks<Id> for Taken {
    fn holds(&self, _: Round, _: Digest48, _: Fits<Id>) -> BoxFuture<'static, bool> {
        ready(false).boxed()
    }

    fn take(&self, round: Round, block: Block<Id>) -> BoxFuture<'static, ()> {
        self.0.lock().unwrap().push((round, block.digest().0));
        ready(()).boxed()
    }
}

/// Two voters announce a block for view 7, and serve fragments of it or of another block.
#[test]
fn a_rebuilt_block_is_taken_only_with_its_digest_and_view() {
    for case in ["true", "another block", "another view"] {
        rig(|mut rig| async move {
            let store = Arc::new(Taken::default());
            rig.actor.on_request(Request::Attach(store.clone())).await;
            rig.take(None, None).await;
            let params = rig.actor.config.params;
            let block = |parent| {
                let record = Record { view: if case == "another view" { 8 } else { 7 }, ..Record::default() };
                Block::<Id>::new(&params, 2, [parent; 48], [0; 48], vec![], None, record.to_bytes().into())
                    .unwrap()
            };
            let (digest, bytes) =
                (block(1).digest().0, block(if case == "another block" { 2 } else { 1 }).encode());
            for j in [2, 3] {
                rig.from(j, Message::Have(2, 7, digest, fragment(4, j, &bytes).len() as u32)).await;
            }
            rig.work().await;
            for j in [2, 3] {
                rig.shard(j, (BLOCK, digest), &bytes).await;
                rig.work().await;
            }
            let taken = [(Round::new(Epoch::new(0), View::new(7)), digest)];
            assert_eq!(store.0.lock().unwrap()[..], taken[..usize::from(case == "true")], "{case}");
            assert!(!rig.holds((BLOCK, digest)));
        });
    }
}

/// The last round in which the node holds a piece, up to round 9.
async fn last_round(rig: &mut Rig, name: Name, from: u16) -> u16 {
    for round in from..10 {
        rig.block(round, Stage::Posts, &[]).await;
        if !rig.holds(name) {
            return round - 1;
        }
    }
    9
}

/// A head comes in round 2, whole or in fragments. It may be one of round 3, so it stays until round 5 has closed,
/// and while the member is at work in an older round.
#[test]
fn a_piece_stays_until_the_round_after_the_next_has_closed() {
    for (whole, working, last) in [(true, 0, 5), (false, 0, 5), (true, 3, 9), (true, 4, 5)] {
        rig(|mut rig| async move {
            let Ok(Made::Post(member, ..)) = rig.open().await else { panic!("a join") };
            (rig.party().member, rig.party().round) = ((working > 0).then_some(member), working);
            let (place, signed, _) = rig.dealing(2, 9);
            rig.block(2, Stage::Shows, &[(2, Place { heads: 0b1110, ..place })]).await;
            if whole {
                rig.give(2, head(&place), &signed).await;
            } else {
                rig.shard(3, head(&place), &signed).await;
                rig.shard(4, head(&place), &signed).await;
            }
            rig.work().await;
            assert_eq!(last_round(&mut rig, head(&place), 3).await, last, "{whole} {working}");
        });
    }
}

/// A head and its part came for round 2, and a post that names them counts in round 4.
#[test]
fn what_counts_is_kept_from_its_round_on() {
    for (kind, counts) in [(HEAD, false), (HEAD, true), (PART, false), (PART, true)] {
        rig(|mut rig| async move {
            rig.join().await;
            let (place, signed, parts) = rig.dealing(2, 9);
            rig.actor.put(head(&place), signed, 2);
            rig.actor.put(part(&parts[0]), parts[0].clone().into(), 2);
            let name = if kind == HEAD { head(&place) } else { part(&parts[0]) };
            let mut session = rig.session(5, Stage::Posts, &[]);
            session.closed = Some(Arc::new(vec![None, counts.then_some(place), None, None]));
            rig.take(Some(session), None).await;
            assert_eq!(rig.holds(name), counts);
            assert_eq!(last_round(&mut rig, name, 6).await, if counts { 6 } else { 5 });
        });
    }
}

#[test]
fn a_table_stays_until_the_epoch_that_it_serves_has_ended() {
    rig(|mut rig| async move {
        rig.join().await;
        let (table, (place, signed, _)) = (rig.table().0, rig.dealing(2, 9));
        let name = (TABLE, table.prepared.table.root());
        rig.actor.hold(1, table).await;
        rig.actor.put(head(&place), signed, 2);
        rig.end().await;
        assert_eq!([rig.holds(name), rig.holds(head(&place))], [true, false]);
        rig.height += 1;
        rig.end().await;
        assert!(!rig.holds(name));
    });
}

/// The table is named while a root for it is under test.
#[test]
fn a_tested_root_counts_only_beside_the_roots_of_its_test() {
    for named in [false, true] {
        rig(|mut rig| async move {
            rig.join().await;
            let (table, entry) = rig.table();
            rig.from(2, Message::Entry(entry)).await;
            let tested = rig.jobs().await;
            let mut session = rig.session(9, Stage::Posts, &[]);
            session.roots.table = named.then_some(table.prepared.table.root());
            rig.take(Some(session), None).await;
            rig.hand(tested).await;
            assert_eq!(rig.pool().is_empty(), named);
        });
    }
}

#[test]
fn a_signature_on_the_table_is_repeated_until_the_table_is_named() {
    for named in [false, true] {
        rig(|mut rig| async move {
            rig.join().await;
            rig.party().vouch = Some(rig.seal(1, SHOW, &[7; 48], &[]));
            let mut session = rig.session(9, Stage::Posts, &[]);
            session.roots.table = named.then_some([7; 48]);
            rig.take(Some(session), None).await;
            rig.ticks(REPEAT).await;
            let vouches = rig.sent(2).await.iter().any(|message| matches!(message, Message::Vouch(_)));
            assert_eq!(vouches, !named);
        });
    }
}

#[test]
fn a_piece_stays_while_a_step_of_its_round_runs() {
    for runs in [false, true] {
        rig(|mut rig| async move {
            rig.join().await;
            rig.party().round = 2;
            let step = |_| futures::future::pending();
            rig.actor.job = runs.then(|| rig.actor.context.child("job").spawn(step));
            let (place, signed, _) = rig.dealing(2, 9);
            rig.actor.put(head(&place), signed, 2);
            assert_eq!(last_round(&mut rig, head(&place), 3).await, if runs { 9 } else { 4 });
        });
    }
}

/// The table of epoch 1 lies on disk. A read of it may end after that epoch.
#[test]
fn stored_tables_go_with_their_epoch() {
    for late in [false, true] {
        rig(|mut rig| async move {
            let (table, folder) = (rig.table().0, rig.actor.folder(1));
            let root = table.prepared.table.root();
            save(&rig.actor.context, &folder, &root, table.bytes.clone()).await;
            rig.block(1, Stage::Posts, &[]).await;
            let read = rig.jobs().await;
            assert_eq!(read.len(), 1);
            rig.end().await;
            assert!(rig.actor.context.scan(&folder).await.is_ok() && rig.actor.tables.contains_key(&root));
            rig.height += 1;
            rig.end().await;
            assert!(rig.actor.context.scan(&folder).await.is_err() && rig.actor.tables.is_empty());
            if late {
                save(&rig.actor.context, &folder, &root, table.bytes).await;
                rig.hand(read).await;
                assert!(rig.actor.context.scan(&folder).await.is_err() && !rig.holds((TABLE, root)));
            }
        });
    }
}

#[test]
fn a_member_waits_for_data_until_two_later_rounds_have_closed() {
    rig(|mut rig| async move {
        let join = rig.open().await;
        rig.made(join).await;
        let mut session = rig.session(2, Stage::Posts, &[]);
        session.closed = Some(Arc::new(vec![None, Some(rig.dealing(2, 9).0), None, None]));
        rig.take(Some(session), None).await;
        for (round, waits) in [(3, true), (4, false)] {
            rig.block(round, Stage::Posts, &[]).await;
            assert_eq!(rig.party().member.is_some(), waits);
        }
    });
}
