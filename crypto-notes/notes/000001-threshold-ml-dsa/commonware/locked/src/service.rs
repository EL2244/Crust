//! The form of a chain of terms whose epochs run on recorded sessions.
//!
//! A block of an epoch may record the card of a session for the next epoch, or retire the running one. The last block
//! of an epoch records nothing and is voted with lists, and a turn drops the card that its epoch recorded.

use crate::channels::{Inbox, Outbox};
use crate::desk::{Desk, Request};
use crate::forms::Certificate;
use crate::locks::{Locks, Rule, Session, Voter};
use crate::record::{Board, Records, Stored, below, find, fits, found, recorded, tab_of};
pub use crate::record::{max_record, vouched};
use crate::scheme::Scheme;
use bytes::Bytes;
use chain_core::header::{Header, epoch, is_last};
use chain_epochs::{Block, Form, Params, elector::InTurn, form::Held, rules::State};
use chain_scheme::{Backend, Digest48, Party};
use commonware_codec::{Decode, Encode};
use commonware_consensus::{simplex::types::Context, types::Epoch};
use commonware_cryptography::{Digested, Digestible, PublicKey};
use commonware_runtime::{Clock, Spawner, Supervisor};
use commonware_storage::metadata::{self, Metadata};
use commonware_utils::{
    channel::{mpsc, oneshot},
    sequence::U64,
    sync::Mutex,
};
use futures::future::{BoxFuture, FutureExt, pending};
use rand_core::CryptoRng;
use std::{
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering::SeqCst},
    },
    time::{Duration, SystemTime, UNIX_EPOCH},
};
use zeroize::Zeroizing;

const ONLY: U64 = U64::new(0);

type Parts = (Bytes, bool, Bytes);

fn parts(board: &Board) -> Parts {
    (board.running.clone(), board.retired, board.next.clone())
}

fn joined((running, retired, next): Parts) -> Board {
    Board { running, retired, next }
}

/// The settings.
#[derive(Clone)]
pub struct Config {
    /// The constants of the chain.
    pub params: Params,
    /// The most bytes that follow the record in a payload: at least the node's setting `payload`.
    pub filler: usize,
    /// The partition of the board. It belongs to the store of the chain, and is kept or lost with it.
    pub partition: String,
    /// The time after a vote within which a finalization comes on timely links, such as twice the leader's timeout.
    pub patience: Duration,
}

/// Freshet as a form of `chain-epochs`.
pub struct Service<P: PublicKey, B: Backend> {
    params: Params,
    inner: Arc<Mutex<Records>>,
    desk: Desk,
    actor: mpsc::UnboundedSender<Request<P, B>>,
    disk: mpsc::UnboundedSender<(Vec<u8>, oneshot::Sender<()>)>,
    /// What the store held at the start.
    found: Option<Stored>,
    resumed: Arc<AtomicBool>,
    clock: Arc<dyn Fn() -> SystemTime + Send + Sync>,
    patience: Duration,
    outbox: Outbox,
    coins: Arc<Zeroizing<[u8; 32]>>,
    /// The loaded holding of the epoch that runs.
    voter: Arc<Mutex<Voter>>,
}

impl<P: PublicKey, B: Backend> Clone for Service<P, B> {
    fn clone(&self) -> Self {
        Self {
            params: self.params,
            inner: self.inner.clone(),
            desk: self.desk.clone(),
            actor: self.actor.clone(),
            disk: self.disk.clone(),
            found: self.found.clone(),
            resumed: self.resumed.clone(),
            clock: self.clock.clone(),
            patience: self.patience,
            outbox: self.outbox.clone(),
            coins: self.coins.clone(),
            voter: self.voter.clone(),
        }
    }
}

/// What the caller joins to the rest of the node.
pub struct Started<P: PublicKey, B: Backend> {
    /// The form.
    pub form: Service<P, B>,
    /// For [`crate::Deliver`], under the multiplexer of certificates.
    pub inbox: Inbox,
    /// For the actor that prepares sessions.
    pub desk: Desk,
    /// For the same actor.
    pub requests: mpsc::UnboundedReceiver<Request<P, B>>,
}

/// Reads the board, so that the cards are known before any certificate is checked, and starts the task that keeps it.
pub async fn start<E, P, B>(mut context: E, config: Config) -> Started<P, B>
where
    E: Spawner + Supervisor + Clock + commonware_storage::Context + CryptoRng,
    P: PublicKey,
    B: Backend,
{
    let Config { params, filler, partition, patience } = config;
    assert!(params.max_payload >= max_record(params.max_members) + filler, "a card fits a block");
    let mut coins = Zeroizing::new([0; 32]);
    context.fill_bytes(&mut *coins);
    let config = metadata::Config { partition, codec_config: ((..).into(), ()) };
    let store = Metadata::<_, U64, Vec<u8>>::init(context.child("store"), config).await;
    // Both files of the store hold the newest board, so the loss of a file brings back no older one.
    let mut store = store.expect("the board opens").sync().await.expect("the board syncs");
    let any = || ((..).into(), (), (..).into());
    let decode = |bytes: &Vec<u8>| {
        let stored = <(u64, Parts, Parts)>::decode_cfg(Bytes::from(bytes.clone()), &((), any(), any()));
        let (at, before, after) = stored.expect("the board decodes");
        (at, joined(before), joined(after))
    };
    let found = store.get(&ONLY).map(decode);
    let time = context.child("clock");
    let (actor, requests) = mpsc::unbounded_channel();
    let (disk, mut writes) = mpsc::unbounded_channel::<(Vec<u8>, oneshot::Sender<()>)>();
    context.spawn(move |_| async move {
        while let Some((bytes, reply)) = writes.recv().await {
            store = store.put_sync(ONLY, bytes).await.expect("the board syncs");
            store = store.sync().await.expect("the board syncs");
            let _ = reply.send(());
        }
    });
    let ((outbox, inbox), desk) = (Outbox::new(true), Desk::default());
    let form = Service {
        params,
        inner: Arc::new(Mutex::new(Records::new(&found))),
        desk: desk.clone(),
        actor,
        disk,
        found,
        resumed: Arc::default(),
        clock: Arc::new(move || time.current()),
        patience,
        outbox,
        coins: Arc::new(coins),
        voter: Arc::default(),
    };
    Started { form, inbox, desk, requests }
}

async fn answer<T>(receiver: oneshot::Receiver<T>) -> T {
    match receiver.await {
        Ok(answer) => answer,
        Err(_) => pending().await,
    }
}

impl<P: PublicKey, B: Backend> Service<P, B> {
    /// The card of a recent epoch without its list, if a session serves it. There is none before `resume`, and none
    /// of an ended term after a start at its turn.
    pub fn card(&self, epoch: u64) -> Option<Bytes> {
        self.inner.lock().card(epoch).filter(|_| self.resumed.load(SeqCst))
    }

    fn write(&self, height: u64, before: &Board, after: &Board) -> oneshot::Receiver<()> {
        let (reply, written) = oneshot::channel();
        let _ = self.disk.send(((height, parts(before), parts(after)).encode().to_vec(), reply));
        written
    }

    fn session(&self, epoch: u64, party: &Party<P, B>, holds: bool) -> Option<Session> {
        let voters = party.voters();
        // Before `resume` each stored card counts, since marshal checks certificates from its start on.
        let card = self.inner.lock().card(epoch)?;
        let (setting, carded) = recorded(voters.committee().size(), voters.domain(), epoch, &card)?;
        let desk = self.desk.lock();
        let kept = desk.kept.get(&epoch).filter(|_| holds);
        let (table, holding) = kept.and_then(|kept| Some(kept[find(kept, &carded.tab)?].clone())).unzip();
        let index = party.me().map(|me| usize::from(me.index()));
        Some(Session::new(setting, carded, table, index.zip(holding)))
    }
}

impl<P: PublicKey, B: Backend> Rule for Service<P, B> {
    fn locked(&self, payload: &[u8]) -> bool {
        self.inner.lock().locked(payload)
    }

    fn stalled(&self, epoch: u64) {
        if self.inner.lock().stalled(epoch) {
            let _ = self.actor.send(Request::Retire { epoch });
        }
    }

    fn now(&self) -> Duration {
        (self.clock)().duration_since(UNIX_EPOCH).unwrap_or_default()
    }

    fn patience(&self) -> Duration {
        self.patience
    }
}

impl<P: PublicKey, B: Backend> Form<P, B> for Service<P, B> {
    const NAME: u32 = 2;
    /// A term with two equal vote keys has no session.
    const ADDRESSED: bool = true;

    type Scheme = Scheme<P, B>;
    type Elector = InTurn;

    fn scheme(&self, epoch: Epoch, party: Party<P, B>) -> Self::Scheme {
        let (at, signs, domain) = (epoch.get(), party.live().is_some(), *party.voters().domain());
        // A node with no vote key keeps no session of any epoch, on disk or in memory.
        let session = self.session(at, &party, signs);
        let below = below(at, signs, session.is_some());
        // While it keeps the store of its chain, no file of its own names an epoch after the next one.
        let _ = self.actor.send(Request::Erase { below, above: at + 1 });
        if let Some(session) = &session {
            let _ =
                self.actor.send(Request::Running { party: party.clone(), epoch: at, tab: *session.tab() });
            if signs && !session.holds() {
                self.stalled(at);
            }
        }
        if signs && self.inner.lock().open() {
            let _ = self.actor.send(Request::Begin { party: party.clone(), epoch: at + 1 });
        }
        let coins = (*self.coins).clone();
        let (rule, outbox) = (Arc::new(self.clone()), Some(self.outbox.clone()));
        let locks = session.and_then(|s| Locks::new(Arc::new(s), &domain, at, rule, outbox, coins));
        let voter = locks.as_ref().map(|locks| locks.voter.clone()).unwrap_or_default();
        std::mem::replace(&mut *self.voter.lock(), voter).end();
        Scheme::new(party, locks)
    }

    fn elector(&self, _: Epoch) -> InTurn {
        InTurn::default()
    }

    /// A list, or the salt and the signature. The lengths differ.
    fn list(certificate: &Certificate) -> Option<Bytes> {
        match certificate {
            Certificate::List(list) => Some(list.bytes().clone()),
            Certificate::Signed(bytes) => Some(bytes.clone()),
            Certificate::Salted(..) => None,
        }
    }

    fn stored(&self, epoch: Epoch, party: Party<P, B>) -> Self::Scheme {
        let (at, domain, rule) = (epoch.get(), *party.voters().domain(), Arc::new(self.clone()));
        let session = self.session(at, &party, false);
        Scheme::new(
            party,
            session.and_then(|s| Locks::new(Arc::new(s), &domain, at, rule, None, [0; 32].into())),
        )
    }

    fn build(&self, _: &Context<Digest48, P>, parent: &Header) -> Option<Bytes> {
        let (inner, desk) = (self.inner.lock(), self.desk.lock());
        Some(inner.build(self.params.length, parent, &desk.retirements, &desk.cards)?.into())
    }

    fn step(&self, block: &Digested<Block<P>>, after: &State<P>) -> bool {
        let (header, payload) = (block.inner().header(), block.inner().payload());
        let parent = {
            let inner = self.inner.lock();
            if inner.tested(&block.digest().0) {
                return true;
            }
            inner.board(&header.parent)
        };
        let after = |parent: Board| parent.after(self.params.length, &after.term.committee, header, payload);
        let Some((board, locked)) = parent.and_then(after) else { return false };
        self.inner.lock().note(&block.digest().0, header.height, board, locked);
        true
    }

    fn finalized(&self, block: &Digested<Block<P>>, after: &State<P>, _: Held) -> BoxFuture<'static, ()> {
        let (header, length) = (block.inner().header(), self.params.length);
        if is_last(length, header.height) {
            self.voter.lock().end();
        }
        let (at, mut inner) = (epoch(length, header.height + 1), self.inner.lock());
        let settled = inner.finalized(length, header, &block.digest().0, &after.term.committee);
        if let Some(tab) = settled.recorded {
            let _ = self.actor.send(Request::Recorded { epoch: at + 1, tab });
        }
        if settled.retired {
            let _ = self.actor.send(Request::Retired { epoch: at });
        }
        if settled.turn {
            // No session outlasts its term, so all files go.
            let _ = self.actor.send(Request::Erase { below: at + 1, above: at });
        }
        match settled.write {
            Some((before, board)) => answer(self.write(header.height, &before, &board)).boxed(),
            None => async {}.boxed(),
        }
    }

    /// # Panics
    ///
    /// Panics if the board is missing, of a past epoch or over a block ahead, unless the tip opens its term.
    fn resume(&self, tip: &Header, state: &State<P>, _: &Bytes, _: Held) -> BoxFuture<'static, ()> {
        let (service, height, digest) = (self.clone(), tip.height, tip.digest());
        let (committee, running) = (state.term.committee.clone(), epoch(self.params.length, height + 1));
        // A term opens on an empty board, so a start on its first block takes no board that was left behind.
        let opens = height == state.term.origin.height;
        let stored = self.found.clone().filter(|stored| !opens && fits(self.params.length, height, stored.0));
        assert!(stored.is_some() || opens, "the board does not fit the chain's store");
        async move {
            let (reply, loaded) = oneshot::channel();
            let _ = service.actor.send(Request::Load(committee.size(), reply));
            answer(loaded).await;
            if stored.is_none() {
                service.inner.lock().forget();
                answer(service.write(height, &Board::empty(), &Board::empty())).await;
            }
            let found = found(height, stored);
            // The node may have stopped before it erased the sessions that the chain did not record.
            if let Some(tab) = tab_of(&found.1.next) {
                let _ = service.actor.send(Request::Recorded { epoch: running + 1, tab });
            }
            service.inner.lock().resume(&digest, height, running, found, committee);
            service.resumed.store(true, SeqCst);
        }
        .boxed()
    }

    /// The board on disk is written anew at `resume`.
    fn fresh(&self) {
        self.inner.lock().forget();
    }

    /// It also ends if the actor has stopped.
    fn halts(&self) -> BoxFuture<'static, ()> {
        self.voter.lock().end();
        let (reply, erased) = oneshot::channel();
        let _ = self.actor.send(Request::Halt(reply));
        erased.map(drop).boxed()
    }
}
