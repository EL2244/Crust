//! What a node knows of the session of an epoch, shared among its tasks.

use crate::channels::Outbox;
use crate::ext::Host;
use crate::forms::Certificate;
use crate::held::{Held, Scope, State};
use crate::notes::{Known, Notes};
use crate::session::row;
pub use crate::session::{Session, members, message, note};
use chain_core::{Digest, vote::Proposal};
use chain_scheme::{Backend, Party};
use commonware_cryptography::PublicKey;
use commonware_utils::sync::Mutex;
#[cfg(feature = "mocks")]
use freshet::stored;
use freshet::{Carded, Opened, card};
use std::{
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering::SeqCst},
    },
    time::Duration,
};
use zeroize::Zeroizing;

/// What the chain tells the scheme, and hears from it.
pub trait Rule: Send + Sync + 'static {
    /// Whether the block with this digest is voted with locks. It is a function of the block and its ancestors, and
    /// false for a block that the node has not tested.
    fn locked(&self, payload: &[u8]) -> bool;

    /// Too many views of a turn of leaders that has had time to end brought no finalization.
    fn stalled(&self, epoch: u64);

    /// The time. A step of the clock moves a retirement, and nothing else.
    fn now(&self) -> Duration;

    /// The time after a vote within which a finalization comes on timely links.
    fn patience(&self) -> Duration;
}

/// The session with the node's holding, which only the node's own votes read.
#[derive(Clone, Default)]
pub(crate) struct Voter(Arc<Mutex<Option<Arc<Session>>>>);

impl Voter {
    /// Drops the holding, whatever work on held votes waits, once a row or share that is being formed is done. Its
    /// vote may still be signed.
    pub(crate) fn end(&self) {
        *self.0.lock() = None;
    }
}

/// Why the node casts no vote.
pub(crate) enum Refusal {
    /// The holding bars it, or the two computations of a row or share differ.
    Fault,
    /// The holding has ended, and with it the marks of earlier votes.
    Ended,
}

/// Sets the mark of a fault in signing if its scope ends in a panic.
pub(crate) struct Unwinds<'a>(pub &'a AtomicBool);

impl Drop for Unwinds<'_> {
    fn drop(&mut self) {
        self.0.fetch_or(std::thread::panicking(), SeqCst);
    }
}

/// The same session with no holding.
fn bare(session: &Session) -> Option<Session> {
    let front = card::front(&session.carded.tab, &session.carded.terms);
    let carded = Carded::read(&session.setting, &front).ok()?.0;
    let bare = Session::new(session.setting.clone(), carded, session.table.clone(), None);
    #[cfg(test)]
    let bare = Session { faults: session.faults, ..bare };
    Some(bare)
}

/// The session of an epoch at one node.
pub struct Locks {
    /// Its session has no holding.
    pub(crate) scope: Scope,
    pub(crate) voter: Voter,
    /// Whether the node began with a holding.
    held: bool,
    rule: Arc<dyn Rule>,
    outbox: Option<Outbox>,
    pub(crate) state: Mutex<State>,
    notes: Mutex<Notes>,
    /// A cheater forgets its votes, in tests.
    #[cfg(feature = "mocks")]
    pub forgets: bool,
    /// A vote past the last view is a fault of the setting, in simulations.
    #[cfg(feature = "mocks")]
    pub strict: bool,
}

/// The locks with the mark of faults. Notarizations are noted under the lock of the state alone.
struct Live<'a>(&'a Locks, &'static AtomicBool);

impl Host for Live<'_> {
    fn put(&mut self, message: &[u8]) {
        self.0.outbox.iter().for_each(|outbox| outbox.put(self.0.scope.epoch, message));
    }

    fn fault(&mut self) {
        self.1.store(true, SeqCst);
    }

    fn opened(&mut self, view: u64) -> Option<Known> {
        self.0.notes.lock().opened(view)
    }

    fn open(&mut self, view: u64, known: Known) {
        self.0.notes.lock().open(view, known);
    }

    fn settle(&mut self, view: u64) {
        self.0.notes.lock().settle(view, self.0.rule.now());
    }
}

impl Locks {
    /// The locks of `epoch` in the term of `domain`, if the terms name both. The coins are fresh and secret. With
    /// no outbox the scheme only checks certificates.
    pub fn new(
        session: Arc<Session>,
        domain: &Digest,
        epoch: u64,
        rule: Arc<dyn Rule>,
        outbox: Option<Outbox>,
        coins: Zeroizing<[u8; 32]>,
    ) -> Option<Self> {
        let (state, notes) = (Mutex::new(State::new(session.setting.n)), Mutex::new(Notes::new()));
        let (shared, held) =
            if session.holds() { (Arc::new(bare(&session)?), Some(session)) } else { (session, None) };
        let scope = Scope::new(shared, domain, epoch, coins, outbox.is_some())?;
        Some(Self {
            scope,
            held: held.is_some(),
            voter: Voter(Arc::new(Mutex::new(held))),
            rule,
            outbox,
            state,
            notes,
            #[cfg(feature = "mocks")]
            forgets: false,
            #[cfg(feature = "mocks")]
            strict: false,
        })
    }

    /// A plain vote for a node that never held the session, and none once its holding has ended.
    fn unheld(&self) -> Result<Option<Vec<u8>>, Refusal> {
        if self.held { Err(Refusal::Ended) } else { Ok(None) }
    }

    /// The row for a notarize vote of member `index`, or `None` for a plain vote.
    pub(crate) fn row(&self, index: usize, p: &Proposal) -> Result<Option<Vec<u8>>, Refusal> {
        let locked = self.rule.locked(&p.payload);
        let voter = self.voter.0.lock();
        let Some(Session { table: Some(table), holding: Some(holding), .. }) = voter.as_deref() else {
            return self.unheld();
        };
        let mut holding = holding.lock();
        #[cfg(feature = "mocks")]
        if self.forgets {
            *holding =
                stored::load(table, holding.me(), &stored::seal_bytes(holding.bytes())).expect("it loads");
        }
        row(&mut holding, table, index, locked, p.view, &self.scope.message(p)).or(Err(Refusal::Fault))
    }

    /// The share for a finalize vote, or `None` for a plain vote.
    pub(crate) fn share(&self, index: usize, p: &Proposal) -> Result<Option<Vec<u8>>, Refusal> {
        let signed = self.scope.message(p);
        let known = self.notes.lock().opened_on(p.view, &signed);
        let voter = self.voter.0.lock();
        let Some(session @ Session { table: Some(table), holding: Some(holding), .. }) = voter.as_deref()
        else {
            return self.unheld();
        };
        #[cfg(test)]
        let known = session.faults.missalt(session, &signed, known);
        session.share(&mut holding.lock(), table, index, p.view, &signed, known).or(Err(Refusal::Fault))
    }

    /// The node votes in this view, and tells the chain if the count calls for a retirement.
    pub(crate) fn votes_in(&self, epoch: u64, view: u64, skips: bool) {
        if !self.scope.covers(epoch, view) {
            #[cfg(feature = "mocks")]
            assert!(!self.strict, "the run has passed the table");
            return;
        }
        let (setting, now) = (&self.scope.session.setting, self.rule.now());
        let stalled =
            self.notes.lock().votes_in(setting.n, setting.f, view, skips, now, self.rule.patience());
        if stalled {
            self.rule.stalled(epoch);
        }
    }

    /// Whether the node formed or took this certificate before.
    pub(crate) fn knows(&self, p: &Proposal, finalize: bool, certificate: &Certificate) -> bool {
        self.state.lock().knows(p.view, &self.scope.message(p), finalize, certificate)
    }

    /// Hands over again what the engine has not shown.
    pub(crate) fn again<B: Backend>(&self) {
        self.state.lock().again(&mut Live(self, B::faulted()));
    }

    /// Runs work in the task that reads certificates, so that no search delays a vote.
    pub(crate) fn later(&self, work: impl FnOnce() + Send + 'static) {
        if let Some(outbox) = &self.outbox {
            outbox.run(work);
        }
    }

    /// Holds votes of one kind, and gives the members whose vote is malformed.
    pub(crate) fn hold<P: PublicKey, B: Backend>(
        &self,
        party: &Party<P, B>,
        p: &Proposal,
        head: &[u8],
        finalize: bool,
        votes: &[(usize, Held)],
    ) -> Vec<usize> {
        let host = &mut Live(self, B::faulted());
        self.scope.hold(&mut self.state.lock(), party, host, p, head, finalize, votes)
    }

    /// Takes note of a certificate that passed.
    pub(crate) fn passed<P: PublicKey, B: Backend>(
        &self,
        party: &Party<P, B>,
        p: &Proposal,
        head: &[u8],
        finalize: bool,
        certificate: &Certificate,
        opened: Option<(Vec<u8>, Opened)>,
    ) {
        let host = &mut Live(self, B::faulted());
        self.scope.passed(&mut self.state.lock(), party, host, p, head, finalize, certificate, opened);
    }
}

#[cfg(test)]
#[path = "../tests/laws/mod.rs"]
mod laws;
