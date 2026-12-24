//! A hook for services beside consensus.

use chain_core::header::Header;
use chain_scheme::{Backend, Party};
use commonware_cryptography::PublicKey;
use commonware_utils::{ordered::Set, sync::Mutex};
use std::{collections::BTreeMap, sync::Arc};

/// Told of the node's steps. No call may block.
pub trait Observer<P: PublicKey, B: Backend>: Send + 'static {
    /// The node starts in the term that `origin` opened, or enters it, with `tip` as its newest final
    /// header. Its place holds the running key if it has one, and the key ends there too when the node
    /// erases it.
    fn entered(&mut self, _place: Party<P, B>, _origin: &Header, _tip: &Header) {}

    /// The node is about to start the engine of an epoch with these voters.
    fn starts(&mut self, _epoch: u64, _voters: &Set<P>) {}

    /// The node has taken the next final block. After a crash a header may come again.
    fn finalized(&mut self, _header: &Header) {}

    /// The node has taken a turn as final, or halts, which may follow a turn. The old key must sign nothing more.
    fn left(&mut self) {}
}

impl<P: PublicKey, B: Backend> Observer<P, B> for () {}

/// Two observers, told in turn.
impl<P: PublicKey, B: Backend> Observer<P, B> for [Box<dyn Observer<P, B>>; 2] {
    fn entered(&mut self, place: Party<P, B>, origin: &Header, tip: &Header) {
        self.iter_mut().for_each(|observer| observer.entered(place.clone(), origin, tip));
    }

    fn starts(&mut self, epoch: u64, voters: &Set<P>) {
        self.iter_mut().for_each(|observer| observer.starts(epoch, voters));
    }

    fn finalized(&mut self, header: &Header) {
        self.iter_mut().for_each(|observer| observer.finalized(header));
    }

    fn left(&mut self) {
        self.iter_mut().for_each(|observer| observer.left());
    }
}

/// The voters of the newest epochs, for a wrapper below consensus's channels. Clones share them.
#[derive(Clone)]
pub struct Rota<P: PublicKey>(Arc<Mutex<BTreeMap<u64, Set<P>>>>);

impl<P: PublicKey> Default for Rota<P> {
    fn default() -> Self {
        Rota(Arc::default())
    }
}

impl<P: PublicKey> Rota<P> {
    /// The voters of `epoch`, if the node has started it lately.
    pub fn voters(&self, epoch: u64) -> Option<Set<P>> {
        self.0.lock().get(&epoch).cloned()
    }
}

impl<P: PublicKey, B: Backend> Observer<P, B> for Rota<P> {
    fn starts(&mut self, epoch: u64, voters: &Set<P>) {
        let mut held = self.0.lock();
        held.insert(epoch, voters.clone());
        held.retain(|at, _| at + 2 >= epoch);
    }
}
