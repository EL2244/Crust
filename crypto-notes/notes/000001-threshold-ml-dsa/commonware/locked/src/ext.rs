//! The calls that leave the rules: the relay's cut of lists, vote keys, and what the node shares among its tasks.

use crate::notes::Known;
use chain_core::SIGNATURE;
use chain_relay::{Layout, Lists, layout::Shape};
use chain_scheme::{Backend, List, Party, Signature};
use commonware_cryptography::PublicKey;
use commonware_parallel::Strategy;
use commonware_utils::{Participant, sync::Mutex};
use freshet::Holding;

const LISTS: Lists = Lists { before: 1, width: 2, after: 0, part: SIGNATURE, offset: 1 };

/// The frame of a list behind its form byte.
pub(crate) fn frame(n: usize, body: &[u8]) -> Option<Vec<u8>> {
    LISTS.frame(n, body)
}

/// The shape that such a frame gives.
pub(crate) fn shape(n: usize, frame: &[u8]) -> Option<Shape> {
    LISTS.shape(n, frame)
}

/// Puts a holding behind a lock.
pub(crate) fn guard(holding: Holding) -> Mutex<Holding> {
    Mutex::new(holding)
}

/// The vote keys of a term. Members are named by their index.
pub(crate) trait Keys {
    /// Whether the signature is the member's on the body.
    fn verify(&self, member: usize, body: &[u8], signature: &[u8]) -> bool;
    /// The node's own signature, if it may sign.
    fn sign(&self, body: &[u8]) -> Option<Signature>;
    /// The list of the lowest quorum among these signatures, which stand at the places of their members.
    fn list(&self, signed: &[Option<Signature>]) -> Option<List>;
}

impl<P: PublicKey, B: Backend> Keys for Party<P, B> {
    fn verify(&self, member: usize, body: &[u8], signature: &[u8]) -> bool {
        Party::verify(self, Participant::from_usize(member), body, signature)
    }

    fn sign(&self, body: &[u8]) -> Option<Signature> {
        Some(Party::sign(self, body)?.1)
    }

    fn list(&self, signed: &[Option<Signature>]) -> Option<List> {
        let held = signed.iter().enumerate();
        self.certificate(held.filter_map(|(i, s)| Some((Participant::from_usize(i), s.clone()?)))).ok()
    }
}

/// Checks of many signatures.
pub(crate) trait Checks {
    /// Whether the list holds valid signatures of a quorum on the body.
    fn quorum(&self, body: &[u8], list: &List) -> bool;
    /// Whether the bytes are a list of valid signatures on the body by exactly count members.
    fn count(&self, body: &[u8], count: usize, bytes: &[u8]) -> bool;
    /// Whether signature j of the list is that of member who[j] on bodies[j], for each j.
    fn each(&self, who: &[usize], bodies: &[Vec<u8>], list: &List) -> bool;
}

/// The checks spread over a strategy.
pub(crate) struct Spread<'a, P: PublicKey, B: Backend, S>(pub &'a Party<P, B>, pub &'a S);

impl<P: PublicKey, B: Backend, S: Strategy> Checks for Spread<'_, P, B, S> {
    fn quorum(&self, body: &[u8], list: &List) -> bool {
        self.0.check_certificate(body, list, self.1)
    }

    fn count(&self, body: &[u8], count: usize, bytes: &[u8]) -> bool {
        self.0.check(body, count, bytes, self.1)
    }

    fn each(&self, who: &[usize], bodies: &[Vec<u8>], list: &List) -> bool {
        let n = self.0.voters().committee().size();
        let signed = |j: usize| {
            let signature = chain_core::list::signature(n, list.bytes(), j);
            Keys::verify(self.0, who[j], &bodies[j], signature).then_some(()).ok_or(())
        };
        self.1.try_map_collect_vec(0..who.len(), signed).is_ok()
    }
}

/// What the holder of votes does to the rest of the node.
pub(crate) trait Host {
    /// Hands a message to the engine.
    fn put(&mut self, message: &[u8]);
    /// Sets the mark of a fault in signing.
    fn fault(&mut self);
    /// Notes::opened, under the voter's lock.
    fn opened(&mut self, view: u64) -> Option<Known>;
    /// Notes::open, under the voter's lock.
    fn open(&mut self, view: u64, known: Known);
    /// Notes::settle at the present time, under the voter's lock.
    fn settle(&mut self, view: u64);
}
