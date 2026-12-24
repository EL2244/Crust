//! What the form of the chain and the actor that prepares sessions share.

use bytes::Bytes;
use chain_scheme::{Backend, Party};
use commonware_cryptography::PublicKey;
use commonware_utils::{channel::oneshot, sync::Mutex};
use freshet::{Digest, Table};
use std::{collections::BTreeMap, sync::Arc};
use zeroize::Zeroizing;

/// A table with the node's holding. Both are on disk before the vouch leaves.
pub type Kept = (Arc<Table>, Zeroizing<Vec<u8>>);

/// What the actor has ready, by the epoch that a session serves.
#[derive(Default)]
pub struct Ready {
    /// A card with a quorum of vouches that passed, for a leader to record.
    pub cards: BTreeMap<u64, Bytes>,
    /// A list of f + 1 calls to retire that passed, for a leader to record.
    pub retirements: BTreeMap<u64, Bytes>,
    /// The sessions that the node holds.
    pub kept: BTreeMap<u64, Vec<Kept>>,
}

/// The shared value.
pub type Desk = Arc<Mutex<Ready>>;

/// What the form asks of the actor.
pub enum Request<P: PublicKey, B: Backend> {
    /// The node starts with a committee of this size: read the kept sessions from disk, then reply.
    Load(usize, oneshot::Sender<()>),
    /// The node is in the epoch before `epoch`, in the term of `party`, and no final block records a card yet.
    Begin { party: Party<P, B>, epoch: u64 },
    /// A final block records this table. No try for `epoch` begins, and other sessions for it are erased.
    Recorded { epoch: u64, tab: Digest },
    /// The node runs `epoch` on this table, and gathers calls to retire it.
    Running { party: Party<P, B>, epoch: u64, tab: Digest },
    /// Sign and spread the node's own call to retire the session of `epoch`.
    Retire { epoch: u64 },
    /// A final block retires the session of `epoch`, so calls are no longer spread.
    Retired { epoch: u64 },
    /// Erase all that serves epochs below `below`, and the sessions whose names have an epoch above `above`.
    Erase { below: u64, above: u64 },
    /// The node has halted: end the running try, erase all sessions, wait for the member's step, then reply.
    Halt(oneshot::Sender<()>),
}
