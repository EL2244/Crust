//! The rules of the actor, with no input or output: what it keeps, serves, seeks and signs for.
// These forms translate to Lean.
#![allow(
    clippy::for_kv_map,
    clippy::manual_map,
    clippy::manual_unwrap_or_default,
    clippy::manual_unwrap_or,
    clippy::map_entry
)]

pub(crate) mod gate;
pub(crate) mod heard;
pub(crate) mod needs;
pub(crate) mod room;
pub(crate) mod shelf;
pub(crate) mod slots;

use crate::board::Session;
use crate::service::Coming;
use std::{collections::BTreeMap, sync::Arc};

/// The blocks that a node serves, and the announcements that it keeps from one voter.
pub(crate) const RECENT: usize = 64;

/// What final blocks have told the node.
pub(crate) struct Chain<P> {
    pub height: u64,
    pub session: Option<Session>,
    /// The parties of the session.
    pub names: Arc<Vec<P>>,
    /// The voters on the next height.
    pub voters: Arc<Vec<P>>,
    /// The epochs whose tables and keys the chain has named.
    pub named: BTreeMap<u64, Coming<P>>,
}

/// The number of a peer in a list, from 1.
pub(crate) fn place<P: Ord>(names: &[P], peer: &P) -> Option<u16> {
    let mut found = None;
    for i in 0..names.len() {
        if found.is_none() && names[i] == *peer {
            found = Some(i as u16 + 1);
        }
    }
    found
}

#[cfg(test)]
#[path = "../../tests/twin/desk.rs"]
mod twin;
