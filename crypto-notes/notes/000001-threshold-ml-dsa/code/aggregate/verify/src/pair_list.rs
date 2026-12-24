//! Pair lists (scheme, section 1).

use crate::api::Message;
use crate::header::RING_KEYS;
use crate::messages::MessageList;
use alloc::sync::Arc;
use alloc::vec::Vec;

/// Pairs of an index and a message, by strictly rising index. A clone shares them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PairList(Arc<Inner>);
#[derive(Debug, PartialEq, Eq)]
struct Inner {
    indices: Vec<u32>,
    messages: MessageList,
}
/// The list is empty, its indices do not rise strictly, or an index lies in no class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadPairList;

/// One pair more than a list can hold is enough to refuse it.
const TAKEN: usize = RING_KEYS as usize + 1;
/// The pairs for which memory is reserved at first.
const ROOM: usize = 256;

impl PairList {
    /// The list of these pairs.
    pub fn new(pairs: impl Iterator<Item = (u32, impl AsRef<Message>)>) -> Result<Self, BadPairList> {
        Self::filled(pairs, ROOM)
    }
    fn filled(
        mut pairs: impl Iterator<Item = (u32, impl AsRef<Message>)>,
        room: usize,
    ) -> Result<Self, BadPairList> {
        let (mut indices, mut messages) = (Vec::with_capacity(room), MessageList::open(room));
        while indices.len() < TAKEN {
            let Some((index, m)) = pairs.next() else { break };
            indices.push(index);
            messages.add(m.as_ref(), room)
        }
        crate::demand(rising(&indices), BadPairList)?;
        if indices.is_empty() || u64::from(indices[indices.len() - 1]) >= RING_KEYS {
            return Err(BadPairList);
        }
        Ok(Self(Arc::new(Inner { indices, messages: messages.ended() })))
    }
    pub(crate) fn indices(&self) -> &[u32] {
        &self.0.indices
    }
    pub(crate) fn messages(&self) -> &MessageList {
        &self.0.messages
    }
    /// The places of these rising indices. None if one is missing.
    pub(crate) fn places(&self, wanted: &[u32]) -> Option<Vec<usize>> {
        let all = self.indices();
        let mut at = if wanted.is_empty() { 0 } else { count_below(all, wanted[0]) };
        let mut out = Vec::with_capacity(wanted.len());
        for i in 0..wanted.len() {
            at = reached(all, at, wanted[i])?;
            if all[at] != wanted[i] {
                return None;
            }
            out.push(at)
        }
        Some(out)
    }
}
/// Whether the indices rise strictly.
fn rising(indices: &[u32]) -> bool {
    for i in 1..indices.len() {
        if indices[i - 1] >= indices[i] {
            return false;
        }
    }
    true
}
/// The count of indices below this one.
fn count_below(all: &[u32], index: u32) -> usize {
    let (mut low, mut high) = (0, all.len());
    while low < high {
        let mid = low + (high - low) / 2;
        if all[mid] < index { low = mid + 1 } else { high = mid }
    }
    low
}
/// The first place from "at" on whose index is not below this one.
#[inline(always)]
fn reached(all: &[u32], mut at: usize, index: u32) -> Option<usize> {
    while at < all.len() {
        if all[at] >= index {
            return Some(at);
        }
        at += 1
    }
    None
}
