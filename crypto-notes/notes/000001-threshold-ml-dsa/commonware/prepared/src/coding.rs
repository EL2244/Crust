//! Fragments of a piece, by Commonware's erasure code.

use crate::streams::Gathered;
use bytes::Bytes;
use chain_core::committee::faults;
use chain_scheme::{Digest48, Shake48};
use commonware_codec::{Decode, Encode};
use commonware_coding::{Config, ReedSolomon, Scheme};
use commonware_parallel::Sequential;
use std::num::NonZeroU16;
use varve::wire::DIGEST;

type Code = ReedSolomon<Shake48>;

/// N shards, of which any f + 1 give the piece.
fn code(n: usize) -> Config {
    let count = |count: usize| NonZeroU16::new(count as u16).expect("a committee has two members or more");
    Config { minimum_shards: count(faults(n) + 1), extra_shards: count(n - faults(n) - 1) }
}

/// The fragment of a piece for party k of n: the top of the tree of shards, its shard and the path.
pub fn fragment(n: usize, k: u16, piece: &[u8]) -> Bytes {
    let (top, shards) = Code::encode(&code(n), piece, &Sequential).expect("a piece fits the code");
    [&top.0[..], &shards[usize::from(k) - 1].encode()].concat().into()
}

/// The most bytes of a fragment of a piece with at most `most` bytes.
pub fn max_fragment(n: usize, most: usize) -> usize {
    DIGEST + Code::max_shard_size(&code(n), most)
}

/// The shards of one piece.
#[derive(Default)]
pub struct Shards(Gathered<<Code as Scheme>::CheckedShard>);

impl Shards {
    /// Takes party k's fragment, and gives the piece once f + 1 shards lie under one top. `None` if
    /// the fragment is false.
    pub fn take(&mut self, n: usize, k: u16, bytes: Bytes) -> Option<Option<Vec<u8>>> {
        let (code, top, rest) = (code(n), bytes.first_chunk()?, bytes.slice(DIGEST..));
        let shard = <Code as Scheme>::Shard::decode_cfg(rest, &(code, bytes.len() * (faults(n) + 1))).ok()?;
        let checked = Code::check(&code, &Digest48(*top), k - 1, &shard, &Sequential).ok()?;
        let Some(shards) = self.0.gather(faults(n), k, *top, checked) else { return Some(None) };
        Some(Code::decode(&code, &Digest48(*top), shards.values(), &Sequential).ok())
    }
}

#[cfg(test)]
#[path = "../tests/laws/mod.rs"]
mod laws;
