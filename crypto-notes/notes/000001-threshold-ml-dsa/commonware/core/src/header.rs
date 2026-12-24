//! Block headers, epochs and turns.
//!
//! An epoch holds `length` heights. A term is a run of epochs under one committee. Genesis and the
//! last blocks of some epochs are turns: a turn names the committee of the next term, and its digest
//! is the domain of that term. Each header holds the domain under which it is voted.

use crate::bytes::{get_digest, get_u64, put_u64, same};
use crate::{DIGEST, Digest, NONE, hash};
use alloc::vec::Vec;

/// Bytes of a header.
pub const HEADER: usize = 8 + 4 * DIGEST;

/// What a light client reads of a block. The digest of the header is the digest of the block.
#[derive(Clone)]
pub struct Header {
    /// The height, 0 at genesis.
    pub height: u64,
    /// The digest of the parent's header ([`NONE`] at genesis).
    pub parent: Digest,
    /// The domain of the term under which the block is voted ([`NONE`] at genesis).
    pub domain: Digest,
    /// The digest of the next term's committee on a turn and at genesis, else [`NONE`].
    pub next: Digest,
    /// The digest of all else in the block.
    pub body: Digest,
}

impl Header {
    /// The encoding: height, parent, domain, next, body.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_u64(&mut out, self.height);
        out.extend_from_slice(&self.parent);
        out.extend_from_slice(&self.domain);
        out.extend_from_slice(&self.next);
        out.extend_from_slice(&self.body);
        out
    }

    /// The header that `input` encodes.
    pub fn decode(input: &[u8]) -> Option<Header> {
        if input.len() != HEADER {
            return None;
        }
        Some(Header {
            height: get_u64(input, 0),
            parent: get_digest(input, 8),
            domain: get_digest(input, 8 + DIGEST),
            next: get_digest(input, 8 + 2 * DIGEST),
            body: get_digest(input, 8 + 3 * DIGEST),
        })
    }

    /// The digest, which proposals carry as their payload.
    pub fn digest(&self) -> Digest {
        hash::header(&self.encode())
    }

    /// Whether the header names a next committee.
    pub fn is_turn(&self) -> bool {
        !same(&self.next, &NONE)
    }
}

/// The epoch of a height, for `length` at least 2.
pub fn epoch(length: u64, height: u64) -> u64 {
    height / length
}

/// Whether `height` is the last of its epoch, for `length` at least 2.
pub fn is_last(length: u64, height: u64) -> bool {
    height % length == length - 1
}

/// The domain under which the block above `parent` is voted.
pub fn domain_after(parent: &Header) -> Digest {
    if parent.is_turn() { parent.digest() } else { parent.domain }
}

/// Whether `child` may stand on `parent` as far as headers go: it is one higher, names its parent
/// and the domain in force, and is a turn only at the end of an epoch. Validators test this before
/// they vote. Which committee a turn may name is the application's rule.
pub fn follows(length: u64, parent: &Header, child: &Header) -> bool {
    length >= 2
        && parent.height < u64::MAX
        && child.height == parent.height + 1
        && same(&child.parent, &parent.digest())
        && same(&child.domain, &domain_after(parent))
        && (!child.is_turn() || is_last(length, child.height))
}
