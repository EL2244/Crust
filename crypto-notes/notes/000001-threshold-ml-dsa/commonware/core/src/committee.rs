//! A committee and its digest.

use crate::bytes::{get_digest, get_u16, put_u16, same};
use crate::{DIGEST, Digest, KEY, hash};
use alloc::vec::Vec;

/// The most members that a committee may have.
pub const MAX_MEMBERS: usize = 1024;
/// Bytes of one member in the encoding.
pub const MEMBER: usize = DIGEST + KEY;

/// The number f of corrupt members that a committee of `n` bears, for `n` at least 1.
pub fn faults(n: usize) -> usize {
    (n - 1) / 3
}

/// The quorum T = N - f, for `n` at least 1.
pub fn quorum(n: usize) -> usize {
    n - faults(n)
}

/// One validator: who it is, and the key under which it signs in this committee.
#[derive(Clone)]
pub struct Member {
    /// The digest of the validator's identity key ([`hash::identity`]).
    pub id: Digest,
    /// The ML-DSA-65 vote key.
    pub key: [u8; KEY],
}

/// A well-formed committee: 1 to 1,024 members with distinct identities. A member's place in the
/// order is its index in signed messages and lists. Vote keys are not tested for repeats: a member
/// that lists another's key is corrupt, and the index in each message keeps it from reusing the
/// other's signatures.
#[derive(Clone)]
pub struct Committee {
    members: Vec<Member>,
}

/// Whether a member before place `at` has the identity of the member at `at`.
fn repeats(members: &[Member], at: usize) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < at {
        found = same(&members[i].id, &members[at].id);
        i += 1;
    }
    found
}

/// Whether `members` form a committee.
pub fn well_formed(members: &[Member]) -> bool {
    let mut fine = !members.is_empty() && members.len() <= MAX_MEMBERS;
    let mut at = 0;
    while fine && at < members.len() {
        fine = !repeats(members, at);
        at += 1;
    }
    fine
}

/// Reads the member at byte `at`. The caller has checked the length.
fn get_member(input: &[u8], at: usize) -> Member {
    let mut key = [0u8; KEY];
    key.copy_from_slice(&input[at + DIGEST..at + MEMBER]);
    Member { id: get_digest(input, at), key }
}

impl Committee {
    /// The committee of `members`, if they are well formed.
    pub fn new(members: Vec<Member>) -> Option<Committee> {
        if well_formed(&members) { Some(Committee { members }) } else { None }
    }

    /// The number N of members.
    pub fn size(&self) -> usize {
        self.members.len()
    }

    /// The members in order.
    pub fn members(&self) -> &[Member] {
        &self.members
    }

    /// The encoding: N in two bytes, then each member's identity and vote key.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_u16(&mut out, self.members.len());
        let mut i = 0;
        while i < self.members.len() {
            out.extend_from_slice(&self.members[i].id);
            out.extend_from_slice(&self.members[i].key);
            i += 1;
        }
        out
    }

    /// The committee that `input` encodes, if it is well formed.
    pub fn decode(input: &[u8]) -> Option<Committee> {
        if input.len() < 2 || input.len() != 2 + get_u16(input) * MEMBER {
            return None;
        }
        let n = get_u16(input);
        let mut members = Vec::new();
        let mut i = 0;
        while i < n {
            members.push(get_member(input, 2 + i * MEMBER));
            i += 1;
        }
        Committee::new(members)
    }

    /// The digest D(K) by which a turn names this committee.
    pub fn digest(&self) -> Digest {
        hash::committee(&self.encode())
    }
}
