//! What a vote key signs: a constant prefix, the domain, the signer's index in four bytes, then a
//! body. The context string of FIPS 204 is empty, so every library can check it.
//!
//! The domain of a term is the digest of the header that named its committee (genesis for the first
//! term). So a signature counts in only one term of one chain. A body is one byte for its kind and
//! fields of which only the last may vary in length. So no two statements share a message.

use crate::Digest;
use crate::bytes::put_u64;
use alloc::vec::Vec;

/// The first bytes of each signed message.
pub const PREFIX: &[u8] = b"simplex-lists";

/// The kind byte of a notarize vote.
pub const NOTARIZE: u8 = 0;
/// The kind byte of a nullify vote.
pub const NULLIFY: u8 = 1;
/// The kind byte of a finalize vote.
pub const FINALIZE: u8 = 2;
/// The kind byte of the statement that a header is final.
pub const ATTEST: u8 = 3;
/// The kind byte of an item of the application's own, such as a state root.
pub const ITEM: u8 = 4;
/// The kind byte of a posted key.
pub const POST: u8 = 5;
/// The kind byte of an approved change of members.
pub const CHANGE: u8 = 6;
/// The kind byte of a new member's mark that it holds the key that a change lists.
pub const READY: u8 = 7;
/// Reserved for the signer beside consensus: a member's share is in a group key.
pub const VOUCH: u8 = 8;
/// Reserved for the signer beside consensus: a member has tested all vouches for a group key.
pub const ENDORSE: u8 = 9;
/// Reserved for the signer beside consensus: a member's announcement for a move of a group key.
pub const ENROL: u8 = 10;

/// A block proposed in a view of an epoch, on the block notarized in the parent view.
#[derive(Clone)]
pub struct Proposal {
    /// The epoch.
    pub epoch: u64,
    /// The view.
    pub view: u64,
    /// The view of the parent.
    pub parent: u64,
    /// The digest of the block's header.
    pub payload: Vec<u8>,
}

/// What a vote of Simplex is about.
#[derive(Clone)]
pub enum Subject {
    /// The proposal of this view is good to build on.
    Notarize(Proposal),
    /// This view is to be skipped.
    Nullify {
        /// The epoch.
        epoch: u64,
        /// The view.
        view: u64,
    },
    /// The proposal is notarized, and the voter did not vote to skip its view.
    Finalize(Proposal),
}

/// The kind and one number.
fn start(kind: u8, number: u64) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(kind);
    put_u64(&mut out, number);
    out
}

/// The body of a vote of `kind` on a proposal.
fn on_proposal(kind: u8, proposal: &Proposal) -> Vec<u8> {
    let mut out = start(kind, proposal.epoch);
    put_u64(&mut out, proposal.view);
    put_u64(&mut out, proposal.parent);
    out.extend_from_slice(&proposal.payload);
    out
}

/// The body of a vote.
pub fn body(subject: &Subject) -> Vec<u8> {
    match subject {
        Subject::Notarize(proposal) => on_proposal(NOTARIZE, proposal),
        Subject::Nullify { epoch, view } => {
            let mut out = start(NULLIFY, *epoch);
            put_u64(&mut out, *view);
            out
        }
        Subject::Finalize(proposal) => on_proposal(FINALIZE, proposal),
    }
}

/// The body of the statement that the header of this height and digest is final.
pub fn attestation(height: u64, header: &[u8]) -> Vec<u8> {
    let mut out = start(ATTEST, height);
    out.extend_from_slice(header);
    out
}

/// The body of an item of the application at this height.
pub fn item(height: u64, digest: &[u8]) -> Vec<u8> {
    let mut out = start(ITEM, height);
    out.extend_from_slice(digest);
    out
}

/// The body of a post of the member's key for the next term.
pub fn post(key: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(POST);
    out.extend_from_slice(key);
    out
}

/// The body of an approval of a change, given the digest of the change.
pub fn change(change: &Digest) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(CHANGE);
    out.extend_from_slice(change);
    out
}

/// The body of a new member's mark that it holds the key that a change lists for it.
pub fn ready(change: &Digest) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(READY);
    out.extend_from_slice(change);
    out
}

/// What member `index` signs: the prefix, the domain, the index, the body.
pub fn message(domain: &Digest, index: usize, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(PREFIX);
    out.extend_from_slice(domain);
    let i = index as u32;
    out.push((i >> 24) as u8);
    out.push((i >> 16) as u8);
    out.push((i >> 8) as u8);
    out.push(i as u8);
    out.extend_from_slice(body);
    out
}
