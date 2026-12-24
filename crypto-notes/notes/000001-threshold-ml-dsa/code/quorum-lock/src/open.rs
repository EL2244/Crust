//! Opening. It needs no secret, so any holder of the votes runs it.
use crate::field::{Elem, ZERO, scale_add, weight};
use crate::hash::{self, Digest};
use crate::search::{Set, first, plan, size};
use crate::{Abort, MAX_N, Params, Vote};

/// What a quorum opens.
pub struct Opened {
    /// The coefficients of Φ(0, Y), whose values are the keys. They also open later votes for the message.
    pub keys: Vec<Elem>,
    /// The payload of each party whose vote came and whose check passes.
    pub payloads: Vec<Option<Vec<u8>>>,
    /// The number of tests made.
    pub tests: usize,
}

fn add_row(sum: &mut [Elem], vote: &Option<Vote>, weight: u32) {
    if let Some(vote) = vote {
        for e in 0..sum.len() {
            sum[e] = scale_add(&vote.row[e], weight, &sum[e]);
        }
    }
}

fn passes(vote: &Option<Vote>, digest: &Digest, i: usize, keys: &[Elem]) -> bool {
    match vote {
        Some(vote) => vote.passes(digest, i, keys),
        None => false,
    }
}

/// Interpolates the rows of a set at X = 0, and keeps the result if the checks of T voters pass.
fn test(p: &Params, digest: &Digest, votes: &[Option<Vote>], set: &Set) -> Option<Vec<Elem>> {
    let mut keys = vec![ZERO; p.f + 1];
    for j in 0..p.n {
        if set[j] {
            add_row(&mut keys, &votes[j], weight(set, p.n, j));
        }
    }
    let mut passed = [false; MAX_N];
    for i in 0..p.n {
        passed[i] = passes(&votes[i], digest, i, &keys);
    }
    if size(&passed, p.n) >= p.t() { Some(keys) } else { None }
}

fn rejects(p: &Params, digest: &Digest, voter: &Vote, i: usize, other: &Option<Vote>, j: usize) -> bool {
    match other {
        Some(other) => voter.rejects(p, digest, i, j, &other.row),
        None => false,
    }
}

/// The parties whose rows the party with index i rejects.
fn rejected_by(p: &Params, digest: &Digest, votes: &[Option<Vote>], i: usize) -> Set {
    let mut out = [false; MAX_N];
    if let Some(voter) = &votes[i] {
        for j in 0..p.n {
            out[j] = rejects(p, digest, voter, i, &votes[j], j);
        }
    }
    out
}

/// The polynomial that the search keeps, if any, and the number of tests. The votes stand by index.
fn search(p: &Params, digest: &Digest, votes: &[Option<Vote>], voters: &Set) -> (Option<Vec<Elem>>, usize) {
    let mut kept = test(p, digest, votes, &first(voters, p.n, p.t()));
    if kept.is_some() {
        return (kept, 1);
    }
    let mut rej = Vec::with_capacity(p.n);
    for i in 0..p.n {
        rej.push(rejected_by(p, digest, votes, i));
    }
    let sets = plan(&rej, voters, p.t(), p.f / 2 + 1);
    let mut k = 0;
    while k < sets.len() && kept.is_none() {
        kept = test(p, digest, votes, &sets[k]);
        k += 1;
    }
    (kept, k + 1)
}

fn decrypt(vote: &Option<Vote>, digest: &Digest, i: usize, keys: &[Elem]) -> Option<Vec<u8>> {
    match vote {
        Some(vote) => vote.decrypt(digest, i, keys),
        None => None,
    }
}

/// Opens the votes for a message. The place i holds what the party with index i sent on its authenticated link. A
/// string that is no vote, such as the empty one, counts as silence.
pub fn open(p: &Params, instance: &[u8; 32], message: &[u8], sent: &[Vec<u8>]) -> Result<Opened, Abort> {
    if sent.len() != p.n {
        return Err(Abort::Malformed);
    }
    let mut votes = Vec::with_capacity(p.n);
    let mut voters = [false; MAX_N];
    for i in 0..p.n {
        let vote = Vote::decode(p, &sent[i]).ok();
        voters[i] = vote.is_some();
        votes.push(vote);
    }
    if size(&voters, p.n) < p.t() {
        return Err(Abort::Closed);
    }
    let digest = hash::digest(instance, message);
    let (kept, tests) = search(p, &digest, &votes, &voters);
    let Some(keys) = kept else { return Err(Abort::Closed) };
    let mut payloads = Vec::with_capacity(p.n);
    for i in 0..p.n {
        payloads.push(decrypt(&votes[i], &digest, i, &keys));
    }
    Ok(Opened { keys, payloads, tests })
}
