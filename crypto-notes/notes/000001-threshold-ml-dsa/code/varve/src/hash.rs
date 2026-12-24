//! The hash H: cSHAKE256 with one label for each use, and one function for each label. Under a label, all
//! fields have fixed lengths but one.
use crate::field::P;
pub use crate::wire::{DIGEST, Digest, digest_at};
pub use mldsa::Xof;

/// H under a label, with a first field.
pub fn start(label: &[u8], first: &[u8]) -> Xof {
    Xof::labelled(label).with(first)
}

/// The first N bytes of the output.
pub fn bytes<const N: usize>(h: Xof) -> [u8; N] {
    let mut out = [0; N];
    let mut stream = h.finish();
    stream.squeeze(&mut out);
    out
}

/// Appends the values of 24 bytes while fewer than n are there.
fn keep(b: &[u8; 24], n: usize, out: &mut Vec<u16>) {
    for i in 0..8 {
        let (x, y, z) = (b[3 * i] as u16, b[3 * i + 1] as u16, b[3 * i + 2] as u16);
        let (first, second) = (x | (y & 15) << 8, y >> 4 | z << 4);
        if ct::open((first as u32) < P) && out.len() < n {
            out.push(first);
        }
        if ct::open((second as u32) < P) && out.len() < n {
            out.push(second);
        }
    }
}

/// n uniform values: three bytes give two candidates of 12 bits, low bits first, and those from P on are
/// skipped. Time shows where candidates were skipped, which is independent of the values kept.
pub fn values(h: Xof, n: usize) -> Vec<u16> {
    let mut out = Vec::with_capacity(n);
    let mut stream = h.finish();
    while out.len() < n {
        let mut b = [0u8; 24];
        stream.squeeze(&mut b);
        keep(&b, n, &mut out);
    }
    out
}

fn draw(seed: &[u8; 32], owner: u8, context: &Digest, purpose: u8, index: u16) -> Xof {
    start(b"varve-seed/draw", context).with(&[owner, purpose, index as u8, (index >> 8) as u8]).with(seed)
}

/// A draw of 32 bytes from a party's seed.
pub fn draw_key(seed: &[u8; 32], owner: u8, context: &Digest, purpose: u8, index: u16) -> [u8; 32] {
    bytes(draw(seed, owner, context, purpose, index))
}

/// A draw of 64 bytes.
pub fn draw_wide(seed: &[u8; 32], owner: u8, context: &Digest, purpose: u8, index: u16) -> [u8; 64] {
    bytes(draw(seed, owner, context, purpose, index))
}

/// A draw of n values.
pub fn draw_values(
    seed: &[u8; 32],
    owner: u8,
    context: &Digest,
    purpose: u8,
    index: u16,
    n: usize,
) -> Vec<u16> {
    values(draw(seed, owner, context, purpose, index), n)
}

/// The name of a session, from the caller's name and the plan with all keys.
pub fn sid(name: &[u8; 32], committee: &[u8]) -> Digest {
    bytes(start(b"varve-seed/session", name).with(committee))
}

/// The seed of a party's lasting ML-KEM key.
pub fn kem_seed(secret: &[u8; 64]) -> [u8; 64] {
    bytes(start(b"varve-seed/kem", secret))
}

/// The secret of a party's own short keys.
pub fn own(secret: &[u8; 64]) -> [u8; 32] {
    bytes(start(b"varve-seed/own", secret))
}

/// The seed of one process.
pub fn process(owner: u8, secret: &[u8; 64], fresh: &[u8; 32], context: &Digest) -> [u8; 32] {
    bytes(start(b"varve-seed/process", context).with(&[owner]).with(secret).with(fresh))
}

/// The name of a run, from the joins with their senders.
pub fn run(context: &Digest, joins: &[u8]) -> Digest {
    bytes(start(b"varve-seed/run", context).with(joins))
}

/// The digest of a part.
pub fn part(part: &[u8]) -> Digest {
    bytes(start(b"varve-seed/part", part))
}

/// What a party signs for a post.
pub fn post(run: &Digest, sender: u8, head: &[u8]) -> Digest {
    bytes(start(b"varve-seed/post", run).with(&[sender]).with(head))
}

/// The n values that a capsule's key gives from a dealer to a member.
pub fn stream(run: &Digest, kind: u8, dealer: u8, to: u8, key: &[u8; 32], n: usize) -> Vec<u16> {
    values(start(b"varve-seed/stream", run).with(&[kind, dealer, to]).with(key), n)
}

/// The n weights of the check on a dealing with these parts.
pub fn weigh(run: &Digest, kind: u8, dealer: u8, parts: &[Digest], n: usize) -> Vec<u16> {
    let mut h = start(b"varve-seed/weigh", run).with(&[kind, dealer]);
    for j in 0..parts.len() {
        h.absorb(&parts[j]);
    }
    values(h, n)
}

/// The digest of the posts that count, each after its dealer.
pub fn counted(run: &Digest, posts: &[u8]) -> Digest {
    bytes(start(b"varve-seed/counted", run).with(posts))
}

/// The digest of the listed files and their makers.
pub fn listed(context: &Digest, files: &[u8]) -> Digest {
    bytes(start(b"varve-seed/listed", context).with(files))
}

fn address(label: &[u8], run: &Digest, u: u32, j: u8, h: u8) -> Xof {
    start(label, run).with(&u.to_le_bytes()).with(&[j, h])
}

/// The short key at an address.
pub fn key(run: &Digest, u: u32, j: u8, h: u8, secret: &[u8; 32]) -> [u8; 32] {
    bytes(address(b"varve-seed/key", run, u, j, h).with(secret))
}

/// The n values of a pad and its mask at an address.
pub fn pad(run: &Digest, u: u32, j: u8, h: u8, key: &[u8; 32], n: usize) -> Vec<u16> {
    values(address(b"varve-seed/pad", run, u, j, h).with(key), n)
}

/// The seed of a view, from the packed head of a pad.
pub fn seed(run: &Digest, view: u64, head: &[u8]) -> [u8; 32] {
    bytes(start(b"varve-seed/seed", run).with(&view.to_le_bytes()).with(head))
}

/// The digest of the capsules of a table.
pub fn capsules(capsules: &[u8]) -> Digest {
    bytes(start(b"varve-seed/capsules", capsules))
}

/// The digest of a packed row.
pub fn leaf(run: &Digest, u: u32, row: &[u8]) -> Digest {
    bytes(start(b"varve-seed/leaf", run).with(&u.to_le_bytes()).with(row))
}

/// A node of a Merkle tree.
pub fn node(left: &Digest, right: &Digest) -> Digest {
    bytes(start(b"varve-seed/node", left).with(right))
}

/// The root of a table, from its head and the top of its tree.
pub fn root(head: &[u8], top: &Digest) -> Digest {
    bytes(start(b"varve-seed/table", head).with(top))
}
