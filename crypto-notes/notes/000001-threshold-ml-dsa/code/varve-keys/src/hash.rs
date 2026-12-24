//! The hashes of this crate, one function for each use.
use varve::hash::{Digest, Xof, bytes, start, values};

fn at_view(label: &[u8], run: &Digest, view: usize) -> Xof {
    start(label, run).with(&(view as u32).to_le_bytes())
}

/// The name of a batch: the table's root, the number and the set of parties left out.
pub fn batch(table_root: &Digest, number: usize, faulty: &[u8; 16]) -> Digest {
    bytes(start(b"varve-keys/batch", table_root).with(&[number as u8]).with(faulty))
}

/// What a go signs: the dealings that count and the packed squares.
pub fn go(counted: &Digest, squares: &[u8]) -> Digest {
    bytes(start(b"varve-keys/go", counted).with(squares))
}

/// The digest of the posts that a reader read, given as their digests in turn.
pub fn read(ids: &[u8]) -> Digest {
    bytes(start(b"varve-keys/read", ids))
}

/// The digest of a leaf.
pub fn key_leaf(run: &Digest, view: usize, leaf: &[u8]) -> Digest {
    bytes(at_view(b"varve-keys/leaf", run, view).with(leaf))
}

/// The root of the keys.
pub fn keys_root(sid: &Digest, run: &Digest, top: &Digest) -> Digest {
    bytes(start(b"varve-keys/root", sid).with(run).with(top))
}

/// What T parties sign: the roots of the table and of the keys.
pub fn shown(table_root: &Digest, keys_root: &Digest) -> Digest {
    bytes(start(b"varve-keys/shown", table_root).with(keys_root))
}

/// The tag of a sealed message.
pub fn tag(
    run: &Digest,
    view: usize,
    shared: &[u8; 32],
    label: &[u8],
    capsule: &[u8],
    message: &[u8; 32],
) -> [u8; 32] {
    let mut h = at_view(b"varve-keys/tag", run, view).with(shared);
    h.absorb_string(label);
    bytes(h.with(capsule).with(message))
}

/// The mask on a sealed message.
pub fn mask(shared: &[u8; 32], tag: &[u8]) -> [u8; 32] {
    bytes(start(b"varve-keys/mask", shared).with(tag))
}

/// The seed of implicit rejection, from the packed secret.
pub fn reject(run: &Digest, view: usize, packed: &[u8]) -> [u8; 32] {
    bytes(at_view(b"varve-keys/reject", run, view).with(packed))
}

/// The function H of FIPS 203.
pub fn key_hash(ek: &[u8]) -> [u8; 32] {
    Xof::sha3_256().with(ek).digest32()
}

/// SampleNTT (FIPS 203, Algorithm 7) for row i and column j of the matrix.
pub fn matrix_entry(rho: &[u8], i: usize, j: usize) -> Vec<u16> {
    values(Xof::shake128().with(rho).with(&[j as u8, i as u8]), 256)
}
