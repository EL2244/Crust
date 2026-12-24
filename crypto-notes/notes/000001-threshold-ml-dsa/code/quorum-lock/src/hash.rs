//! The hash functions that the proofs treat as random oracles: cSHAKE256, with one label for each. Parties enter
//! by their numbers from 1. The check of a stored share is in stored.rs.
use crate::K;
use crate::field::{Elem, ZERO, encode};
use mldsa::{Q, Stream, Xof};

/// The digest of an instance and a message, which all other hashes but the dealer's take in their place.
pub type Digest = [u8; 48];
/// A salt.
pub type Salt = [u8; 16];

/// A uniform element, by rejection of 23-bit values. Which values are skipped is independent of those kept.
fn uniform(stream: &mut Stream) -> Elem {
    let mut a = ZERO;
    let mut k = 0;
    while k < 9 {
        let mut b = [0; 3];
        stream.squeeze(&mut b);
        a[k] = b[0] as u32 + ((b[1] as u32) << 8) + (((b[2] % 128) as u32) << 16);
        if ct::open(a[k] < Q) {
            k += 1;
        }
    }
    a
}

/// The dealer's coefficients for an instance, from its seed.
pub fn coefficients(seed: &[u8; 32], instance: &[u8; 32], count: usize) -> Vec<Elem> {
    let mut stream = Xof::labelled(b"quorum-lock/deal").with(seed).with(instance).finish();
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(uniform(&mut stream));
    }
    out
}

/// The digest of an instance and a message.
pub fn digest(instance: &[u8; 32], message: &[u8]) -> Digest {
    let mut out = [0; 48];
    Xof::labelled(b"quorum-lock/digest").with(instance).with(message).finish().squeeze(&mut out);
    out
}

/// The multipliers of a message.
pub fn multipliers(digest: &Digest) -> [Elem; K] {
    let mut stream = Xof::labelled(b"quorum-lock/multipliers").with(digest).finish();
    let mut out = [ZERO; K];
    for k in 0..K {
        out[k] = uniform(&mut stream);
    }
    out
}

/// The salt of party i, from its secret seed.
pub fn salt(seed: &[u8; 32], i: u8, digest: &Digest, payload: &[u8]) -> Salt {
    let mut out = [0; 16];
    Xof::labelled(b"quorum-lock/salt")
        .with(seed)
        .with(&[i])
        .with(digest)
        .with(payload)
        .finish()
        .squeeze(&mut out);
    out
}

fn on_value(label: &[u8], digest: &Digest, salt: &Salt, parties: &[u8], value: &Elem, out: &mut [u8]) {
    let mut bytes = Vec::with_capacity(26);
    encode(value, &mut bytes);
    Xof::labelled(label).with(digest).with(salt).with(parties).with(&bytes).finish().squeeze(out);
    zeroize::Zeroize::zeroize(&mut bytes);
}

/// The tag of party i on the value that the row of party j takes at i.
pub fn tag(digest: &Digest, salt: &Salt, i: u8, j: u8, value: &Elem, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    on_value(b"quorum-lock/tag", digest, salt, &[i, j], value, &mut out);
    out
}

/// The check of party i on its key.
pub fn check(digest: &Digest, salt: &Salt, i: u8, key: &Elem) -> [u8; 24] {
    let mut out = [0; 24];
    on_value(b"quorum-lock/check", digest, salt, &[i], key, &mut out);
    out
}

/// The pad of party i under its key.
pub fn pad(digest: &Digest, salt: &Salt, i: u8, key: &Elem, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    on_value(b"quorum-lock/pad", digest, salt, &[i], key, &mut out);
    out
}
