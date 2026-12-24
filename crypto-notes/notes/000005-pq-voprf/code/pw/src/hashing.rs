//! SHAKE256 of a label and length-prefixed fields. The prefix differs from every domain word of SPEC.md 3.1.

use crate::fail::Error;
use crate::strings::{put8, xor};
use alloc::vec::Vec;
use sylvanite_core::xof::Shake256;
use sylvanite_core::params::DIGEST_BYTES;

/// The string to hash.
pub struct Frame {
    m: Vec<u8>,
}

/// The prefix and the label.
pub fn frame(label: &[u8]) -> Frame {
    Frame { m: b"Sylvanite-v1-Password\0".to_vec() }.put(label)
}

fn squeeze(h: Shake256, n: usize) -> Vec<u8> {
    let mut out = alloc::vec![0u8; n];
    let mut r = h.finish();
    r.squeeze(&mut out);
    out
}

fn block(m: &[u8], i: u64) -> Vec<u8> {
    let mut h = Shake256::new();
    h.absorb(m);
    h.absorb_word(8);
    h.absorb_word(i);
    squeeze(h, 136)
}

/// At least `n` bytes, in blocks of 136.
fn stream(m: &[u8], n: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(n + 136);
    let mut i = 0u64;
    while out.len() < n {
        out.extend_from_slice(&block(m, i));
        i += 1;
    }
    out
}

impl Frame {
    /// One more field.
    pub fn put(mut self, f: &[u8]) -> Frame {
        self.m.extend_from_slice(&(f.len() as u64).to_le_bytes());
        self.m.extend_from_slice(f);
        self
    }

    /// More fields.
    pub fn put_all(mut self, fields: &[Vec<u8>]) -> Frame {
        let mut i = 0;
        while i < fields.len() {
            self = self.put(&fields[i]);
            i += 1;
        }
        self
    }

    /// The first `n` bytes of the hash, at most 136.
    pub fn hash(self, n: usize) -> Vec<u8> {
        let mut h = Shake256::new();
        h.absorb(&self.m);
        squeeze(h, n)
    }

    /// `data` xor a key stream.
    pub fn mask(self, data: &[u8]) -> Vec<u8> {
        xor(data, &stream(&self.m, data.len()))
    }
}

/// The fixed-length OPRF input for a password. Callers normalise the text first (RFC 8265).
pub fn input(password: &[u8]) -> Vec<u8> {
    frame(b"input").put(password).hash(DIGEST_BYTES)
}

/// The public tag of an evaluation. Quotas count on these bytes.
pub fn tag(role: &[u8], a: &[u8], b: &[u8]) -> Result<Vec<u8>, Error> {
    let mut t = Vec::new();
    put8(&mut t, role)?;
    put8(&mut t, a)?;
    put8(&mut t, b)?;
    Ok(t)
}
