//! Domain separation, the Fiat-Shamir chain, and sampling of public challenges.

use crate::par::{first, Search};
use crate::params::{DIGEST_BYTES, HW};
use crate::wire::digest_at;
use crate::xof::{block4, hash2, Digest, Shake256, Stream, Xof};
use alloc::vec::Vec;
use sylvanite_ct::{public64, public_bool};

/// Tries per element before a sampler gives up.
pub const TRIES: usize = 256;

/// One Fiat-Shamir step: the hash of the previous state and a message.
pub fn fs(tag: u64, h: &Digest, msg: &[u64]) -> Digest {
    hash2(tag, h, msg)
}

/// Hashes a tag and a list of byte strings, each preceded by its length in eight bytes.
pub struct Transcript {
    h: Shake256,
}

impl Transcript {
    pub fn new(tag: u64) -> Self {
        let mut h = Shake256::new();
        h.absorb_word(tag);
        Transcript { h }
    }

    pub fn field(&mut self, data: &[u8]) {
        self.h.absorb_word(data.len() as u64);
        self.h.absorb(data);
    }

    /// The same as `field` on the bytes of the digest.
    pub fn field_digest(&mut self, d: &Digest) {
        self.h.absorb_word(DIGEST_BYTES as u64);
        let mut i = 0;
        while i < HW {
            self.h.absorb_word(d[i]);
            i += 1;
        }
    }

    /// The first HW words of output.
    pub fn digest(self) -> Digest {
        digest_at(&self.h.block())
    }

    /// The first 136 bytes of output.
    pub fn block(self) -> [u64; 17] {
        self.h.block()
    }
}

fn le64(b: &[u8; DIGEST_BYTES], o: usize) -> u64 {
    let mut w = 0u64;
    let mut i = 8;
    while i > 0 {
        i -= 1;
        w = (w << 8) | (b[o + i] as u64);
    }
    w
}

pub fn digest_from_bytes(b: &[u8; DIGEST_BYTES]) -> Digest {
    let mut d = [0u64; HW];
    let mut i = 0;
    while i < HW {
        d[i] = le64(b, 8 * i);
        i += 1;
    }
    d
}

pub fn digest_to_bytes(d: &Digest) -> [u8; DIGEST_BYTES] {
    let mut b = [0u8; DIGEST_BYTES];
    let mut i = 0;
    while i < DIGEST_BYTES {
        b[i] = (d[i / 8] >> (8 * (i % 8))) as u8;
        i += 1;
    }
    b
}

/// A uniform value below `q`: the low `bits` bits of the first word for which they are below `q`.
/// The running time shows which words were rejected and nothing about the accepted one.
pub fn uniform<X: Xof>(x: &mut X, q: u64, bits: u32) -> Option<u64> {
    let mask = (1u64 << bits) - 1;
    let mut r = None;
    let mut t = 0;
    while t < TRIES {
        let v = x.word() & mask;
        // A rejection decision: it does not depend on the value that is kept.
        if public_bool(v < q) {
            r = Some(v);
            t = TRIES;
        } else {
            t += 1;
        }
    }
    r
}

/// Fills `out` with uniform values below `q`; false if one of them ran out of tries.
pub fn uniform_fill<X: Xof>(x: &mut X, q: u64, bits: u32, out: &mut [u64]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < out.len() {
        match uniform(x, q, bits) {
            Some(v) => {
                out[i] = v;
                i += 1;
            }
            None => {
                ok = false;
                i = out.len();
            }
        }
    }
    ok
}

fn contains(v: &Vec<usize>, x: usize) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < v.len() {
        if v[i] == x {
            found = true;
        }
        i += 1;
    }
    found
}

/// Adds `x` to the ascending vector `v`.
fn insert_sorted(v: &mut Vec<usize>, x: usize) {
    let mut i = v.len();
    v.push(x);
    while i > 0 && v[i - 1] > x {
        v[i] = v[i - 1];
        i -= 1;
    }
    v[i] = x;
}

/// A value below `2^logn` that is not in `v`.
fn fresh<X: Xof>(x: &mut X, logn: u32, v: &Vec<usize>) -> Option<usize> {
    let mask = (1u64 << logn) - 1;
    let mut r = None;
    let mut t = 0;
    while t < TRIES {
        // A challenge.
        let c = public64(x.word() & mask) as usize;
        if contains(v, c) {
            t += 1;
        } else {
            r = Some(c);
            t = TRIES;
        }
    }
    r
}

/// `l` distinct values below `2^logn`, ascending.
pub fn positions<X: Xof>(x: &mut X, logn: u32, l: usize) -> Option<Vec<usize>> {
    let mut v = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while i < l {
        match fresh(x, logn, &v) {
            Some(c) => {
                insert_sorted(&mut v, c);
                i += 1;
            }
            None => {
                ok = false;
                i = l;
            }
        }
    }
    if ok { Some(v) } else { None }
}

/// Nonces that one grinding job tries.
const GRIND_STEP: u64 = 512;

/// The least nonce in lo..lo + GRIND_STEP whose stream starts with a word that is zero under `mask`.
fn grind_range(tag: u64, h: &Digest, mask: u64, lo: u64) -> Option<u64> {
    sylvanite_ct::avx2! { _ =>
        let end = lo + GRIND_STEP;
        let mut r = None;
        let mut n = lo;
        while n < end {
            let w = block4(tag, h, [n, n + 1, n + 2, n + 3], [0; 4])[0];
            // Tests on challenges.
            if public_bool(w[0] & mask == 0) {
                r = Some(n);
                n = end;
            } else if public_bool(w[1] & mask == 0) {
                r = Some(n + 1);
                n = end;
            } else if public_bool(w[2] & mask == 0) {
                r = Some(n + 2);
                n = end;
            } else if public_bool(w[3] & mask == 0) {
                r = Some(n + 3);
                n = end;
            } else {
                n += 4;
            }
        }
        r
    }
}

struct Grind {
    tag: u64,
    h: Digest,
    mask: u64,
}

impl Search<u64> for Grind {
    fn find(&self, i: usize) -> Option<u64> {
        grind_range(self.tag, &self.h, self.mask, i as u64 * GRIND_STEP)
    }
}

/// The least nonce below 2^32 whose stream starts with a word with `g` low zero bits.
pub fn grind(tag: u64, h: &Digest, g: u32) -> Option<u64> {
    first(&Grind { tag, h: *h, mask: (1u64 << g) - 1 }, 1 << 23)
}

/// The query positions for a nonce; `None` if the nonce is too large or fails the grinding test, or if the sampler gives up.
pub fn queries(tag: u64, h: &Digest, nonce: u64, g: u32, logn: u32, l: usize) -> Option<Vec<usize>> {
    let mut x = Stream::new(tag, h, nonce);
    let w = x.word();
    // A test on a challenge.
    if nonce < 1 << 32 && public_bool(w & ((1u64 << g) - 1) == 0) {
        positions(&mut x, logn, l)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn low_zero(h: &Digest, n: u64, mask: u64) -> bool {
        Stream::new(1, h, n).word() & mask == 0
    }

    #[test]
    fn a_grinding_job_tries_its_range_only() {
        let mask = (1 << 9) - 1;
        for i in 0..40 {
            let h = [i; HW];
            // Every start, so that a nonce that passes falls on both sides of both ends.
            let hit = (600..).find(|&n| low_zero(&h, n, mask)).unwrap();
            for lo in (hit - 520..hit - 505).chain(hit - 5..hit + 2) {
                assert_eq!(grind_range(1, &h, mask, lo), (lo..lo + 512).find(|&n| low_zero(&h, n, mask)));
            }
            assert_eq!(Grind { tag: 1, h, mask }.find(300), grind_range(1, &h, mask, 300 * 512));
        }
    }

    #[test]
    fn nonces_are_below_two_to_the_32() {
        let allowed = [0, 1 << 31, (1 << 32) - 1, 1 << 32].map(|n| queries(1, &[1; HW], n, 0, 10, 5).is_some());
        assert_eq!(allowed, [true, true, true, false]);
    }

    /// Rejected words, then one that is accepted.
    struct After(usize);
    impl Xof for After {
        fn word(&mut self) -> u64 {
            self.0 = self.0.wrapping_sub(1);
            (self.0 < 1 << 20) as u64
        }
        fn fill(&mut self, _: &mut [u64]) {}
    }

    #[test]
    fn samplers_try_256_words() {
        assert_eq!([255, 256].map(|n| uniform(&mut After(n), 1, 1)), [Some(0), None]);
        assert_eq!([255, 256].map(|n| fresh(&mut After(n), 1, &alloc::vec![1])), [Some(0), None]);
    }
}
