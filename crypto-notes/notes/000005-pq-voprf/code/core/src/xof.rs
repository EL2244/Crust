//! Hashing on top of the sponge, and the counter-mode stream that all samplers read.

use crate::keccak::X4;
use crate::params::HW;
pub use crate::sponge::{block4, hash4, hash_block, Shake256, Shake256Reader};
use crate::wire::digest_at;

/// HW little-endian words.
pub type Digest = [u64; HW];

/// A source of 64-bit words.
pub trait Xof {
    /// The next word.
    fn word(&mut self) -> u64;
    /// The next `out.len()` words.
    fn fill(&mut self, out: &mut [u64]);
}

/// SHAKE256 of `m`, `out.len()` bytes.
pub fn shake256(m: &[u8], out: &mut [u8]) {
    let mut h = Shake256::new();
    h.absorb(m);
    let mut r = h.finish();
    r.squeeze(out);
}

/// The first HW words of SHAKE256(tag || a || b).
pub fn hash2(tag: u64, a: &[u64], b: &[u64]) -> Digest {
    digest_at(&hash_block(tag, a, b))
}

/// The first HW words of SHAKE256(tag || m).
pub fn hash(tag: u64, m: &[u64]) -> Digest {
    hash2(tag, m, &[])
}

/// The words of blocks 0, 1, 2, ... in order, block `j` being SHAKE256(tag || seed || sid || j), 136 bytes.
pub struct Stream {
    tag: u64,
    seed: Digest,
    sid: u64,
    /// Index of the first block that is not yet in `buf`.
    ctr: u64,
    buf: [u64; 68],
    /// Number of words of `buf` already used.
    p: usize,
}

#[inline(always)]
fn copy_block(buf: &mut [u64; 68], s: &[X4; 25], l: usize) {
    let mut i = 0;
    while i < 17 {
        buf[17 * l + i] = s[i][l];
        i += 1;
    }
}

impl Stream {
    pub fn new(tag: u64, seed: &Digest, sid: u64) -> Self {
        Self::at_block(tag, seed, sid, 0)
    }

    /// The stream from block `j` on, that is from word `17 * j`.
    pub fn at_block(tag: u64, seed: &Digest, sid: u64, j: u64) -> Self {
        Stream { tag, seed: *seed, sid, ctr: j, buf: [0; 68], p: 68 }
    }

    fn refill(&mut self) {
        sylvanite_ct::avx2! { _ =>
            let c = self.ctr;
            let ctr = [c, c.wrapping_add(1), c.wrapping_add(2), c.wrapping_add(3)];
            let s = block4(self.tag, &self.seed, [self.sid; 4], ctr);
            copy_block(&mut self.buf, &s, 0);
            copy_block(&mut self.buf, &s, 1);
            copy_block(&mut self.buf, &s, 2);
            copy_block(&mut self.buf, &s, 3);
            self.ctr = c.wrapping_add(4);
            self.p = 0;
        }
    }
}

fn copy_words(out: &mut [u64], i: usize, buf: &[u64; 68], p: usize, n: usize) {
    let mut k = 0;
    while k < n {
        out[i + k] = buf[p + k];
        k += 1;
    }
}

impl Xof for Stream {
    #[inline]
    fn word(&mut self) -> u64 {
        if self.p == 68 {
            self.refill();
        }
        let w = self.buf[self.p];
        self.p += 1;
        w
    }

    fn fill(&mut self, out: &mut [u64]) {
        let mut i = 0;
        while i < out.len() {
            if self.p == 68 {
                self.refill();
            }
            let left = out.len() - i;
            let have = 68 - self.p;
            let n = if left < have { left } else { have };
            copy_words(out, i, &self.buf, self.p, n);
            self.p += n;
            i += n;
        }
    }
}
