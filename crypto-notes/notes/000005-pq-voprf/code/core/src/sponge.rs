//! SHAKE256. In this crate no other module calls the permutation. The Lean translation makes the
//! permutation a parameter of this module, and this module's public items a parameter of their callers.

use crate::keccak::{f1600, f1600x4, X4};
use crate::params::HW;

type Digest = [u64; HW];

/// SHAKE256 while it absorbs.
pub struct Shake256 {
    s: [u64; 25],
    n: usize,
}

/// SHAKE256 while it squeezes.
pub struct Shake256Reader {
    s: [u64; 25],
    n: usize,
}

fn rate(s: &[u64; 25]) -> [u64; 17] {
    [
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], s[8], s[9], s[10], s[11], s[12], s[13], s[14], s[15],
        s[16],
    ]
}

impl Shake256 {
    pub fn new() -> Self {
        Shake256 { s: [0; 25], n: 0 }
    }

    fn byte(&mut self, b: u8) {
        self.s[self.n / 8] ^= (b as u64) << (8 * (self.n % 8));
        self.n += 1;
        if self.n == 136 {
            f1600(&mut self.s);
            self.n = 0;
        }
    }

    pub fn absorb(&mut self, data: &[u8]) {
        let mut i = 0;
        while i < data.len() {
            self.byte(data[i]);
            i += 1;
        }
    }

    /// Absorbs the eight bytes of `w`, least significant first.
    pub fn absorb_word(&mut self, w: u64) {
        let mut i = 0;
        while i < 8 {
            self.byte((w >> (8 * i)) as u8);
            i += 1;
        }
    }

    pub fn finish(self) -> Shake256Reader {
        let mut s = self.s;
        s[self.n / 8] ^= 0x1f << (8 * (self.n % 8));
        s[16] ^= 0x80 << 56;
        f1600(&mut s);
        Shake256Reader { s, n: 0 }
    }

    /// The first 136 bytes of output.
    pub fn block(self) -> [u64; 17] {
        rate(&self.finish().s)
    }
}

impl Shake256Reader {
    fn byte(&mut self) -> u8 {
        if self.n == 136 {
            f1600(&mut self.s);
            self.n = 0;
        }
        let b = (self.s[self.n / 8] >> (8 * (self.n % 8))) as u8;
        self.n += 1;
        b
    }

    /// The next `out.len()` bytes of output.
    pub fn squeeze(&mut self, out: &mut [u8]) {
        let mut i = 0;
        while i < out.len() {
            out[i] = self.byte();
            i += 1;
        }
    }
}

/// Absorbs whole words into a state of which `p` words of the current block are filled.
fn absorb_words(s: &mut [u64; 25], mut p: usize, m: &[u64]) -> usize {
    let mut i = 0;
    while i < m.len() {
        s[p] ^= m[i];
        p += 1;
        if p == 17 {
            f1600(s);
            p = 0;
        }
        i += 1;
    }
    p
}

/// The first 136 bytes of SHAKE256(tag || a || b), all words little-endian.
pub fn hash_block(tag: u64, a: &[u64], b: &[u64]) -> [u64; 17] {
    let mut s = [0u64; 25];
    s[0] = tag;
    let p = absorb_words(&mut s, 1, a);
    let p = absorb_words(&mut s, p, b);
    s[p] ^= 0x1f;
    s[16] ^= 0x80 << 56;
    f1600(&mut s);
    rate(&s)
}

#[inline(always)]
fn xor4(a: X4, b: X4) -> X4 {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
}

#[inline(always)]
fn digest(s: &[X4; 25], l: usize) -> Digest {
    let mut d = [0u64; HW];
    let mut i = 0;
    while i < HW {
        d[i] = s[i][l];
        i += 1;
    }
    d
}

/// Four hashes at once: result `l` is `hash(tag[l], m[..][l])`.
pub fn hash4(tag: X4, m: &[X4]) -> [Digest; 4] {
    sylvanite_ct::avx2! { _ =>
        let mut s = [[0u64; 4]; 25];
        s[0] = tag;
        let mut p = 1;
        let mut i = 0;
        while i < m.len() {
            s[p] = xor4(s[p], m[i]);
            p += 1;
            if p == 17 {
                f1600x4(&mut s);
                p = 0;
            }
            i += 1;
        }
        s[p] = xor4(s[p], [0x1f; 4]);
        s[16] = xor4(s[16], [0x80 << 56; 4]);
        f1600x4(&mut s);
        [digest(&s, 0), digest(&s, 1), digest(&s, 2), digest(&s, 3)]
    }
}

/// Lane `l` of the first 17 words is SHAKE256(tag || seed || sid[l] || ctr[l]), 136 bytes.
#[inline(always)]
pub fn block4(tag: u64, seed: &Digest, sid: X4, ctr: X4) -> [X4; 25] {
    let mut s = [[0u64; 4]; 25];
    s[0] = [tag; 4];
    let mut i = 0;
    while i < HW {
        s[i + 1] = [seed[i]; 4];
        i += 1;
    }
    s[HW + 1] = sid;
    s[HW + 2] = ctr;
    s[HW + 3] = [0x1f; 4];
    s[16] = [0x80 << 56; 4];
    f1600x4(&mut s);
    s
}
