//! SHA-256, the challenge hash rho of Section E, with searches for nonces on sixteen lanes and all cores.
//! Inputs that start with the bytes 1 to 4 belong to the last layer's trees (tree.rs, sorted.rs).
use crate::sha2::{feed, round, step, unrolled, word};
use std::arch::x86_64::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::Mutex;

pub type Digest = [u8; 32];
type Z = __m512i;

const IV: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
#[rustfmt::skip]
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// one compression, with the SHA instructions
fn compress(h: &mut [u32; 8], block: &[u8]) {
    assert!(block.len() == 64);
    unsafe {
        let swap = _mm_set_epi64x(0x0c0d0e0f08090a0b, 0x0405060700010203);
        let mut abef = _mm_set_epi32(h[0] as i32, h[1] as i32, h[4] as i32, h[5] as i32);
        let mut cdgh = _mm_set_epi32(h[2] as i32, h[3] as i32, h[6] as i32, h[7] as i32);
        let (a0, c0) = (abef, cdgh);
        let mut w: [__m128i; 4] = std::array::from_fn(|i| _mm_shuffle_epi8(_mm_loadu_si128(block.as_ptr().add(16 * i) as *const _), swap));
        for i in 0..16 {
            if i >= 4 {
                let t = _mm_add_epi32(_mm_sha256msg1_epu32(w[i % 4], w[(i + 1) % 4]), _mm_alignr_epi8::<4>(w[(i + 3) % 4], w[(i + 2) % 4]));
                w[i % 4] = _mm_sha256msg2_epu32(t, w[(i + 3) % 4]);
            }
            let t = _mm_add_epi32(w[i % 4], _mm_loadu_si128(K.as_ptr().add(4 * i) as *const _));
            cdgh = _mm_sha256rnds2_epu32(cdgh, abef, t);
            abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32::<14>(t));
        }
        let (a, c): ([u32; 4], [u32; 4]) = (std::mem::transmute(_mm_add_epi32(abef, a0)), std::mem::transmute(_mm_add_epi32(cdgh, c0)));
        *h = [a[3], a[2], c[3], c[2], a[1], a[0], c[1], c[0]];
    }
}

word!(W32: _mm512_add_epi32 _mm512_ror_epi32 _mm512_srli_epi32, |t| _mm512_set1_epi32(K[t] as i32),
      big [2 13 22] [6 11 25], small [7 18 3] [17 19 10]);

/// sixteen compressions; w holds the message words
#[inline(always)]
pub unsafe fn compress16(h: &mut [Z; 8], mut w: [Z; 16]) {
    let mut v = *h;
    unrolled!(for t in 0..64 {
        step::<W32>(&mut v, &mut w, t);
    });
    feed::<W32>(h, &v);
}
/// The XOR of n compressions from one state, of blocks whose last word grows by 'step'. The last one counts only in the lanes of 'mask'.
#[inline(always)]
pub unsafe fn sum16(start: &Midstate, mut w: [Z; 16], n: u32, step: i32, mask: u16) -> [Z; 8] {
    // rounds 0 to 14 do not see the last word
    let mut early = start.lanes();
    unrolled!(for t in 0..15 {
        self::step::<W32>(&mut early, &mut w, t);
    });
    let mut sum = [_mm512_setzero_si512(); 8];
    for i in 1..=n {
        let (mut v, mut x, mut h) = (early, w, start.lanes());
        unrolled!(for t in 15..64 {
            self::step::<W32>(&mut v, &mut x, t);
        });
        feed::<W32>(&mut h, &v);
        let lanes = if i == n { mask } else { !0 };
        for j in 0..8 {
            sum[j] = _mm512_mask_xor_epi32(sum[j], lanes, sum[j], h[j]);
        }
        w[15] = _mm512_add_epi32(w[15], _mm512_set1_epi32(step));
    }
    sum
}
/// a block that is the same in all lanes: its message schedule plus the round constants
pub struct Fixed([u32; 64]);
impl Fixed {
    pub fn new(block: &[u8]) -> Fixed {
        let mut w = [0u32; 64];
        for i in 0..64 {
            w[i] = if i < 16 {
                u32::from_be_bytes(block[4 * i..][..4].try_into().unwrap())
            } else {
                let (x, y) = (w[i - 15], w[i - 2]);
                (x.rotate_right(7) ^ x.rotate_right(18) ^ x >> 3)
                    .wrapping_add(y.rotate_right(17) ^ y.rotate_right(19) ^ y >> 10)
                    .wrapping_add(w[i - 16])
                    .wrapping_add(w[i - 7])
            };
        }
        Fixed(std::array::from_fn(|i| w[i].wrapping_add(K[i])))
    }
    #[inline(always)]
    pub unsafe fn compress16(&self, h: &mut [Z; 8]) {
        let mut v = *h;
        unrolled!(for t in 0..64 {
            round::<W32>(&mut v, t, _mm512_set1_epi32(self.0[t] as i32));
        });
        feed::<W32>(h, &v);
    }
}
/// reverses the bytes of each 32-bit word
#[inline(always)]
pub unsafe fn swap16(x: Z) -> Z {
    _mm512_shuffle_epi8(x, _mm512_set4_epi32(0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203))
}
/// the padding that follows a message of this many bytes
pub fn padding(len: u64) -> Vec<u8> {
    let mut p = vec![0x80];
    p.resize(((119 - len % 64) % 64 + 1) as usize, 0);
    p.extend((8 * len).to_be_bytes());
    p
}
pub fn digest(h: &[u32; 8]) -> Digest {
    let mut d = [0; 32];
    for i in 0..8 {
        d[4 * i..][..4].copy_from_slice(&h[i].to_be_bytes());
    }
    d
}

pub fn sha256(m: &[u8]) -> Digest {
    Midstate { h: IV, len: 0 }.finish(m)
}

/// the chaining value after a whole number of 64-byte blocks
#[derive(Clone)]
pub struct Midstate {
    pub h: [u32; 8],
    pub len: u64,
}
impl Midstate {
    pub fn new(blocks: &[u8]) -> Midstate {
        assert!(blocks.len() % 64 == 0);
        let mut h = IV;
        for b in blocks.chunks(64) {
            compress(&mut h, b);
        }
        Midstate { h, len: blocks.len() as u64 }
    }
    /// the state after one block that starts with these bytes and ends in zeros
    pub fn tagged(tag: &[u8]) -> Midstate {
        let mut b = [0; 64];
        b[..tag.len()].copy_from_slice(tag);
        Midstate::new(&b)
    }
    pub fn lanes(&self) -> [Z; 8] {
        unsafe { self.h.map(|x| _mm512_set1_epi32(x as i32)) }
    }
    /// SHA-256 of the blocks followed by 'tail'
    pub fn finish(&self, tail: &[u8]) -> Digest {
        let (mut h, n) = (self.h, tail.len() / 64 * 64);
        for b in tail[..n].chunks(64) {
            compress(&mut h, b);
        }
        for b in [&tail[n..], &padding(self.len + tail.len() as u64)].concat().chunks(64) {
            compress(&mut h, b);
        }
        digest(&h)
    }
    /// the answer for a nonce, which ends a block of zeros: finish(47 zero bytes || nu as 8 big-endian bytes)
    pub fn at(&self, nu: u64) -> Digest {
        self.finish(&[&[0; 47][..], &nu.to_be_bytes()].concat())
    }
    /// The least nu in from..to such that d = at(nu) has test(d) - target < bound (wrapping) and accept(nu, d).
    /// 'parallel' uses all cores when the range is long.
    pub fn search(
        &self,
        target: u64,
        bound: u64,
        from: u64,
        to: u64,
        parallel: bool,
        accept: impl Fn(u64, &Digest) -> bool + Sync,
    ) -> Option<(u64, Digest)> {
        let scan = Scan { mid: self, target, bound };
        const STEP: u64 = 1 << 12;
        if !parallel || rayon::current_num_threads() == 1 {
            return scan.run(from, to, &accept);
        }
        // a short start on one core settles the easy searches
        let first = to.min(from.saturating_add(2 * STEP));
        if let Some(x) = scan.run(from, first, &accept) {
            return Some(x);
        }
        let (next, best, found) = (AtomicU64::new(first), AtomicU64::new(to), Mutex::new(None));
        rayon::broadcast(|_| loop {
            let a = next.fetch_add(STEP, Relaxed);
            if a >= best.load(Relaxed) {
                break;
            }
            if let Some((nu, d)) = scan.run(a, to.min(a + STEP), &accept) {
                let mut f = found.lock().unwrap();
                if nu < best.load(Relaxed) {
                    best.store(nu, Relaxed);
                    *f = Some((nu, d));
                }
            }
        });
        found.into_inner().unwrap()
    }
    /// finish(j as 4 little-endian bytes) for j = 0, 1, ..: n bytes of stream
    pub fn stream(&self, n: usize) -> Vec<u8> {
        let m = n.div_ceil(32);
        let mut o = Vec::with_capacity(32 * m.next_multiple_of(16));
        if m < 6 {
            for j in 0..m as u32 {
                o.extend(self.finish(&j.to_le_bytes()));
            }
        } else {
            let block = [&[0; 4][..], &padding(self.len + 4)].concat();
            unsafe {
                let mut w: [Z; 16] =
                    std::array::from_fn(|i| _mm512_set1_epi32(i32::from_be_bytes(block[4 * i..][..4].try_into().unwrap())));
                for j in (0..m).step_by(16) {
                    w[0] = swap16(_mm512_add_epi32(_mm512_set1_epi32(j as i32), lane_numbers()));
                    let mut h = self.lanes();
                    compress16(&mut h, w);
                    for d in digests16(&h) {
                        o.extend(d);
                    }
                }
            }
        }
        o.truncate(n);
        o
    }
}
pub unsafe fn lane_numbers() -> Z {
    _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)
}
/// the digests in the sixteen lanes
#[inline]
pub unsafe fn digests16(h: &[Z; 8]) -> [Digest; 16] {
    let t: [[u32; 16]; 8] = std::mem::transmute(h.map(|x| swap16(x)));
    let o: [[u32; 8]; 16] = std::array::from_fn(|l| std::array::from_fn(|i| t[i][l]));
    std::mem::transmute(o)
}

/// The 64 bits of an answer that a proof of work tests: its last two words, the last one on top. That word is known three rounds early.
pub fn test(d: &Digest) -> u64 {
    u64::from_be_bytes(d[24..].try_into().unwrap()).rotate_left(32)
}

struct Scan<'a> {
    mid: &'a Midstate,
    target: u64,
    bound: u64,
}
impl Scan<'_> {
    fn run(&self, mut from: u64, to: u64, accept: &impl Fn(u64, &Digest) -> bool) -> Option<(u64, Digest)> {
        while from < to {
            let end = to.min((from | 0xff_ffff).saturating_add(1));
            if let Some(x) = unsafe { self.segment(from, end, accept) } {
                return Some(x);
            }
            from = end;
        }
        None
    }
    /// Only the low 24 bits of the nonce change. They are in word 13, so the first thirteen rounds are done once.
    unsafe fn segment(&self, from: u64, to: u64, accept: &impl Fn(u64, &Digest) -> bool) -> Option<(u64, Digest)> {
        let one = |x: u64| _mm512_set1_epi32(x as i32);
        let mut w0 = [_mm512_setzero_si512(); 16];
        (w0[11], w0[12], w0[14], w0[15]) = (one(from >> 56), one(from >> 24), one((self.mid.len + 55) >> 29), one(8 * (self.mid.len + 55)));
        let mut early = self.mid.lanes();
        unrolled!(for t in 0..13 {
            step::<W32>(&mut early, &mut w0, t);
        });
        // the last word of the digest filters the candidates
        let (h7, top) = (one((self.mid.h[7] as u64).wrapping_sub(self.target >> 32)), one(((self.bound >> 32) + 1).min(u32::MAX as u64)));
        let mut w13 = _mm512_add_epi32(one(from << 8 & !0xfff | 0x80), _mm512_slli_epi32::<8>(lane_numbers()));
        for base in (from & !15..to).step_by(16) {
            let (mut w, mut v) = (w0, early);
            w[13] = w13;
            w13 = _mm512_add_epi32(w13, one(16 << 8));
            unrolled!(for t in 13..61 {
                step::<W32>(&mut v, &mut w, t);
            });
            // round 60 left its e in v[7], where it would end as h
            let mut m = _mm512_cmple_epu32_mask(_mm512_add_epi32(v[7], h7), top);
            while m != 0 {
                let nu = base + m.trailing_zeros() as u64;
                m &= m - 1;
                if nu < from || nu >= to {
                    continue;
                }
                let d = self.mid.at(nu);
                if test(&d).wrapping_sub(self.target) < self.bound && accept(nu, &d) {
                    return Some((nu, d));
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn hex(d: &[u8]) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }
    #[test]
    fn fips_180_examples() {
        assert_eq!(hex(&sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(
            hex(&sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        assert_eq!(hex(&sha256(&vec![b'a'; 1000000])), "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
    }
    #[test]
    fn sums_and_fixed_blocks() {
        let m = Midstate::tagged(b"sum");
        let one = |l: u32, i: u32| {
            let words = (0..16).map(|j| 1000 * j + l + if j == 15 { 16 * i } else { 0 });
            let mut h = m.h;
            compress(&mut h, &words.flat_map(u32::to_be_bytes).collect::<Vec<u8>>());
            h
        };
        unsafe {
            let w = std::array::from_fn(|j| _mm512_add_epi32(_mm512_set1_epi32(1000 * j as i32), lane_numbers()));
            let got: [[u32; 16]; 8] = std::mem::transmute(sum16(&m, w, 3, 16, 0x001f));
            for l in 0..16 {
                let last = if l < 5 { one(l, 2) } else { [0; 8] };
                let want: [u32; 8] = std::array::from_fn(|j| one(l, 0)[j] ^ one(l, 1)[j] ^ last[j]);
                assert_eq!(got.map(|x| x[l as usize]), want);
            }
            let mut h = m.lanes();
            Fixed::new(&padding(64)).compress16(&mut h);
            assert_eq!(digests16(&h), [m.finish(&[]); 16]);
        }
    }
    #[test]
    fn lanes_agree() {
        let m = Midstate::tagged(b"xyz");
        let s = m.stream(1000);
        for j in 0..31u32 {
            assert_eq!(s[32 * j as usize..][..32], m.finish(&j.to_le_bytes()));
        }
        for n in [0u64, 1, 6, 11, 1 << 33] {
            let (target, bound, from) = (0xffff_fff0_0000_0001u64.wrapping_mul(n), u64::MAX / 30000, (n << 24).saturating_sub(777));
            let want = (from..).find(|nu| {
                let d = m.at(*nu);
                test(&d).wrapping_sub(target) < bound && d[3] & 1 == 0
            });
            for par in [false, true] {
                assert_eq!(m.search(target, bound, from, from + (1 << 30), par, |_, d| d[3] & 1 == 0).map(|x| x.0), want);
            }
            assert_eq!(m.search(target, bound, from, want.unwrap(), true, |_, d| d[3] & 1 == 0), None);
        }
    }
}
