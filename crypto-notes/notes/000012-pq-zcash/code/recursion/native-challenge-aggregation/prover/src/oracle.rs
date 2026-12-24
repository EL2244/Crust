//! Native oracle G: SHAKE256, one permutation per grinding try. Never used inside a circuit.
use crate::field::*;
use std::arch::x86_64::*;
const RC: [u64; 24] = [
    0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009,
    0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080,
    0x80000001, 0x8000000080008008,
];
const RO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
pub fn kf(s: &mut [u64; 25]) {
    for rc in RC {
        let c: [u64; 5] = std::array::from_fn(|x| s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20]);
        let mut b = [0u64; 25];
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                b[y + 5 * ((2 * x + 3 * y) % 5)] = (s[x + 5 * y] ^ d).rotate_left(RO[x + 5 * y]);
            }
        }
        for y in 0..5 {
            for x in 0..5 {
                s[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
            }
        }
        s[0] ^= rc;
    }
}
unsafe fn kf8(s: &mut [__m512i; 25]) {
    for rc in RC {
        let t = |a, b, c| _mm512_ternarylogic_epi64(a, b, c, 0x96);
        let c: [__m512i; 5] = std::array::from_fn(|x| t(t(s[x], s[x + 5], s[x + 10]), s[x + 15], s[x + 20]));
        let mut b = *s;
        for x in 0..5 {
            let r = _mm512_rol_epi64(c[(x + 1) % 5], 1);
            for y in 0..5 {
                b[y + 5 * ((2 * x + 3 * y) % 5)] =
                    _mm512_rolv_epi64(t(s[x + 5 * y], c[(x + 4) % 5], r), _mm512_set1_epi64(RO[x + 5 * y] as i64));
            }
        }
        for y in 0..5 {
            for x in 0..5 {
                s[x + 5 * y] =
                    _mm512_ternarylogic_epi64(b[x + 5 * y], b[(x + 1) % 5 + 5 * y], b[(x + 2) % 5 + 5 * y], 0xd2);
            }
        }
        s[0] = _mm512_xor_si512(s[0], _mm512_set1_epi64(rc as i64));
    }
}
/// SHAKE256 of whole words; returns the state, whose first 17 words are the output.
pub fn shake(w: &[u64]) -> [u64; 25] {
    let mut s = [0u64; 25];
    let mut i = 0;
    for &x in w {
        s[i] ^= x;
        i += 1;
        if i == 17 {
            kf(&mut s);
            i = 0;
        }
    }
    s[i] ^= 0x1f;
    s[16] ^= 1 << 63;
    kf(&mut s);
    s
}
/// Set only by view_rank, which compares many proofs under the same challenges: the oracle then ignores the statement
/// and the digests, so proofs are not sound.
pub static FIXED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
fn fx<'a>(w: &'a [u64]) -> &'a [u64] {
    if FIXED.load(std::sync::atomic::Ordering::Relaxed) { &[] } else { w }
}
/// 512-bit chain; query i = SHAKE256(1, chain, d_i, nonce) = (grinding word, next chain); challenges = SHAKE256(2,
/// chain).
#[derive(Clone)]
pub struct G {
    pub c: [u64; 8],
    buf: [u64; 25],
    i: usize,
}
impl G {
    pub fn new(w: &[u64]) -> G {
        let s = shake(&[&[0], fx(w)].concat());
        let mut g = G { c: s[..8].try_into().unwrap(), buf: s, i: 0 };
        g.reset();
        g
    }
    fn reset(&mut self) {
        self.buf = shake(&[&[2], &self.c[..]].concat());
        self.i = 0;
    }
    pub fn query(&mut self, d: &[u64], nonce: u64, b: u32) -> bool {
        let s = shake(&[&[1], &self.c[..], fx(d), &[nonce]].concat());
        self.c.copy_from_slice(&s[1..9]);
        self.reset();
        s[0] & ((1 << b) - 1) == 0
    }
    pub fn grind(&self, d: &[u64], b: u32) -> u64 {
        if b == 0 {
            return 0;
        }
        let w = [&[1], &self.c[..], d].concat();
        let n = w.len();
        assert!(n < 15);
        unsafe {
            let mut s0 = [_mm512_setzero_si512(); 25];
            for i in 0..n {
                s0[i] = _mm512_set1_epi64(w[i] as i64);
            }
            s0[n + 1] = _mm512_set1_epi64(0x1f);
            s0[16] = _mm512_set1_epi64(i64::MIN);
            let mut k = 0;
            loop {
                let mut s = s0;
                s[n] = _mm512_add_epi64(_mm512_set1_epi64(k), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7));
                kf8(&mut s);
                let z = _mm512_testn_epi64_mask(s[0], _mm512_set1_epi64((1 << b) - 1));
                if z != 0 {
                    return k as u64 + z.trailing_zeros() as u64;
                }
                k += 8;
            }
        }
    }
    pub fn w(&mut self) -> u64 {
        if self.i == 17 {
            kf(&mut self.buf);
            self.i = 0;
        }
        self.i += 1;
        self.buf[self.i - 1]
    }
    /// an element outside K (2^191 values)
    pub fn f(&mut self) -> F {
        F([self.w(), self.w() | 1, self.w()])
    }
    pub fn pos(&mut self, t: usize, d: usize) -> Vec<u64> {
        let per = 64 / d;
        let mut w = 0;
        (0..t)
            .map(|j| {
                if j % per == 0 {
                    w = self.w();
                }
                let x = w & ((1 << d) - 1);
                w >>= d;
                (j as u64) << d | x
            })
            .collect()
    }
}
