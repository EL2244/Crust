//! Runs of weights w[u] b_i and w[u] b_i^* over the indices p = u * s + i, as batching and packing give them.
//! Both are multiples of powers of x: b_i = x^i, and b_i^* = cdual (x^(s-1-i) + (tail >> (i + 1))).
use crate::field::{El, Gf};
use std::arch::x86_64::*;

type Z = __m512i;
const PAD: usize = 16;

/// A buffer for one run at a time.
#[derive(Default)]
pub struct Run {
    buf: Vec<El>,
}

/// x^16 times each lane
#[inline(always)]
unsafe fn step(v: Z, over: Z, tail: Z, mask: Z) -> Z {
    let t = _mm512_clmulepi64_epi128::<1>(_mm512_srlv_epi64(v, over), tail);
    // (shifted & mask) ^ t
    _mm512_ternarylogic_epi64::<0x6a>(_mm512_shldi_epi64::<16>(v, _mm512_bslli_epi128::<8>(v)), mask, t)
}

impl Run {
    fn fill(&mut self, e: &Gf, w: &[El], from: usize, n: usize, dual: bool) -> &[El] {
        let s = e.s as usize;
        let (u0, u1) = (from / s, (from + n).div_ceil(s));
        self.buf.resize((u1 - u0) * s + 2 * PAD, 0);
        unsafe {
            let (over, tail, mask) = (_mm512_set1_epi64(e.s as i64 - 80), _mm512_set1_epi64(e.tail as i64), Gf::splat(e.mask));
            let first: [Z; 4] = std::array::from_fn(|k| {
                e.up4(std::mem::transmute::<[El; 4], Z>(std::array::from_fn(|j| 1 << (4 * k + if dual { 3 - j } else { j }))))
            });
            let base = self.buf.as_mut_ptr().add(PAD);
            // a run overshoots by less than 16 elements, upward for b_i and downward for b_i^*; the next run overwrites them
            for t in 0..u1 - u0 {
                let u = if dual { u1 - 1 - t } else { u0 + t };
                let o = base.add((u - u0) * s);
                let c = Gf::splat(if dual { e.mul(w[u], e.cdual()) } else { w[u] });
                let mut v = first.map(|f| e.mul4(f, c));
                for i in (0..s).step_by(16) {
                    for k in 0..4 {
                        let at = if dual { s as isize - 4 - (i + 4 * k) as isize } else { (i + 4 * k) as isize };
                        _mm512_storeu_si512(o.offset(at) as *mut _, v[k]);
                        v[k] = step(v[k], over, tail, mask);
                    }
                }
                if dual {
                    let mut r = e.tail & !1;
                    while r != 0 {
                        let j = r.trailing_zeros() as usize;
                        for i in 0..j {
                            *o.add(i) ^= *o.add(s - j + i);
                        }
                        r &= r - 1;
                    }
                }
            }
        }
        &self.buf[PAD + from - u0 * s..][..n]
    }
    /// w[p / s] b_(p % s) for p in from..from + n
    pub fn basis(&mut self, e: &Gf, w: &[El], from: usize, n: usize) -> &[El] {
        self.fill(e, w, from, n, false)
    }
    /// w[p / s] b_(p % s)^* for p in from..from + n
    pub fn dual(&mut self, e: &Gf, w: &[El], from: usize, n: usize) -> &[El] {
        self.fill(e, w, from, n, true)
    }
}

/// the sum of a[i] over the set bits i
pub fn select(a: &[El], mut bits: u64) -> El {
    let mut s = 0;
    while bits != 0 {
        s ^= a[bits.trailing_zeros() as usize];
        bits &= bits - 1;
    }
    s
}

/// doubles each of four bits, as a mask for the halves of four elements
#[inline(always)]
pub fn mask4(bits: u64) -> u8 {
    unsafe { _pdep_u64(bits & 15, 0x55) as u8 * 3 }
}

#[cfg(test)]
pub mod tests {
    use super::*;
    pub fn random(n: usize, f: &Gf, seed: u128) -> Vec<El> {
        let mut x = seed;
        (0..n)
            .map(|_| {
                x = x.wrapping_mul(0x2360ed051fc65da44385df649fccf645).wrapping_add(77);
                (x ^ x >> 64 ^ x << 37) & f.mask
            })
            .collect()
    }
    #[test]
    fn runs() {
        for s in [80, 106, 120, 128] {
            let e = Gf::new(s);
            let (w, s) = (random(9, &e, 1), s as usize);
            let mut r = Run::default();
            for (i, x) in r.basis(&e, &w, 150, 500).iter().enumerate() {
                assert_eq!(*x, e.mul(w[(150 + i) / s], 1 << ((150 + i) % s)));
            }
            for (i, x) in r.dual(&e, &w, 77, 600).iter().enumerate() {
                assert_eq!(*x, e.mul(w[(77 + i) / s], e.dual[(77 + i) % s]));
            }
        }
    }
}
