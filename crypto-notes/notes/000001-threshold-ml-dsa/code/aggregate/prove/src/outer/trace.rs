//! The trace of the Keccak layers (aggregate-proof-system.md, section 5, item 5, and section 7.1): the columns of each
//! call, and for the rows of the call banks B(i) = pi rho theta S(i) for the six rounds of each half call, block by
//! block.
//!
//! Row tau = u + U (j + 2 b) covers half j of call n = b U + u, rounds 12 + 6 j to 17 + 6 j of `Keccak-f[1600]`. Rows of
//! the banks from nb on have zero states and are not stored.
use super::layout::*;
use crate::outer::keccak::RC;
use crate::outer::kernels::Z;
use crate::outer::kernels::ld;
use crate::outer::kernels::linear8;
use crate::outer::pool::Buf;
use crate::outer::pool::Shared;
use crate::outer::simd::K8;
use aggregate_simd::isa::*;
use rayon::prelude::*;

/// The first round of p12 among Keccak-f's 24.
const FIRST_ROUND: usize = 12;
/// Rows of the call banks.
pub fn live(lay: &Layout) -> usize {
    (2 * lay.nb) << lay.lu
}
/// The call and the half that row tau covers.
#[inline(always)]
pub fn call_of(lay: &Layout, tau: usize) -> (usize, usize) {
    (((tau >> (lay.lu + 1)) << lay.lu) + (tau & (lay.u() - 1)), tau >> lay.lu & 1)
}
/// chi of eight states, with rc added to lane 0.
#[inline(always)]
fn chi8(b: &[Z; 25], rc: u64) -> [Z; 25] {
    let mut o: [Z; 25] = crate::outer::arr::from_fn(|l| {
        _mm512_ternarylogic_epi64::<0xd2>(b[l], b[l / 5 * 5 + (l + 1) % 5], b[l / 5 * 5 + (l + 2) % 5])
    });
    o[0] = _mm512_xor_si512(o[0], _mm512_set1_epi64(rc as i64));
    o
}
/// Eight states, lane by lane: three transposes of 8 by 8 words and lane 24.
#[inline(always)]
fn lanes8(st: [&[u64; 25]; 8]) -> [Z; 25] {
    // SAFETY: each load reads eight words of a state of 25 from 8 g, g < 3.
    unsafe {
        let mut a = [_mm512_setzero_si512(); 25];
        for g in 0..3 {
            let r: [Z; 8] =
                crate::outer::arr::from_fn(|k| _mm512_loadu_si512(st[k].as_ptr().add(8 * g) as *const _));
            let t: [Z; 8] = crate::outer::arr::from_fn(|k| {
                if k % 2 == 0 {
                    _mm512_unpacklo_epi64(r[k], r[k + 1])
                } else {
                    _mm512_unpackhi_epi64(r[k - 1], r[k])
                }
            });
            for h in 0..2 {
                let (p0, p1) = (
                    _mm512_shuffle_i64x2::<0x88>(t[h], t[2 + h]),
                    _mm512_shuffle_i64x2::<0xdd>(t[h], t[2 + h]),
                );
                let (p2, p3) = (
                    _mm512_shuffle_i64x2::<0x88>(t[4 + h], t[6 + h]),
                    _mm512_shuffle_i64x2::<0xdd>(t[4 + h], t[6 + h]),
                );
                a[8 * g + h] = _mm512_shuffle_i64x2::<0x88>(p0, p2);
                a[8 * g + 4 + h] = _mm512_shuffle_i64x2::<0xdd>(p0, p2);
                a[8 * g + 2 + h] = _mm512_shuffle_i64x2::<0x88>(p1, p3);
                a[8 * g + 6 + h] = _mm512_shuffle_i64x2::<0xdd>(p1, p3);
            }
        }
        a[24] = K8::from_array(crate::outer::arr::from_fn(|k| st[k][24])).0;
        a
    }
}

/// Checks that call n is one of the layout's and that lane 16 of its input is zero.
pub fn check_input(lay: &Layout, n: usize, s: &[u64; 25]) {
    assert!(n < lay.calls(), "call {n} is past the calls of the layout");
    assert!(s[16] == 0, "call {n}: input lane 16 is not zero");
}

/// B(i) of the rows of the call banks, for i < 6, block by block.
pub struct States {
    /// Blocks of eight rows: live(lay) / 8.
    pub blocks: usize,
    b: Vec<Buf<K8>>,
}
impl States {
    /// Room for the states of a layout.
    fn alloc(lay: &Layout) -> States {
        let blocks = live(lay) / 8;
        States { blocks, b: (0..6).map(|_| Buf::pooled(25 * blocks)).collect() }
    }
    /// The states from the witness. S(0) of half 0 is the committed input: lane 16 zero, and lanes 17 to 24 from
    /// columns 16 to
    /// 23. S(0) of half 1 is the committed middle state, from column COL_MID. S(i + 1) = chi(B(i)) with RC[12 + 6 j +
    ///    i] in lane 0.
    pub fn new(lay: &Layout, w: &[u64]) -> States {
        assert!(lay.valid() && w.len() == 1 << lay.mu);
        let st = Self::alloc(lay);
        let pb: [Shared<K8>; 6] = core::array::from_fn(|i| Shared(st.b[i].ptr()));
        // SAFETY: calls n to n + 7 lie in one bank (lu >= 3) and c < 64, so lay.at(n, c) + 8 <= w.len() in a
        // valid layout, as asserted; put writes block blk < blocks of each buffer, and no other task does.
        (0..st.blocks).into_par_iter().with_min_len(8).for_each(|blk| unsafe {
            let (n, j) = call_of(lay, 8 * blk);
            let col = |c: usize| ld(w, lay.at(n, c));
            let zero = _mm512_setzero_si512();
            let mut a: [Z; 25] = if j == 1 {
                crate::outer::arr::from_fn(|l| col(COL_MID + l))
            } else {
                crate::outer::arr::from_fn(|l| {
                    if l < 16 {
                        col(l)
                    } else if l == 16 {
                        zero
                    } else {
                        col(l - 1)
                    }
                })
            };
            let r0 = FIRST_ROUND + 6 * j;
            for i in 0..6 {
                let x = linear8(&a);
                put(pb[i], blk, &x);
                if i < 5 {
                    a = chi8(&x, RC[r0 + i])
                }
            }
        });
        st
    }
    /// B(i), one [Z; 25] for each block of eight rows: block k holds rows 8 k to 8 k + 7, lane by lane.
    pub fn b(&self, i: usize) -> &[[Z; 25]] {
        let b = &self.b[i];
        // SAFETY: K8 is a transparent wrapper of __m512i, so a [Z; 25] is 25 K8 with K8's alignment; the slice covers
        // whole blocks of the buffer, which stays borrowed with self.
        unsafe { core::slice::from_raw_parts(b.ptr() as *const [Z; 25], b.len() / 25) }
    }
}
/// Writes the 25 lanes of block blk.
///
/// # Safety
/// p points to a buffer of at least 25 (blk + 1) vectors, and no other task writes block blk at the same time.
#[inline(always)]
unsafe fn put(p: Shared<K8>, blk: usize, x: &[Z; 25]) {
    // SAFETY: the caller's duty.
    unsafe {
        for l in 0..25 {
            *p.at(25 * blk + l) = K8(x[l])
        }
    }
}

/// Writes the columns of each call into the witness, from the inputs that input gives, or zero where it gives none: the
/// input, the middle state of half 1, and the outputs.
pub fn write_calls<'a>(lay: &Layout, input: impl Fn(usize) -> Option<&'a [u64; 25]> + Sync, w: &mut [u64]) {
    assert!(lay.valid() && w.len() == 1 << lay.mu);
    let p = Shared(w.as_mut_ptr());
    // SAFETY: the columns of calls n to n + 7 lie inside w in a valid layout, as asserted above, and each task writes
    // those of its own eight calls alone.
    (0..lay.calls() / 8).into_par_iter().with_min_len(8).for_each(|k| unsafe {
        let n = 8 * k;
        let zero = [0; 25];
        let st: [&[u64; 25]; 8] = crate::outer::arr::from_fn(|k| match input(n + k) {
            Some(s) => {
                check_input(lay, n + k, s);
                s
            }
            None => &zero,
        });
        let mut a = lanes8(st);
        let put_w = |c: usize, v: Z| _mm512_storeu_si512(p.at(lay.at(n, c)) as *mut _, v);
        for l in 0..16 {
            put_w(l, a[l])
        }
        for l in 17..25 {
            put_w(l - 1, a[l])
        }
        for j in 0..2 {
            if j == 1 {
                for l in 0..25 {
                    put_w(COL_MID + l, a[l])
                }
            }
            for i in 0..6 {
                a = chi8(&linear8(&a), RC[FIRST_ROUND + 6 * j + i]);
            }
        }
        for l in 0..OUTS {
            put_w(COL_OUT + l, a[l])
        }
        for l in 17..25 {
            put_w(COL_CAP_OUT + l - 17, a[l])
        }
    });
}
