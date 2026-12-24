//! Sums over rows of the products of chi on the grid {0, 1, inf}^6 of bit indices, in the bit-transposed domain: a
//! register holds one byte for each bit index, and the byte holds that bit of eight rows.
use super::Blk;
use super::cubic;
use super::t8x8;
use super::team;
use super::tri;
use crate::outer::bit_linear::BitSum;
use crate::outer::bit_linear::bit_t;
use crate::outer::bit_linear::bit_t_rev;
use crate::outer::bit_linear::byte_t;
use crate::outer::field::*;
use crate::outer::kernels::Z;
use crate::outer::kernels::fence;
use crate::outer::kernels::fold_word;
use crate::outer::kernels::tables;
use crate::outer::kernels::x2;
use crate::outer::pool::Buf;
use crate::outer::pool::Shared;
use crate::outer::simd::*;
use crate::outer::transcript::Prover;
use aggregate_simd::isa::*;
use rayon::prelude::*;
use std::sync::OnceLock;

/// Registers a lane: 729 points in 768 bytes.
pub(crate) const TW: usize = 12;
/// Bytes of an element of E: the weights that one row carries.
pub(crate) const NB: usize = 8 * ED;
/// The 64 running sums of one register over rows, as BitSum keeps them. A lane's grid takes TW such arrays.
pub(crate) type Acc = [Z; NB];
/// The weights of eight rows, as BitSum holds them.
pub(crate) type Wt = [u64; NB];
/// The weights of eight rows in the form that BitSum takes.
#[inline(always)]
pub(crate) fn weight(e: E8) -> Wt {
    // SAFETY: ED registers are NB words; every bit pattern is a value of both.
    unsafe { core::mem::transmute::<[Z; ED], Wt>(crate::outer::arr::map(e.0, |k| bit_t_rev(byte_t(k.0)))) }
}
/// Bit 8 k + i of eight words goes to byte i of qword k.
#[inline(always)]
pub(crate) fn tr(w: Z) -> Z {
    bit_t(byte_t(w))
}
/// tr of a word repeated in eight rows.
pub(crate) fn tr_const(w: u64) -> Z {
    tr(K8::splat(w).0)
}
/// Where m is set, a plus its partner; elsewhere, b plus its partner.
macro_rules! pair {
    ($a:expr, $b:expr, $m:expr, $swap:expr) => {{
        let m = $m;
        x2(_mm512_ternarylogic_epi64::<0xca>(m, $a, $b), $swap(_mm512_ternarylogic_epi64::<0xca>(m, $b, $a)))
    }};
}
/// The values on the grid, in 14 registers with holes; register 0 is the word.
#[inline(always)]
fn grid(w: Z) -> [Z; 14] {
    // SAFETY: the transmutes turn arrays of 64 bytes into registers.
    unsafe {
        const fn shuf(s: usize) -> [u8; 64] {
            let mut a = [0u8; 64];
            let mut i = 0;
            while i < 64 {
                a[i] = ((i ^ s) % 16) as u8;
                i += 1
            }
            a
        }
        let q = |a: [i64; 8]| core::mem::transmute::<[i64; 8], Z>(a);
        // Qword index (d3, d4, d5). d5 holds the points with d5 infinite in both halves, d4 those with d4 infinite.
        let d5 = x2(w, _mm512_shuffle_i64x2::<0x4e>(w, w));
        let d4 = x2(w, _mm512_shuffle_i64x2::<0xb1>(w, w));
        let g1 = _mm512_permutex2var_epi64(d5, q([0, 1, 2, 3, 8, 9, 12, 13]), d4);
        let d45 = x2(d5, _mm512_shuffle_i64x2::<0xb1>(d5, d5));
        let s8 = |x: Z| _mm512_shuffle_epi32::<0x4e>(x);
        let g2 = pair!(w, g1, q([-1, 0, -1, 0, -1, 0, -1, 0]), s8);
        let g3 = _mm512_mask_xor_epi64(d45, 0xfc, d45, s8(d45));
        let mut g = [w; 14];
        (g[1], g[2], g[3]) = (g1, g2, g3);
        let s1 = |x: Z| _mm512_shuffle_epi8(x, core::mem::transmute::<[u8; 64], __m512i>(const { shuf(1) }));
        let s2 = |x: Z| _mm512_shuffle_epi8(x, core::mem::transmute::<[u8; 64], __m512i>(const { shuf(2) }));
        let s4 = |x: Z| _mm512_shuffle_epi32::<0xb1>(x);
        for k in 0..2 {
            g[4 + k] = pair!(g[2 * k], g[2 * k + 1], _mm512_set1_epi64(0x00ff00ff00ff00ff), s1)
        }
        for k in 0..3 {
            g[6 + k] = pair!(g[2 * k], g[2 * k + 1], _mm512_set1_epi64(0x0000ffff0000ffff), s2)
        }
        for k in 0..4 {
            g[9 + k] = pair!(g[2 * k], g[2 * k + 1], _mm512_set1_epi64(0x00000000ffffffff), s4)
        }
        g[13] = x2(g[8], s4(g[8]));
        g
    }
}
/// The points of registers 13 and 3 move into holes of registers 5, 8 and 7, 11.
const MOVES: [(usize, usize); 4] = [(13, 5), (13, 8), (3, 7), (3, 11)];
const KEEP: [usize; TW] = [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12];
/// Where the products of a grid go: the moves of MOVES as byte permutations and masks, and map.
struct Plan {
    idx: [Z; 4],
    mask: [Z; 4],
    map: [u16; 729],
}
/// The plan, computed once.
fn plan() -> &'static Plan {
    static P: OnceLock<Plan> = OnceLock::new();
    P.get_or_init(|| {
        // reads[64 k + b]: the bit indices that byte b of register k adds up.
        let mut reads = vec![0u64; 64 * 14];
        for z in 0..64 {
            for (k, x) in grid(tr_const(1 << z)).iter().enumerate() {
                // SAFETY: a register is 64 plain bytes.
                let b: [u8; 64] = unsafe { core::mem::transmute(*x) };
                for i in 0..64 {
                    reads[64 * k + i] |= ((b[i] & 1) as u64) << z
                }
            }
        }
        let order: Vec<usize> = KEEP.iter().chain(&[3, 13]).flat_map(|&k| 64 * k..64 * k + 64).collect();
        let mut at: Vec<usize> = (0..729)
            .map(|p: usize| {
                let want = (0..64)
                    .filter(|z| {
                        (0..6).all(|k| {
                            let d = p / 3usize.pow(k) % 3;
                            d == 2 || d == z >> k & 1
                        })
                    })
                    .fold(0u64, |a, z| a | 1 << z);
                *order.iter().find(|&&i| reads[i] == want).unwrap()
            })
            .collect();
        let (mut idx, mut mask) = ([[0u8; 64]; 4], [[0u8; 64]; 4]);
        for (m, &(from, to)) in MOVES.iter().enumerate() {
            for hole in 0..64 {
                if at.contains(&(64 * to + hole)) {
                    continue;
                }
                let Some(p) = at.iter().position(|&i| i / 64 == from) else {
                    break;
                };
                (idx[m][hole], mask[m][hole]) = ((at[p] % 64) as u8, 0xff);
                at[p] = 64 * to + hole;
            }
        }
        let map = crate::outer::arr::from_fn(|p| {
            (64 * KEEP.iter().position(|&k| k == at[p] / 64).unwrap() + at[p] % 64) as u16
        });
        Plan {
            // SAFETY: the transmutes turn arrays of 64 bytes into registers; every bit pattern is a value of both.
            idx: idx.map(|a| unsafe { core::mem::transmute::<[u8; 64], __m512i>(a) }),
            mask: mask.map(|a| unsafe { core::mem::transmute::<[u8; 64], __m512i>(a) }),
            map,
        }
    })
}
/// map()[p] is the index, among the 64 TW sums of a lane, of grid point p = sum digit_k 3^k (digit 2 for infinity).
pub(crate) fn map() -> &'static [u16; 729] {
    &plan().map
}
/// The products of two grids, packed; first replaces the Boolean points.
///
/// # Safety
/// out is valid for writes at out.add(j * stride) for every j < TW, and nothing else reads or writes those places
/// during the call.
#[inline(always)]
unsafe fn products(g: &[Z; 14], h: &[Z; 14], first: Z, p: &Plan, out: *mut Z, stride: usize) {
    // SAFETY: the writes go to out.add(j * stride) for j < TW alone, as the caller's duty allows.
    unsafe {
        let mut t: [Z; 14] = crate::outer::arr::from_fn(|j| _mm512_and_si512(g[j], h[j]));
        t[0] = first;
        for (m, &(from, to)) in MOVES.iter().enumerate() {
            t[to] = _mm512_ternarylogic_epi64::<0xca>(
                p.mask[m],
                _mm512_permutexvar_epi8(p.idx[m], t[from]),
                t[to],
            )
        }
        for (j, &k) in KEEP.iter().enumerate() {
            *out.add(j * stride) = t[k]
        }
    }
}
/// Adds sum_k `wt[k]` (x) `t[k]` to acc; an even number of blocks.
///
/// # Safety
/// t is valid for reads of 2 (wt.len() / 2) Z values, the blocks that wt weighs in pairs (an odd last weight is not
/// used).
#[inline(always)]
pub(crate) unsafe fn add(t: *const Z, wt: &[Wt], sum: &mut Acc) {
    // SAFETY: part reads 2 (wt.len() / 2) values at t, as the caller's duty allows.
    unsafe {
        // At most 24 accumulators stay in registers.
        const H: usize = if NB > 24 { NB / 2 } else { NB };
        part::<0, H>(t, wt, sum);
        if NB > H {
            part::<{ NB - H }, H>(t, wt, sum)
        }
    }
}
/// add on the accumulators AT to AT + H - 1.
///
/// # Safety
/// As add's.
#[inline(always)]
unsafe fn part<const AT: usize, const H: usize>(t: *const Z, wt: &[Wt], sum: &mut Acc) {
    // SAFETY: the reads t.add(2 c) and t.add(2 c + 1) stay below 2 (wt.len() / 2), as the caller's duty allows.
    unsafe {
        let mut acc: [Z; H] = crate::outer::arr::from_fn(|v| sum[AT + v]);
        for c in 0..wt.len() / 2 {
            let (t0, t1, a0, a1) = (*t.add(2 * c), *t.add(2 * c + 1), &wt[2 * c], &wt[2 * c + 1]);
            for v in 0..H {
                acc[v] = _mm512_ternarylogic_epi64::<0x96>(
                    acc[v],
                    _mm512_gf2p8affine_epi64_epi8::<0>(t0, _mm512_set1_epi64(a0[AT + v] as i64)),
                    _mm512_gf2p8affine_epi64_epi8::<0>(t1, _mm512_set1_epi64(a1[AT + v] as i64)),
                );
            }
        }
        for v in 0..H {
            sum[AT + v] = acc[v]
        }
    }
}
/// Lane l of a lower layer: `acc[j]` gains register j < TW of products, weighted and summed over the blocks.
/// Two grids a block, in small tables meant for L1. The next step's grids are made between this step's sums.
pub(crate) fn lane(bs: &[Blk], wt: &[Wt], l: usize, rc: impl Fn(usize) -> Z, acc: &mut [Acc]) {
    const C: usize = TW;
    assert!(bs.len() == wt.len() && bs.len().is_multiple_of(2) && acc.len() == TW && l < 25);
    let (p, l1, l2) = (plan(), l / 5 * 5 + (l + 1) % 5, l / 5 * 5 + (l + 2) % 5);
    // SAFETY: t has room for 2 TW C registers; products writes at k / C % 2 * TW C + k % C + j C for j < TW, inside it,
    // and add reads the TW C registers of the step before. The prefetch reads nothing.
    unsafe {
        let mut t = [_mm512_setzero_si512(); 2 * TW * C];
        let tp = t.as_mut_ptr();
        let make = |k: usize| {
            if let Some(b) = bs.get(k) {
                if let Some(n) = bs.get(k + C) {
                    for i in [l, l1, l2] {
                        _mm_prefetch::<3>(&n[i] as *const Z as *const i8)
                    }
                }
                let (w1, w2) = (tr(b[l1]), tr(b[l2]));
                let mut s = _mm512_ternarylogic_epi64::<0xd2>(tr(b[l]), w1, w2);
                if l == 0 {
                    s = x2(s, rc(k))
                }
                products(&grid(w1), &grid(w2), s, p, tp.add(k / C % 2 * TW * C + k % C), C);
            }
        };
        for k in 0..C {
            make(k)
        }
        for (c, wt) in wt.chunks(C).enumerate() {
            for (j, a) in acc.iter_mut().enumerate() {
                add(tp.add(c % 2 * TW * C + j * C), wt, a);
                make(C * (c + 1) + j);
            }
        }
    }
}
/// The products of the grids of two words with the Boolean points left out (the top layer): the TW packed registers of
/// products (register 0 zero, the points of registers 3 and 13 moved as in MOVES) go to `out[0]`, `out[stride]`, ...
///
/// # Safety
/// out is valid for writes at out.add(j * stride) for every j < KEEP.len() (TW registers), and nothing else reads or
/// writes those places during the call.
#[inline(always)]
pub(crate) unsafe fn and_grids(g: &[Z; 14], h: &[Z; 14], out: *mut Z, stride: usize) {
    // SAFETY: the caller's duty is products'.
    unsafe { products(g, h, _mm512_setzero_si512(), plan(), out, stride) }
}
/// The grid of a word, after tr.
#[inline(always)]
pub(crate) fn grid_of(w: Z) -> [Z; 14] {
    grid(tr(w))
}
/// The 64 sums of an accumulator.
pub(crate) fn read(a: &Acc, out: &mut [E8]) {
    BitSum::finish(a, out)
}

/// What the six rounds on z leave: the point, and W and T of lanes 0..25 at it; lane 25 is the carried part, with W =
/// lam and T = C (linear, so zero at the points with an infinite digit).
pub(crate) struct ZOut {
    pub rz: Vec<E>,
    pub w: [E; 26],
    pub t: [E; 26],
}
/// Lanes are the SIMD dimension, in four groups of eight.
const NG: usize = 4;
/// Adds the coefficients c0, c2 and c3 of w t, from w at 0 and 1 and t at 0, 1 and infinity (a, b and c).
#[inline(always)]
fn sums(s: &mut [E8W; 3], w0: E8, w1: E8, a: E8, b: E8, c: E8) {
    let wd = w0 + w1;
    s[0] += w0.mul_wide(a);
    s[1] += w0.mul_wide(c) + wd.mul_wide(a + b + c);
    s[2] += wd.mul_wide(c);
}
/// The rounds on z of a lower layer. `acc[25 r + l]` holds the sums of lane l over range r of the rows; `w[64 l + z]` =
/// W_l(z).
pub(crate) fn z_rounds(
    acc: &[Vec<Acc>],
    w: &[E],
    lam: &[E],
    cz: &[E],
    tr: &mut Prover,
    claim: &mut E,
) -> ZOut {
    // t[768 v + map[p]]: point p of lanes 8 v to 8 v + 7; wt[64 v + z]: the weights of these lanes at z.
    let (map, nrg) = (map(), acc.len() / 25);
    let (mut t, mut wt) = (Buf::<E8>::pooled(NG * 64 * TW), Buf::<E8>::pooled(NG * 64));
    let (tp, wp) = (Shared(t.ptr()), Shared(wt.ptr()));
    // SAFETY: t and wt hold NG 64 TW and NG 64 values; job (v, j) writes the entries of lane group v and register j
    // alone, and no task reads them before the pass ends.
    (0..NG * (TW + 1)).into_par_iter().with_max_len(1).for_each(|job| unsafe {
        let (v, j) = (job % NG, job / NG);
        let zero = _mm512_setzero_si512();
        if j == TW {
            for z in 0..64 {
                *wp.at(64 * v + z) = E8::from_slice(&crate::outer::arr::from_fn::<E, 8, _>(|s| {
                    let l = 8 * v + s;
                    if l < 25 {
                        w[64 * l + z]
                    } else if l == 25 {
                        lam[z]
                    } else {
                        E::ZERO
                    }
                }))
            }
            return;
        }
        for q in 0..ED {
            // r[s][zb]: limb q of the sums 8 zb..8 zb + 8 of lane 8 v + s.
            let mut r = [[zero; 8]; 8];
            for s in 0..8.min(25 - 8 * v) {
                let mut a: [Z; 8] = crate::outer::arr::from_fn(|k| acc[8 * v + s][j][8 * q + k]);
                for g in 1..nrg {
                    for k in 0..8 {
                        a[k] = x2(a[k], acc[25 * g + 8 * v + s][j][8 * q + k])
                    }
                }
                r[s] = crate::outer::arr::map(t8x8(a), byte_t);
            }
            if v == NG - 1 && j == 0 {
                r[1] = crate::outer::arr::from_fn(|zb| {
                    K8::from_array(crate::outer::arr::from_fn(|i| cz[8 * zb + i].0[q])).0
                })
            }
            for zb in 0..8 {
                let c = t8x8(crate::outer::arr::from_fn(|s| r[s][zb]));
                for i in 0..8 {
                    (*tp.at(64 * (TW * v + j) + 8 * zb + i)).0[q] = K8(c[i])
                }
            }
        }
    });
    let zero3 = || [E8W::zero(); 3];
    let add3 = |a: [E8W; 3], b: [E8W; 3]| [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
    let mut s = team::map(2 * NG, |job| {
        // Each pass folds by the last challenge and sums the next round. Tables after k folds have 3^(6-k) and 2^(6-k)
        // entries a group.
        let (v, mut s) = (job % NG, zero3());
        for i in 16 * (job / NG)..16 * (job / NG + 1) {
            let p = |d: usize| t[64 * TW * v + map[3 * tri(i) + d] as usize];
            sums(&mut s, wt[64 * v + 2 * i], wt[64 * v + 2 * i + 1], p(0), p(1), p(2))
        }
        s
    })
    .into_iter()
    .fold(zero3(), add3);
    let (mut tn, mut wn) = (Buf::<E8>::pooled(NG * 243), Buf::<E8>::pooled(NG * 32));
    let mut rz = Vec::with_capacity(6);
    for k in 0..6 {
        let x = cubic(tr, claim, s[0].reduce().hsum(), s[1].reduce().hsum(), s[2].reduce().hsum());
        rz.push(x);
        let (x1, x2) = (E8::splat(x), E8::splat(x + x.sq()));
        let (nt, nw, from) =
            (3usize.pow(5 - k), 32usize >> k, if k == 0 { 64 * TW } else { 3usize.pow(6 - k) });
        let (tp, wp, ts, ws) = (Shared(tn.ptr()), Shared(wn.ptr()), &t, &wt);
        // The top digit of the new table splits the work; the points with that digit infinite enter no sum yet.
        let parts = if k < 5 { 3 } else { 1 };
        // SAFETY: job (v, d) writes the entries nt v + p of the new table for its third d of p alone, inside its NG nt
        // entries; the old tables are only read.
        let job = |job: usize| unsafe {
            let (v, d, mut s) = (job % NG, job / NG, zero3());
            for p in nt / parts * d..nt / parts * (d + 1) {
                let at = |e: usize| ts[from * v + if k == 0 { map[3 * p + e] as usize } else { 3 * p + e }];
                let (a, b, c) = (at(0), at(1), at(2));
                *tp.at(nt * v + p) = a + ((a + b).mul_wide(x1) + c.mul_wide(x2)).reduce();
            }
            if d == 2 {
                return s;
            }
            let n = nw.div_ceil(2);
            for p in n * d..(n * (d + 1)).min(nw) {
                let (a, b) = (ws[2 * (nw * v + p)], ws[2 * (nw * v + p) + 1]);
                *wp.at(nw * v + p) = a + (a + b) * x1
            }
            if k < 4 {
                for i in n / 2 * d..n / 2 * (d + 1) {
                    let (g, h) = (nt * v + 3 * tri(i), nw * v + 2 * i);
                    sums(&mut s, *wp.at(h), *wp.at(h + 1), *tp.at(g), *tp.at(g + 1), *tp.at(g + 2))
                }
            }
            s
        };
        s = if k < 2 {
            team::map(NG * parts, job).into_iter().fold(zero3(), add3)
        } else {
            (0..NG * parts).map(job).fold(zero3(), add3)
        };
        if k == 4 {
            for v in 0..NG {
                sums(&mut s, wn[2 * v], wn[2 * v + 1], tn[3 * v], tn[3 * v + 1], tn[3 * v + 2])
            }
        }
        core::mem::swap(&mut t, &mut tn);
        core::mem::swap(&mut wt, &mut wn);
    }
    ZOut {
        rz,
        w: crate::outer::arr::from_fn(|l| wt[l / 8].get(l % 8)),
        t: crate::outer::arr::from_fn(|l| t[l / 8].get(l % 8)),
    }
}

/// acc += a b, unreduced; at degree 3 the six products go straight into the accumulators.
#[inline(always)]
pub(crate) fn mac(acc: &mut E8W, a: &E8, b: &E8) {
    if ED != 3 {
        *acc += a.mul_wide(*b);
        return;
    }
    let ([a0, a1, a2], [b0, b1, b2]) = ([a.0[0], a.0[1], a.0[2 % ED]], [b.0[0], b.0[1], b.0[2 % ED]]);
    let (p0, p1) = (a0.mul_wide(b0), a1.mul_wide(b1));
    acc.0[2 % ED] = K8W::xor3(acc.0[2 % ED], (a0 + a2).mul_wide(b0 + b2), p0) + p1;
    let p12 = (a1 + a2).mul_wide(b1 + b2);
    acc.0[1] = K8W::xor3(acc.0[1], (a0 + a1).mul_wide(b0 + b1), p0) + p12;
    acc.0[0] = K8W::xor3(K8W::xor3(acc.0[0], p0, p1), a2.mul_wide(b2), p12);
}
/// The affine byte maps of fold_mats for one block.
pub(crate) type Mats = [[Z; ED]; 8];
/// The plane pass on the blocks of one chunk: block k is folded at r_z by the matrices `fm[k]`, and `acc[13 x + j]` gains
/// the product of lanes x + 1 and x + 2 at point j of the NP points, in the order that plane_grid reads.
pub(crate) fn plane_chunk(bs: &[Blk], fm: &[Mats], acc: &mut [E8W; 65]) {
    debug_assert_eq!(bs.len(), fm.len());
    let tr = tables().tr;
    let (mut s, mut xb) = ([E8::zero(); 65], [{ _mm512_setzero_si512() }; 25]);
    for (b, m) in bs.iter().zip(fm) {
        // SAFETY: xb and m are local arrays; fold_word reads the eight words of xb[l], and fence touches nothing.
        unsafe {
            for l in 0..25 {
                xb[l] = _mm512_permutexvar_epi8(tr, b[l])
            }
            fence(xb.as_mut_ptr());
            let m = *m;
            let fold = |l: usize| {
                E8(crate::outer::arr::map(fold_word(&xb[l], &m), |v| K8(_mm512_permutexvar_epi8(tr, v))))
            };
            let mut v0 = [E8::zero(); 5];
            for x in 0..5 {
                v0[x] = fold(x);
                for y in 1..5 {
                    s[13 * x + y - 1] = fold(x + 5 * y)
                }
            }
            fence(s.as_mut_ptr());
            for x in 0..5 {
                let o = &mut s[13 * x..13 * x + 13];
                let (a, v4) = (v0[x], o[3]);
                let (s01, s23, s02) = (a + o[0], o[1] + o[2], a + o[1]);
                (o[4], o[5], o[6], o[7], o[8]) = (s01, s23, s02, o[0] + o[2], s01 + s23);
                (o[9], o[10], o[11], o[12]) = (a + v4, s01 + v4, s02 + v4, s01 + s23 + v4);
            }
            fence(s.as_mut_ptr());
            for x in 0..5 {
                let (p, q) = (13 * ((x + 1) % 5), 13 * ((x + 2) % 5));
                for j in 0..13 {
                    mac(&mut acc[13 * x + j], &s[p + j], &s[q + j])
                }
            }
        }
    }
}
