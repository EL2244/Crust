//! The prover of Bottom (aggregate-inner-proof.md, section 1): a claim on the nibble level of the product
//! trees over the bits of words becomes one claim on the bits and one on the table of leaves.
//!
//! A nibble's value is the sum over the subsets S of its bits of the product of the bits of S times prod_(b
//! in S) (1 + lf_b), so claim + 1 is a sum over S and positions of D_S(p) M_S(p), with M_S the sum over rows
//! of the monomial of S. The plain rounds of step 1 bind S's coordinates and then the positions. Layers A and
//! B of step 4 bind the point of the bits, taking their first variables on bits, and step 5 sends the four
//! values x_b.
//!
//! Four words form a quad, whose bits for a group of eight rows fill four vectors, one for each bit plane.
use crate::boolean::field::E;
use crate::boolean::field::batch_inv;
use crate::boolean::field::eq_table;
use crate::boolean::simd::*;
use crate::boolean::transcript::Challenger;
use crate::boolean::transcript::Prover;
use crate::lattice::claims::ABSENT;
use crate::lattice::claims::BitClaim;
use crate::lattice::claims::Bits;
use crate::lattice::claims::NibClaim;
pub use crate::lattice::claims::TableClaim;
use crate::lattice::pool;
#[cfg(feature = "wide")]
use crate::lattice::products::Acc as Acc8;
use crate::lattice::products::ED;
#[cfg(feature = "wide")]
use crate::lattice::products::prod2;
use rayon::prelude::*;

mod grid;
mod layer;
mod scratch;
use grid::*;
use layer::prove_layer;
use scratch::Scratch;

/// The byte planes of E.
const PL: usize = 8 * ED;
/// The byte planes that contract keeps in registers at a time.
const PH: usize = if ED == 3 { 24 } else { 16 };

/// The variables of layers A and B that are taken on bits. The proof does not depend on them.
const ON_BITS_A: usize = 3;
const ON_BITS_B: usize = 5;
/// a and b, lane by lane.
#[inline(always)]
fn and(a: V, b: V) -> V {
    _mm512_and_si512(a, b)
}
/// a + b + c.
#[inline(always)]
fn e8x(a: E8, b: E8, c: E8) -> E8 {
    E8(crate::boolean::arr::from_fn(|l| xor3(a.0[l], b.0[l], c.0[l])))
}
/// Values in vectors of eight.
fn e8s(t: &[E]) -> Vec<E8> {
    t.chunks(8).map(E8::from_slice).collect()
}
/// eq_table(p), with eight entries to a product.
fn eq_wide(p: &[E]) -> Vec<E> {
    if p.len() < 6 {
        return eq_table(p);
    }
    let (h, mut o) = (p.len() / 2 + 1, vec![E::ZERO; 1 << p.len()]);
    let (lo, hi) = (e8s(&eq_wide(&p[..h])), eq_wide(&p[h..]));
    for (i, o) in o.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        o.copy_from_slice(&lo[i % lo.len()].mul(E8::splat(hi[i / lo.len()])).to_array())
    }
    o
}
/// acc += a b + c d, unreduced.
#[cfg(not(feature = "wide"))]
#[inline(always)]
fn prod2(acc: &mut Acc8, a: E8, b: E8, c: E8, d: E8) {
    let k = |a: E8| {
        let a = a.0;
        [a[0], a[1], a[2], xor(a[0], a[1]), xor(a[0], a[2]), xor(a[1], a[2])]
    };
    let (a, b, c, d) = (k(a), k(b), k(c), k(d));
    for i in 0..6 {
        acc.0[2 * i] = xor3(
            acc.0[2 * i],
            _mm512_clmulepi64_epi128::<0>(a[i], b[i]),
            _mm512_clmulepi64_epi128::<0>(c[i], d[i]),
        );
        acc.0[2 * i + 1] = xor3(
            acc.0[2 * i + 1],
            _mm512_clmulepi64_epi128::<0x11>(a[i], b[i]),
            _mm512_clmulepi64_epi128::<0x11>(c[i], d[i]),
        );
    }
}
/// Cuts 0..n into at most 4,096 runs of about per items and sums f over them on the pool.
fn par_sum<const N: usize>(
    n: usize,
    per: usize,
    f: impl Fn(core::ops::Range<usize>) -> [E; N] + Sync,
) -> [E; N] {
    let per = per.max(n.div_ceil(4096)).max(1);
    pool::map(n.div_ceil(per), true, |c| f(c * per..n.min(c * per + per)))
        .iter()
        .fold([E::ZERO; N], |a, b| crate::boolean::arr::from_fn(|i| a[i] + b[i]))
}
/// The matrices of one vector of E, one for each limb.
type Mat = [V; ED];
/// The matrices of x -> sum_b x_b w[b] for the bytes x, one byte plane of w's limbs each, eight to a vector.
#[inline(always)]
fn mats(w: E8) -> Mat {
    let rev = _mm512_broadcast_i32x4(_mm_set_epi8(8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7));
    crate::boolean::arr::map(w.0, |l| _mm512_shuffle_epi8(transpose_bits(transpose_bytes(l)), rev))
}
/// acc, PL byte planes over 64 positions, += the sum over k < n of m[ix(k)] applied to f(k).
///
/// # Safety
/// ix(k) is below m.len() for every k < n.
#[inline(always)]
unsafe fn contract(
    n: usize,
    m: &[Mat],
    ix: impl Fn(usize) -> usize,
    acc: &mut [V; PL],
    f: impl Fn(usize) -> V,
) {
    // SAFETY: each read lies in m[ix(k)], as the caller promises, and acc is written through one reference
    // alone.
    unsafe {
        for h in (0..PL).step_by(PH) {
            let acc = &mut *(acc.as_mut_ptr().add(h) as *mut [V; PH]);
            let (mut a, p) = (*acc, (m.as_ptr() as *const u64).add(h));
            for k in (0..n & !1).step_by(2) {
                let (x, y, p, r) = (f(k), f(k + 1), p.add(PL * ix(k)), p.add(PL * ix(k + 1)));
                for q in 0..PH {
                    a[q] = xor3(a[q], affine(x, *p.add(q)), affine(y, *r.add(q)));
                }
            }
            if n & 1 == 1 {
                let (x, p) = (f(n - 1), p.add(PL * ix(n - 1)));
                for q in 0..PH {
                    a[q] = xor(a[q], affine(x, *p.add(q)));
                }
            }
            *acc = a;
        }
    }
}
/// The four bit planes of the leaves of the nibbles 8 v..8 v + 8: plane b holds leaf b of each nibble.
#[inline(always)]
pub(super) fn load_g(g: &[E], v: usize) -> [E8; 4] {
    // SAFETY: the assertion keeps the 32 values from 32 v on inside g.
    unsafe {
        assert!(32 * v + 32 <= g.len());
        let p = g.as_ptr().add(32 * v) as *const u64;
        let t = |o: usize| transpose8x8_q(crate::boolean::arr::from_fn(|t| load(p.add(4 * ED * t + o))));
        const O: usize = 4 * ED - 8;
        let (a, b) = (t(0), t(O));
        crate::boolean::arr::from_fn(|k| {
            E8(crate::boolean::arr::from_fn(|l| {
                let i = ED * k + l;
                if i < 8 { a[i] } else { b[i - O] }
            }))
        })
    }
}

/// The shape of a table: n row bits, w word bits, and m = n - 3 + w - 2 bits of the outer index.
#[derive(Copy, Clone)]
struct Dims {
    n: usize,
    w: usize,
    m: usize,
}
impl Dims {
    fn new(n: usize, w: usize) -> Dims {
        assert!(n >= 3 && w >= 2);
        Dims { n, w, m: n - 3 + w - 2 }
    }
    /// Step 3's point p: row[3..] || word[2..] || nib || word[0..2] || row[0..3].
    fn point(&self, row: &[E], word: &[E], nib: &[E]) -> Vec<E> {
        [&row[3..], &word[2..], nib, &word[..2], &row[..3]].concat()
    }
    /// Step 6's bit claim from the bound point p and nu.
    fn claim(&self, p: &[E], nu: &[E], value: E) -> BitClaim {
        let (m, g) = (self.m, self.n - 3);
        BitClaim {
            row: [&p[m + 6..], &p[..g]].concat(),
            word: [&p[m + 4..m + 6], &p[g..m]].concat(),
            bit: [nu, &p[m..m + 4]].concat(),
            value,
        }
    }
}
/// An affine form in the planes of a nibble: planes 0 to 3 are its bits, 4 is x0 x1 and 5 is x2 x3.
struct Form {
    /// The constant.
    c: E,
    /// The terms, as (plane, coefficient).
    t: Vec<(usize, E)>,
}
/// The summand sum_h w_h L_h R_h of a layer of step 4.
struct Layer {
    /// The terms (w_h, L_h, R_h).
    h: Vec<(E, Form, Form)>,
    /// The planes that the forms read.
    planes: usize,
}
impl Layer {
    /// Layer A, from the challenges rs of the table's rounds.
    fn a(r: &[E]) -> Layer {
        let f = |i: usize| {
            let (a, b, c, d) = (E::ONE + r[i], r[i], E::ONE + r[i + 1], r[i + 1]);
            Form { c: a * c, t: vec![(i, b * c), (i + 1, a * d), (4 + i / 2, b * d)] }
        };
        Layer { h: vec![(E::ONE, f(0), f(2))], planes: 6 }
    }
    /// Layer B, from rs and the challenge mu that ends layer A.
    fn b(r: &[E], mu: E) -> Layer {
        let f = |i: usize| Form { c: E::ONE + r[i], t: vec![(i, r[i])] };
        Layer { h: vec![(E::ONE + mu, f(0), f(1)), (mu, f(2), f(3))], planes: 4 }
    }
    /// The summand's value where every bit is zero, as on an absent block.
    fn kappa(&self) -> E {
        self.h.iter().map(|(w, l, r)| *w * l.c * r.c).sum()
    }
}
/// The claim after a round with the factor eq(rho, .) taken out: the round's polynomial is t0 + (d + ti) X +
/// ti X^2 with claim = t0 + rho d, so that claim + rho d is t0, and the result is its value at r.
fn next(claim: E, rho: E, d: E, ti: E, r: E) -> E {
    claim + rho * d + r * (d + ti + r * ti)
}
/// The grid index of the Boolean point u: its bits as base-3 digits.
#[inline]
fn ternary(u: usize) -> usize {
    (0..12).rev().fold(0, |a, k| 3 * a + ((u >> k) & 1))
}
/// Runs rho.len() rounds with eq(rho, .) taken out, from the values on the grid {0, 1, inf}^k, where digit j
/// is variable j and 2 stands for infinity.
fn grid_rounds(tr: &mut Prover, mut g: Vec<E>, rho: &[E], claim: &mut E, out: &mut Vec<E>) {
    for j in 0..rho.len() {
        let e = eq_table(&rho[j + 1..]);
        let t: [E; 3] = crate::boolean::arr::from_fn(|d| {
            e.iter().enumerate().map(|(x, e)| *e * g[d + 3 * ternary(x)]).sum()
        });
        debug_assert!(*claim == t[0] + rho[j] * (t[0] + t[1]) || !crate::honest());
        tr.write_all(&[t[0] + t[1], t[2]]);
        let r = tr.challenge();
        *claim = next(*claim, rho[j], t[0] + t[1], t[2], r);
        out.push(r);
        g = bind(&g, r)
    }
}
/// The grid with its first variable bound to r.
fn bind(g: &[E], r: E) -> Vec<E> {
    let s = r * (r + E::ONE);
    g.chunks(3).map(|c| c[0] + r * (c[0] + c[1]) + s * c[2]).collect()
}
/// The all-ones grid point, which follows from the claim.
fn all_ones(g: &mut [E], rho: &[E], claim: E) {
    let e = eq_table(rho);
    let top = e.len() - 1;
    g[ternary(top)] = (claim + (0..top).map(|u| e[u] * g[ternary(u)]).sum()) * e[top].inv();
}
/// The Boolean points whose sum is the value at grid point u of a multilinear function.
fn cube(mut u: usize, k: usize) -> Vec<usize> {
    let mut s = vec![0];
    for j in 0..k {
        match u % 3 {
            0 => {}
            1 => s.iter_mut().for_each(|x| *x |= 1 << j),
            _ => s = s.iter().flat_map(|x| [*x, *x | 1 << j]).collect(),
        }
        u /= 3;
    }
    s
}

/// The claim after a plain round: c0 + r (claim + c2 + r c2).
fn plain(claim: E, c0: E, c2: E, r: E) -> E {
    c0 + r * (claim + c2 + r * c2)
}
/// grid_rounds with no eq factor, for k variables. The all-ones point is filled in from the claim.
fn plain_rounds(tr: &mut Prover, mut g: Vec<E>, k: usize, claim: &mut E, out: &mut Vec<E>) {
    let top = (1 << k) - 1;
    g[ternary(top)] = *claim + (0..top).map(|u| g[ternary(u)]).sum();
    for j in 0..k {
        let c = [0, 2].map(|d| (0..1 << (k - 1 - j)).map(|x| g[d + 3 * ternary(x)]).sum());
        tr.write_all(&c);
        let r = tr.challenge();
        *claim = plain(*claim, c[0], c[1], r);
        out.push(r);
        g = bind(&g, r)
    }
}
/// x0 + c0 x1 + c1 x2 + c2 x3.
#[inline(always)]
fn dot3(x: [E8; 4], c: &[E8; 3]) -> E8 {
    let mut a = Acc8::new();
    a.add_prod(x[1], c[0]);
    prod2(&mut a, x[2], c[1], x[3], c[2]);
    x[0].add(a.reduce())
}
/// The value at (r0, r1) of the bilinear function with values x, where c = (r0, r1, r0 r1).
#[inline(always)]
fn fold4(x: &[E8], c: &[E8; 3]) -> E8 {
    let s = x[0].add(x[1]);
    dot3([x[0], s, x[0].add(x[2]), e8x(s, x[2], x[3])], c)
}
/// (r0, r1, r0 r1) for the last two challenges.
fn coef(r: &[E]) -> [E8; 3] {
    let (a, b) = (r[r.len() - 2], r[r.len() - 1]);
    crate::boolean::arr::map([a, b, a * b], E8::splat)
}
/// Adds the products of two pairs of bilinear functions at the grid points other than (1, 1).
#[inline(always)]
fn grid2(acc: &mut [Acc8], l: &[[E8; 4]; 2], r: &[[E8; 4]; 2]) {
    let e = |x: &[E8; 4], i: usize| match i {
        0 => x[0],
        1 => x[1],
        2 => x[0].add(x[1]),
        3 => x[2],
        4 => x[2].add(x[3]),
        5 => x[0].add(x[2]),
        6 => x[1].add(x[3]),
        _ => e8x(x[0], x[1], x[2]).add(x[3]),
    };
    macro_rules! at { ($($i:literal)*) => { $(prod2(&mut acc[$i], e(&l[0], $i), e(&r[0], $i), e(&l[1], $i), e(&r[1], $i));)* } }
    at!(0 1 2 3 4 5 6 7);
}
/// The sums at the nine grid points, with zero at (1, 1), which the claim gives.
fn grid2_out(acc: &[Acc8; 8]) -> [E; 9] {
    crate::boolean::arr::from_fn(|i| if i == 4 { E::ZERO } else { acc[i - (i > 4) as usize].reduce().hsum() })
}
/// Sums f over the items, in parallel, into grid values. f may write the item it is given.
fn grid_sum<T: Sync + Copy>(
    x: &mut [T],
    per: usize,
    f: impl Fn(usize, &mut T) -> ([E8; 4], [E8; 4]) + Sync,
) -> Vec<E> {
    // The length is taken before the pointer, so that no task reads x: a shared borrow of the whole slice
    // would be invalidated by the tasks' writes through p.
    let n = x.len();
    let p = SyncPtr(x.as_mut_ptr());
    par_sum(n.div_ceil(2), per, |rg| {
        let mut acc = [Acc8::new(); 8];
        for v in rg.map(|v| 2 * v) {
            // SAFETY: each item is given to one task alone, and lies in x.
            let a = f(v, unsafe { &mut *p.get().add(v) });
            let b = if v + 1 < n {
                // SAFETY: as for item v.
                f(v + 1, unsafe { &mut *p.get().add(v + 1) })
            } else {
                ([E8::zero(); 4], a.1)
            };
            grid2(&mut acc, &[a.0, b.0], &[a.1, b.1]);
        }
        grid2_out(&acc)
    })
    .to_vec()
}

/// Builds the transposed matrix and the monomial sums M_S(p) = sum_i eq(row, i) prod_(b in S) x_b, with M_0 =
/// 0, eight rows of dm a run. Then it sums first(v, row of dm) over the quads of each run into grid values.
/// An empty dm keeps no sums.
fn transpose_and_sum(
    bits: &Bits,
    d: &Dims,
    row: &[E],
    (quads, copies): (&[&[usize]], Copies),
    dm: &mut [[E8; 16]],
    first: impl Fn(usize, &mut [E8; 16]) -> ([E8; 4], [E8; 4]) + Sync,
) -> (Tr, Vec<E>) {
    // SAFETY: a run's entries of data, staged and dm belong to its task alone, and each index lies inside the
    // buffers sized here from the runs, the row groups and the words.
    unsafe {
        let (ng, mut run) = (1usize << (d.n - 3), vec![ABSENT; 1 << (d.w - 2)]);
        for (i, qs) in quads.iter().enumerate() {
            qs.iter().for_each(|q| run[*q] = i as u32)
        }
        let mut t = Tr {
            staged: Scratch::new(if ng >= 8 { quads.len() * ng / 8 } else { 0 }),
            copies,
            data: Scratch::new(quads.len() * ng + 1),
            lo: d.n - 3,
            run,
        };
        // A run stages its row groups eight at a time, so fewer than eight would reach into the next run's.
        assert!(t.staged.is_empty() || ng % 8 == 0, "whole eights of row groups are staged");
        *t.data.last_mut().unwrap() = [zero(); 4];
        let (tp, dp) = (SyncPtr(t.data.as_mut_ptr()), SyncPtr(dm.as_mut_ptr()));
        let (keep, sp) = (!dm.is_empty(), (!t.staged.is_empty()).then(|| SyncPtr(t.staged.as_mut_ptr())));
        let (el, hi) = (E8::from_slice(&eq_table(&row[..3])), eq_table(&row[3..]));
        let mut tab = Scratch::<Mat>::new(ng);
        let mp = SyncPtr(tab.as_mut_ptr());
        pool::run(ng.div_ceil(64), true, &|c| {
            for i in 64 * c..ng.min(64 * c + 64) {
                *mp.get().add(i) = mats(el.mul(E8::splat(hi[i])));
            }
        });
        let ld = |f: &dyn Fn(usize) -> usize| {
            let a: [u8; 64] = crate::boolean::arr::from_fn(|i| f(i) as u8);
            _mm512_loadu_si512(a.as_ptr() as *const _)
        };
        let (p0, p1, p2) = (
            ld(&|i| (7 - (i & 7)) * 8 + (i >> 3)),
            ld(&|i| (i >> 4 & 1) * 64 + (i & 15) * 4 + (i >> 5)),
            ld(&|i| (i >> 4 & 1) * 64 + (i & 15) * 4 + (i >> 5) + 2),
        );
        let g = par_sum(quads.len(), quads.len() / (4 * pool::threads()), |rg| {
            let (mut st, mut acc, mut grid) =
                (Scratch::<V>::new(6 * 64), Scratch::<[V; PL]>::new(16), [Acc8::new(); 8]);
            let mut tmp = Scratch::<[E8; 16]>::new(8);
            for i in rg {
                let (q, o0, out) = (
                    quads[i][0],
                    i * ng,
                    core::slice::from_raw_parts_mut(
                        if keep { dp.get().add(8 * i) } else { tmp.as_mut_ptr() },
                        8,
                    ),
                );
                acc.fill([zero(); PL]);
                let col: [_; 4] = crate::boolean::arr::from_fn(|j| bits.word(4 * q + j));
                for g0 in (0..ng).step_by(64) {
                    let n = 64.min(ng - g0);
                    for i in 0..n {
                        let z: [V; 4] = crate::boolean::arr::from_fn(|j| {
                            col[j].map_or(zero(), |c| {
                                transpose_bits_rev(_mm512_permutexvar_epi8(
                                    p0,
                                    load(c.as_ptr().add(8 * (g0 + i))),
                                ))
                            })
                        });
                        let (a, b, c, e) = (
                            _mm512_permutex2var_epi8(z[0], p1, z[1]),
                            _mm512_permutex2var_epi8(z[2], p1, z[3]),
                            _mm512_permutex2var_epi8(z[0], p2, z[1]),
                            _mm512_permutex2var_epi8(z[2], p2, z[3]),
                        );
                        let x = [
                            _mm512_shuffle_i64x2::<0x44>(a, b),
                            _mm512_shuffle_i64x2::<0xee>(a, b),
                            _mm512_shuffle_i64x2::<0x44>(c, e),
                            _mm512_shuffle_i64x2::<0xee>(c, e),
                        ];
                        *tp.get().add(o0 + g0 + i) = x;
                        let s = st.as_mut_ptr().add(i);
                        *s = x[0];
                        *s.add(64) = x[1];
                        *s.add(128) = and(x[0], x[1]);
                        *s.add(192) = x[2];
                        *s.add(256) = x[3];
                        *s.add(320) = and(x[2], x[3]);
                    }
                    if let Some(sp) = sp {
                        for o in (o0 + g0..o0 + g0 + n).step_by(8) {
                            across(|u| &*tp.get().add(o + u), &mut *sp.get().add(o / 8))
                        }
                    }
                    for s in 1..16usize {
                        let (a, b) = (s & 3, s >> 2);
                        let (a, b) = (if a > 0 { a - 1 } else { b + 2 }, if b > 0 { b + 2 } else { a - 1 });
                        let (a, b) = (st.as_ptr().add(64 * a), st.as_ptr().add(64 * b));
                        contract(n, &tab, |i| g0 + i, &mut acc[s], |i| and(*a.add(i), *b.add(i)));
                    }
                }
                for s in 0..16 {
                    for (o, v) in out.iter_mut().zip(planes_to_e8(&acc[s])) {
                        o[s] = v;
                    }
                }
                for (q, k) in quads[i].iter().flat_map(|q| (0..8).step_by(2).map(move |k| (q, k))) {
                    let (a, b) = (first(8 * q + k, &mut out[k]), first(8 * q + k + 1, &mut out[k + 1]));
                    grid2(&mut grid, &[a.0, b.0], &[a.1, b.1]);
                }
            }
            grid2_out(&grid)
        });
        (t, g.to_vec())
    }
}

/// Bottom: from a claim on the nibble level of the trees over the words of bits, whose leaves are g, to a
/// claim on the bits and one on the table of leaves.
pub fn prove_table(tr: &mut Prover, bits: &Bits, g: &[E], c: &NibClaim) -> (BitClaim, TableClaim) {
    // The kernels index the grid built here without bounds checks, so what they rely on is checked here. The
    // outer indices are u32 below 2^m, m = log_rows - 3 + log_words - 2, which needs log_rows + log_words <=
    // 37.
    assert!(
        bits.log_rows < 58
            && bits.log_words < 58
            && bits.log_rows + bits.log_words <= 37
            && bits.map.len() == 1 << bits.log_words
            && g.len() == 64 << bits.log_words
            && c.row.len() == bits.log_rows
            && c.word.len() == bits.log_words
            && c.nib.len() == 4,
        "prove_table: bits, g and c of one table (2^log_words words of 2^log_rows rows, 64 leaves a word, a claim of those dimensions)"
    );
    tr.draw_map();
    let d = Dims::new(bits.log_rows, bits.log_words);
    // The present quads with their copies side by side, each one's place in that order, and the runs of
    // copies.
    let copies = copies_of(bits.map);
    let mut quads: Vec<usize> =
        (0..1 << (d.w - 2)).filter(|q| bits.map[4 * q..4 * q + 4].iter().any(|j| *j != ABSENT)).collect();
    assert!(!quads.is_empty());
    quads.sort_by_key(|q| copies[0][*q]);
    let mut place = vec![ABSENT; copies[0].len()];
    (0..).zip(&quads).for_each(|(i, q)| place[*q] = i);
    let runs: Vec<&[usize]> = quads.chunk_by(|a, b| copies[0][*a] == copies[0][*b]).collect();
    let ng = 1usize << (d.n - 3);
    // With few rows, summing again is cheaper than keeping the sums.
    let few = ng <= 16;
    let mut dm = Scratch::<[E8; 16]>::new(if few { 0 } else { 8 * runs.len() });
    let (el, ev) = (E8::from_slice(&eq_table(&c.nib[..3])), eq_wide(&[&c.nib[3..], &c.word[..]].concat()));
    // Step 1: the sum over S and p of eq(p) D_S(p) M_S(p) is value + 1, first over S, then over p.
    let (mut claim, mut rs) = (c.value + E::ONE, vec![]);
    let (t, g01) = transpose_and_sum(bits, &d, &c.row, (&runs, copies), &mut dm, |v, x| {
        let d = crate::boolean::arr::map(load_g(g, v), |g| g.add(E8::splat(E::ONE)));
        let e = el.mul(E8::splat(ev[v]));
        let e0 = e.mul(d[0]);
        let (l, hi) = ([e, e0, e.mul(d[1]), e0.mul(d[1])], [d[2], d[3], d[2].mul(d[3])]);
        (l, crate::boolean::arr::from_fn(|s| dot3([x[s], x[4 + s], x[8 + s], x[12 + s]], &hi)))
    });
    plain_rounds(tr, g01, 2, &mut claim, &mut rs);
    let co = coef(&rs);
    let mut d8 = Scratch::<[[E8; 4]; 2]>::new(8 * quads.len());
    let one = E8::splat(E::ONE);
    let (w, hi, dp) = (
        E8::from_slice(&eq_table(&c.row[..3])),
        eq_table(&c.row[3..if few { d.n } else { 3 }]),
        SyncPtr(d8.as_mut_ptr()),
    );
    let tab: Vec<Vec<Mat>> =
        eq_table(&rs).iter().map(|s| hi.iter().map(|h| mats(w.mul(E8::splat(*s * *h)))).collect()).collect();
    // SAFETY: place maps the present quads one to one onto the eights of d8, and a quad lies in one run, so
    // each task writes its own eights.
    let g23 = par_sum(runs.len(), runs.len() / (4 * pool::threads()), |rg| unsafe {
        let mut grid = [Acc8::new(); 8];
        for i in rg {
            let mut y = [[E8::zero(); 4]; 8];
            if few {
                let mut st = [[splat(!0); 16]; 8];
                for (k, x) in t.data[i * ng..][..ng].iter().enumerate() {
                    (st[1][k], st[2][k], st[3][k], st[5][k], st[6][k], st[7][k]) =
                        (x[0], x[1], and(x[0], x[1]), x[2], x[3], and(x[2], x[3]));
                }
                for b in 0..4 {
                    let mut acc = [zero(); PL];
                    for a in (b == 0) as usize..4 {
                        contract(
                            ng,
                            &tab[a],
                            |k| k,
                            &mut acc,
                            |k| and(*st[a].get_unchecked(k), *st[4 + b].get_unchecked(k)),
                        );
                    }
                    for (o, v) in y.iter_mut().zip(planes_to_e8(&acc)) {
                        o[b] = v;
                    }
                }
            } else {
                for (o, x) in y.iter_mut().zip(&dm[8 * i..]) {
                    *o = crate::boolean::arr::from_fn(|s| fold4(&x[4 * s..], &co))
                }
            }
            for q in runs[i] {
                let out = core::slice::from_raw_parts_mut(dp.get().add(8 * place[*q] as usize), 8);
                for (k, o) in out.iter_mut().enumerate() {
                    let v = 8 * q + k;
                    let g = load_g(g, v);
                    let (d2, d3) = (g[2].add(one), g[3].add(one));
                    let e =
                        el.mul(E8::splat(ev[v])).mul(g[0].mul(co[0]).add(one).mul(g[1].mul(co[1]).add(one)));
                    let e2 = e.mul(d2);
                    *o = [[e, e2, e.mul(d3), e2.mul(d3)], y[k]];
                }
                for o in out.chunks(2) {
                    grid2(&mut grid, &[o[0][0], o[1][0]], &[o[0][1], o[1][1]]);
                }
            }
        }
        grid2_out(&grid)
    })
    .to_vec();
    drop(dm);
    plain_rounds(tr, g23, 2, &mut claim, &mut rs);
    let co = coef(&rs);
    // Absent nibbles keep only S = 0, and their table side is prod_b (1 + rs_b g), which is 1 where g is 0
    // and e0 where g is 1.
    let (mut n, mut rv, e0) = (ev.len() / 4, vec![], rs.iter().map(|r| E::ONE + *r).product::<E>());
    let (mut x, mut y) = (Scratch::<[[E8; 4]; 2]>::new(n), Scratch::<[[E8; 4]; 2]>::new(n / 2));
    let mut gr = grid_sum(&mut x, 4, |v, x| {
        let q = place[v / 2];
        *x = if q == ABSENT {
            [
                crate::boolean::arr::from_fn(|k| {
                    let (leaves, e) = (&g[32 * (4 * v + k)..][..32], ev[4 * v + k]);
                    for (leaf, side) in [(E::ZERO, E::ONE), (E::ONE, e0)] {
                        if leaves.iter().all(|x| *x == leaf) {
                            return el.mul(E8::splat(e * side));
                        }
                    }
                    let gg = load_g(g, 4 * v + k);
                    let mut t = el.mul(E8::splat(e));
                    for b in 0..4 {
                        t = t.mul(gg[b].mul(E8::splat(rs[b])).add(one))
                    }
                    t
                }),
                [E8::zero(); 4],
            ]
        } else {
            let s = &d8[8 * q as usize + 4 * (v & 1)..];
            crate::boolean::arr::map([0, 1], |o| crate::boolean::arr::from_fn(|k| fold4(&s[k][o], &co)))
        };
        (x[0], x[1])
    });
    drop(d8);
    let (mut a, mut b): (Vec<E>, Vec<E>) = loop {
        plain_rounds(tr, gr, 2, &mut claim, &mut rv);
        let co = coef(&rv);
        if n < 4 {
            let f = |s: usize| {
                let v: Vec<_> = x[..n].iter().map(|x| fold4(&x[s], &co).to_array()).collect();
                (0..8 * n).map(|i| v[i % n][i / n]).collect()
            };
            break (f(0), f(1));
        }
        n /= 4;
        gr = grid_sum(&mut y[..n], 4, |v, y| {
            *y = crate::boolean::arr::map([0, 1], |s| {
                crate::boolean::arr::from_fn(|k| fold4(&x[4 * v + k][s], &co))
            });
            (y[0], y[1])
        });
        core::mem::swap(&mut x, &mut y);
    };
    while a.len() > 1 {
        let pr = || a.chunks(2).zip(b.chunks(2));
        let g = vec![
            pr().map(|(a, b)| a[0] * b[0]).sum(),
            E::ZERO,
            pr().map(|(a, b)| (a[0] + a[1]) * (b[0] + b[1])).sum(),
        ];
        plain_rounds(tr, g, 1, &mut claim, &mut rv);
        let r = *rv.last().unwrap();
        let f = |a: &[E]| -> Vec<E> { a.chunks(2).map(|x| x[0] + r * (x[0] + x[1])).collect() };
        (a, b) = (f(&a), f(&b));
    }
    let mut nib = rv.split_off(d.w + 1);
    debug_assert!(claim == a[0] * b[0] || !crate::honest());
    tr.write_whole(&[a[0]]);
    tr.write(b[0]);
    nib.push(rv[0]);
    // Step 6's table claim. Steps 3 to 5 follow, with layers A and B.
    let table = TableClaim {
        rs: rs.clone(),
        tau: [&c.nib[..], &c.word[..]].concat(),
        r: [&nib[..], &rv[1..]].concat(),
        value: a[0],
    };
    let la = Layer::a(&rs);
    let (p, v) = prove_layer(
        tr,
        &t,
        &d,
        &la,
        &d.point(&c.row, &rv[1..], &nib),
        b[0] + la.kappa(),
        ON_BITS_A.min(d.m),
        2,
    );
    tr.write_all(&v);
    let mu = tr.challenge();
    let (p, v) =
        prove_layer(tr, &t, &d, &Layer::b(&rs, mu), &p, v[0] + mu * (v[0] + v[1]), ON_BITS_B.min(d.m), 1);
    let mut ri = rs.clone();
    batch_inv(&mut ri);
    // Step 5: the values x_b from layer B's.
    let x: Vec<E> = (0..4).map(|b| (v[b] + E::ONE + rs[b]) * ri[b]).collect();
    tr.write_all(&x);
    let nu = tr.challenges(2);
    (d.claim(&p, &nu, eq_table(&nu).iter().zip(&x).map(|(e, x)| *e * *x).sum()), table)
}
