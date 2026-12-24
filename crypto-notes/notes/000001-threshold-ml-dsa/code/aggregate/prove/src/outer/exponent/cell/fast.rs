//! The prover of round R3 of aggregate-inner-proof.md section 6 for 16 slots a cell and at least 32 cells. It
//! keeps only the blocks of eight cells and the slots that are in use. Blocks with equal bases form runs, and
//! whatever depends on the bases alone is computed once a run, so that a leaf, or a product or a fold of
//! leaves, is a sum of those values under the masks of a limb's bits. The first rounds of the leaf step and
//! of the limb step come from Gram tables, and those of the twist from one column a run.
use super::ARITY;
use super::CLS;
use super::CSLOTS;
use super::CellOut;
use super::KB;
use super::KCOL;
use super::MASK;
use super::NONE;
use super::Wire;
use super::sumcheck::Tr;
use super::sumcheck::rows;
use super::sumcheck::send_gruen;
use super::sumcheck::send_plain;
use crate::outer::bit_claim::map_eq;
use crate::outer::bit_claim::sqrt_fast;
use crate::outer::bit_linear::BitSum;
use crate::outer::bit_linear::LinMap;
use crate::outer::bit_linear::bit_t_rev;
use crate::outer::bit_linear::byte_t;
use crate::outer::exponent_sums::Sum;
use crate::outer::exponent_sums::T4;
use crate::outer::exponent_sums::Tensor;
use crate::outer::exponent_sums::eq_rows;
use crate::outer::exponent_sums::eval;
use crate::outer::exponent_sums::hsum4;
use crate::outer::exponent_sums::inv_all;
use crate::outer::exponent_sums::lerp;
use crate::outer::exponent_sums::psum;
use crate::outer::field::*;
use crate::outer::pool::Buf;
use crate::outer::pool::Shared;
use crate::outer::simd::*;
use aggregate_simd::isa::*;
use core::ops::Range;
use rayon::prelude::*;
mod layers;
use layers::*;

/// The slots of a cell.
const SO: usize = CSLOTS;
/// The bytes of a limb that hold bits with a weight. The lowest layer multiplies the leaves j, j + 8, j + 16
/// and j + 24, and the last of them is always one.
const BYTES: usize = 3;
const _: () = assert!(KB <= 8 * BYTES && KCOL == 32 && ARITY[ARITY.len() - 1] == 4);
/// The most blocks of a run, which bounds the sums that a pass keeps for each block.
const RUN: usize = 16;
/// The top cell bits whose rounds in the leaf step come from the Gram table. A run lies under one value of
/// them.
const TB: usize = 2;
/// The blocks of basis elements that define a linear map.
const NB: usize = 8 * ED;

/// The lanes of x whose bit k is set.
#[inline(always)]
fn mask(x: K8, k: usize) -> u8 {
    _mm512_test_epi64_mask(x.0, _mm512_set1_epi64(1 << k))
}
/// x plus c in the lanes of m.
#[inline(always)]
fn add_if(x: E8, m: u8, c: E8) -> E8 {
    E8(crate::outer::arr::from_fn(|l| K8(_mm512_mask_xor_epi64(x.0[l].0, m, x.0[l].0, c.0[l].0))))
}
/// Whether every lane is zero.
#[inline(always)]
fn is_zero(x: E8) -> bool {
    let any = x.0.iter().fold(K8::zero().0, |a, l| _mm512_or_si512(a, l.0));
    _mm512_test_epi64_mask(any, any) == 0
}
/// A copy limb by limb: a copy of the whole value may go through narrower registers, which later loads wait
/// for.
#[inline(always)]
fn load(x: &E8) -> E8 {
    E8(crate::outer::arr::from_fn(|l| x.0[l]))
}
/// Asks for the memory of `v[i]`, which may lie past the end.
#[inline(always)]
fn ahead(v: &[E8], i: usize) {
    let p = v.as_ptr().wrapping_add(i) as *const i8;
    (0..ED).for_each(|l| _mm_prefetch::<_MM_HINT_T1>(p.wrapping_add(64 * l)))
}
/// u^(2^k) for k < KB, then zeros.
#[inline(always)]
fn ladder(mut u: E8) -> [E8; 8 * BYTES] {
    let mut o = [E8::zero(); 8 * BYTES];
    for k in 0..KB {
        if k > 0 {
            u = u.sq()
        }
        o[k] = u
    }
    o
}
/// A buffer of the n values f(i), made in parallel in chunks of at least min.
fn table<T: crate::outer::pool::Pod>(n: usize, min: usize, f: impl Fn(usize) -> T + Sync) -> Buf<T> {
    let mut o = Buf::pooled(n);
    o.par_iter_mut().enumerate().with_min_len(min).for_each(|(i, x)| *x = f(i));
    o
}
/// The maps x to x^(2^k) for k < KB.
fn frobs() -> &'static [LinMap] {
    static F: std::sync::OnceLock<Vec<LinMap>> = std::sync::OnceLock::new();
    F.get_or_init(|| (0..KB).map(|k| LinMap::new(|x| (0..k).fold(x, |a, _| a.sq_wide().reduce()))).collect())
}

/// The leaves 1 + bit_k(limb) u^(2^k) of column s + SO k, on the blocks and slots in use.
struct Terms {
    /// The slots in use; r names slot `slots[r]`.
    slots: Vec<usize>,
    /// The block that is kept at each place.
    order: Vec<u32>,
    /// The place of each block, NONE if it is not kept.
    place: Vec<u32>,
    /// The places of each run.
    runs: Vec<Range<usize>>,
    /// The run of each place.
    run_of: Vec<u32>,
    /// The places that hold a leaf other than one, which come first; the product layers keep these alone.
    busy: usize,
    /// The runs of those places.
    busy_runs: usize,
    /// u by run and slot.
    u: Buf<E8>,
    /// The limbs by place and slot.
    ex: Buf<K8>,
}
impl Terms {
    /// The leaves of the cells, from u, the limb and alpha of each index c CSLOTS + s.
    fn new(
        lc: usize,
        u: &(impl Fn(usize) -> E + Sync),
        limb: &(impl Fn(usize) -> u32 + Sync),
        alpha: &[u32],
    ) -> Terms {
        let (full, per) = (1usize << (lc - 3), 8 * SO);
        // For each block, the slots in use and a key that equal bases share. A slot is in use if it has a
        // base (it enters the twist), a limb (it enters the leaf step) or a wire (it enters the limb step). A
        // block is idle if each of its leaves is one. Block 0 never is, so that no layer is empty.
        let seen: Vec<(usize, u64, bool)> = (0..full)
            .into_par_iter()
            .with_min_len(8)
            .map(|b| {
                (per * b..per * (b + 1)).fold(((b == 0) as usize, 0, b > 0), |(used, key, idle), i| {
                    let x = u(i);
                    let (base, bits) = (x != E::ZERO, limb(i) & MASK != 0);
                    let on = base || bits || alpha[i] != NONE;
                    let key = (key ^ x.0[0]).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29);
                    (used | (on as usize) << (i % SO), key, idle && !(base && bits))
                })
            })
            .collect();
        let used = seen.iter().fold(0, |a, x| a | x.0);
        let slots: Vec<usize> = (0..SO).filter(|s| used >> s & 1 == 1).collect();
        let top = |b: u32| b >> (lc - 3 - TB);
        let mut order: Vec<u32> = (0..full as u32).filter(|b| seen[*b as usize].0 != 0).collect();
        let kind = |b: u32| (seen[b as usize].2, top(b), seen[b as usize].1);
        order.sort_unstable_by_key(|&b| (kind(b), b));
        // The keys only bring blocks together: the bases themselves are compared.
        let same: Vec<bool> = (0..order.len())
            .into_par_iter()
            .with_min_len(8)
            .map(|i| {
                let (a, b) = (order[i.saturating_sub(1)], order[i]);
                let at = (0..8).flat_map(|j| slots.iter().map(move |s| j * SO + s));
                kind(a) == kind(b)
                    && at.into_iter().all(|x| u(per * a as usize + x) == u(per * b as usize + x))
            })
            .collect();
        let (mut place, mut runs, mut run_of) = (vec![NONE; full], Vec::<Range<usize>>::new(), vec![]);
        for (i, &b) in order.iter().enumerate() {
            match runs.last_mut() {
                Some(r) if same[i] && r.len() < RUN => r.end += 1,
                _ => runs.push(i..i + 1),
            }
            place[b as usize] = i as u32;
            run_of.push(runs.len() as u32 - 1)
        }
        let ns = slots.len();
        let at = |i: usize, j: usize, r: usize| (8 * order[i] as usize + j) * SO + slots[r];
        let u = table(runs.len() * ns, 16, |x| {
            E8::from_slice(&crate::outer::arr::from_fn::<E, 8, _>(|j| u(at(runs[x / ns].start, j, x % ns))))
        });
        let ex = table(order.len() * ns, 64, |x| {
            K8::from_array(crate::outer::arr::from_fn(|j| (limb(at(x / ns, j, x % ns)) & MASK) as u64))
        });
        let busy = order.partition_point(|b| !kind(*b).0);
        let busy_runs = runs.partition_point(|r| r.start < busy);
        Terms { slots, order, place, runs, run_of, busy, busy_runs, u, ex }
    }
    /// eq(p, .) on the blocks of the first n places, and its sum over the others.
    fn eq(&self, p: &[E], n: usize) -> (Buf<E8>, E) {
        let t = Tensor::eq(p);
        let eq = table(n, 32, |i| t.at(self.order[i] as usize));
        let pad = E::ONE + eq.iter().fold(E8::zero(), |a, x| a + *x).hsum();
        (eq, pad)
    }
    /// The parts of d, a table of w values a busy place, by run.
    fn by_run<'a>(&self, mut d: &'a mut [E8], w: usize) -> Vec<&'a mut [E8]> {
        let part = |r: &Range<usize>| d.split_off_mut(..w * r.len()).expect("w values a place");
        self.runs[..self.busy_runs].iter().map(part).collect()
    }
}

/// The top half-word bits whose rounds in the limb step come from the Gram table; a limb of a vector holds
/// two half-words.
const fn top_halves(blocks: usize) -> usize {
    let (most, have) = ((2 * ED).ilog2(), blocks.ilog2());
    (if most < have { most } else { have }) as usize
}
/// The wires into each block of eight half-words: block `live[n]` takes `wire[start[n]`..`start[n + 1]`], each 8 x
/// + (lane of the half-word) for the slot x = c CSLOTS + s. at inverts live.
struct Wires {
    live: Vec<u32>,
    at: Vec<u32>,
    start: Vec<u32>,
    wire: Vec<u64>,
}
impl Wires {
    /// The wires of alpha, which holds the half-word of each slot.
    fn new(blocks: usize, alpha: &[u32]) -> Wires {
        let wired = || alpha.iter().copied().enumerate().filter(|x| x.1 != NONE);
        let mut at = vec![0u32; blocks];
        for x in wired() {
            at[x.1 as usize / 8] += 1
        }
        let (mut live, mut start) = (vec![], vec![0, 0]);
        for (b, n) in at.iter_mut().enumerate() {
            let count = core::mem::replace(n, NONE);
            if count > 0 {
                *n = live.len() as u32;
                live.push(b as u32);
                start.push(start[start.len() - 1] + count)
            }
        }
        // start[n + 1] is the next free entry of block n until all are written, and then its end.
        let mut wire = vec![0; start[start.len() - 1] as usize];
        for (x, h) in wired() {
            let next = &mut start[at[h as usize / 8] as usize + 1];
            wire[*next as usize] = 8 * x as u64 + h as u64 % 8;
            *next += 1
        }
        Wires { live, at, start, wire }
    }
}
/// What one proof needs before its challenges: the tree, whose top gives the cell products, the wires, the
/// rows of bits, and the twist's Frob^(KB - 1)(u) by slot and run, with NB zeros after each slot's runs.
pub struct Built {
    l: Terms,
    t: Vec<Layer>,
    lc: usize,
    wires: Wires,
    bits: Buf<K8>,
    z: Buf<E8>,
}
impl Built {
    /// The prover's data for 2^lc cells, from u, the limb and alpha as functions of the index c CSLOTS + s.
    pub fn of(
        lc: usize,
        words_len: usize,
        u: impl Fn(usize) -> E + Sync,
        limb: impl Fn(usize) -> u32 + Sync,
        alpha: impl Fn(usize) -> u32 + Sync + Send,
    ) -> Built {
        // Places, runs and counts of wires are u32 values below the number of slots, and NONE is none of
        // them.
        assert!((3 + TB..32 - CLS).contains(&lc), "the fast prover takes lc >= 5 and fewer than 2^32 slots");
        let alpha: Vec<u32> = (0..SO << lc).into_par_iter().with_min_len(1024).map(alpha).collect();
        let rest = || {
            let l = Terms::new(lc, &u, &limb, &alpha);
            // The layers above the stored bottom: ARITY from the leaves up, without the bottom's four bytes.
            let up: Vec<usize> = ARITY.iter().rev().skip(1).copied().collect();
            let (unit, ns) = (l.runs.len() + NB, l.slots.len());
            let z = table(SO * unit, 32, |x| match l.slots.iter().position(|s| *s == x / unit) {
                Some(r) if x % unit < l.runs.len() => frobs()[KB - 1].apply(l.u[x % unit * ns + r]),
                _ => E8::zero(),
            });
            (tree(&l, &up), bit_rows(&l), z, l)
        };
        let blocks = (2 * words_len).next_power_of_two().max(8) / 8;
        let ((t, bits, z, l), wires) = rayon::join(rest, || Wires::new(blocks, &alpha));
        Built { l, t, lc, wires, bits, z }
    }
    /// The product of every cell, one where a block is not busy.
    pub fn products(&self) -> Vec<E> {
        let top = &self.t[self.t.len() - 1].d;
        let at = |c: usize| top.get(self.l.place[c / 8] as usize).map_or(E::ONE, |x| x.get(c % 8));
        (0..1 << self.lc).into_par_iter().with_min_len(256).map(at).collect()
    }
}
/// The values at 0 and infinity of a round over the top bit of 2 h indices, from `g[n a + b]`, the sum of the
/// products of the first factor at index a and the second at index b; e weighs the indices left.
fn gram_round(g: &[E], n: usize, e: &[E]) -> T4 {
    let (h, at) = (e.len(), |a: usize, b: usize| g[n * a + b]);
    let t0 = (0..h).map(|j| e[j] * at(j, j)).sum();
    let t2 = (0..h).map(|j| e[j] * (at(j, j) + at(j, j + h) + at(j + h, j) + at(j + h, j + h))).sum();
    [t0, t2, E::ZERO, E::ZERO]
}
/// Folds both indices of a Gram table of h pairs by r.
fn gram_fold(g: &mut [E], n: usize, h: usize, r: E) {
    for a in 0..h {
        for b in 0..2 * h {
            g[n * a + b] = g[n * a + b] + r * (g[n * a + b] + g[n * (a + h) + b])
        }
        for b in 0..h {
            g[n * a + b] = g[n * a + b] + r * (g[n * a + b] + g[n * a + b + h])
        }
    }
}
/// The top of x. The pairs (slot, top) in use are packed as x = r + slots t, with the tops in the order of
/// their reversed bits, so that the upper cells of both halves of a table, which are often empty, come last.
fn top_of(x: usize, slots: usize) -> usize {
    (x / slots).reverse_bits() >> (usize::BITS as usize - TB)
}
/// Lane 7 - b of entry (groups i + j) BYTES + y holds bit 8 y + b of the limbs of the pairs 8 j to 8 j + 7 at
/// the lower block i: a byte a pair, and bit 7 - c of it for cell c, as a matrix of the affine instruction.
fn bit_rows(l: &Terms) -> Buf<K8> {
    let (ns, h) = (l.slots.len(), l.place.len() >> TB);
    let mut o = Buf::pooled(h * (ns << TB).div_ceil(8) * BYTES);
    o.par_chunks_mut(BYTES).enumerate().with_min_len(16).for_each(|(n, o)| {
        let (i, j) = (n / (ns << TB).div_ceil(8), n % (ns << TB).div_ceil(8));
        let pairs: [[u64; 8]; 8] = core::array::from_fn(|x| {
            let x = 8 * j + x;
            let at = if x < ns << TB { l.place[top_of(x, ns) * h + i] } else { NONE };
            l.ex.get(at as usize * ns + x % ns).map_or([0; 8], |e| K8(bit_t_rev(byte_t(e.0))).to_array())
        });
        for y in 0..BYTES {
            o[y] = K8(byte_t(K8::from_array(pairs.map(|p| p[y])).0))
        }
    });
    o
}
/// `g[NA a + b]` = sum over k and the lower cell bits i of `ek[k]` eq(p, i) u(a, i)^(2^k) bit_k(limb(b, i)),
/// where a and b are top + (slot << TB).
fn leaf_gram(l: &Terms, bits: &[K8], p: &[E], ek: &[E]) -> Vec<E> {
    const NA: usize = SO << TB;
    const TILE: usize = 16;
    let (ns, h, fr) = (l.slots.len(), l.place.len() >> TB, frobs());
    let (np, nj, top) = (ns << TB, (ns << TB).div_ceil(8), |x: usize| top_of(x, ns));
    // sum_i eq_i b_i sigma^k(u_i) = sigma^k(sum_i sigma^-k(eq_i) b_i u_i), so the sums are kept for each k.
    let eqs: Vec<Tensor> = (0..KB)
        .into_par_iter()
        .map(|k| Tensor::eq(&p.iter().map(|e| (0..k).fold(*e, |a, _| sqrt_fast(a))).collect::<Vec<_>>()))
        .collect();
    let tiles = h.div_ceil(TILE);
    let parts = (6 * rayon::current_num_threads()).div_ceil(KB).min(tiles);
    let sums: Vec<Buf<K8>> = (0..KB * parts)
        .into_par_iter()
        .map(|job| {
            let (k, mut acc) = (job / parts, Buf::<K8>::pooled(np * nj * ED));
            acc.fill(K8::zero());
            for i0 in (job % parts..tiles).step_by(parts).map(|t| t * TILE) {
                let n = TILE.min(h - i0);
                let place = |x: usize, i: usize| l.place[top(x) * h + i0 + i] as usize;
                let (mut m, mut any) = ([[0u64; 8]; TILE], [0u64; 8]);
                for (i, j) in (0..n).flat_map(|i| (0..nj).map(move |j| (i, j))) {
                    m[i][j] = bits[((i0 + i) * nj + j) * BYTES + k / 8].to_array()[7 - k % 8];
                    any[j] |= m[i][j]
                }
                let e: [E8; TILE] =
                    core::array::from_fn(|i| if i < n { eqs[k].at(i0 + i) } else { E8::zero() });
                for x in 0..np {
                    let (mut v, mut row, mut live) = ([[K8::zero().0; ED]; TILE], [0; TILE], 0);
                    for i in 0..n {
                        let at = l.run_of.get(place(x, i)).map(|q| *q as usize * ns + x % ns);
                        if let Some(at) = at.filter(|at| !is_zero(l.u[*at])) {
                            ahead(&l.u, at + 1);
                            let y = l.u[at] * e[i];
                            (v[live], row[live]) =
                                (crate::outer::arr::map(y.0, |y| bit_t_rev(byte_t(y.0))), i);
                            live += 1
                        }
                    }
                    for j in (0..nj).filter(|j| live > 0 && any[*j] != 0) {
                        let a = &mut acc[(x * nj + j) * ED..][..ED];
                        let mut s: [K8; ED] = crate::outer::arr::from_fn(|y| a[y]);
                        // An odd count ends on a zero value.
                        for i in (0..live).step_by(2) {
                            let (m0, m1) = (K8::splat(m[row[i]][j]).0, K8::splat(m[row[i + 1]][j]).0);
                            for y in 0..ED {
                                s[y].0 = _mm512_ternarylogic_epi64::<0x96>(
                                    s[y].0,
                                    _mm512_gf2p8affine_epi64_epi8::<0>(v[i][y], m0),
                                    _mm512_gf2p8affine_epi64_epi8::<0>(v[i + 1][y], m1),
                                )
                            }
                        }
                        a.copy_from_slice(&s)
                    }
                }
            }
            acc
        })
        .collect();
    let packed = table(np * nj, 2, |x| {
        let one = |k: usize| {
            let limb =
                |y: usize| sums[k * parts..][..parts].iter().fold(K8::zero(), |a, p| a + p[x * ED + y]);
            let v = E8(crate::outer::arr::from_fn(|y| K8(byte_t(bit_t_rev(limb(y).0)))));
            fr[k].apply(v).mul_wide(E8::splat(ek[k]))
        };
        (0..KB).fold(E8W::zero(), |s, k| s + one(k)).reduce()
    });
    let (mut g, index) = (vec![E::ZERO; NA * NA], |x: usize| top(x) + (l.slots[x % ns] << TB));
    for a in 0..np {
        for (b, v) in unpack(&packed[a * nj..][..nj]).into_iter().take(np).enumerate() {
            g[NA * index(a) + index(b)] = v
        }
    }
    g
}
/// Plain rounds over the top n bits of the indices of a and b, which fold in place; the challenges come
/// lowest first.
fn top_rounds(tr: &mut impl Tr, claim: &mut E, mut a: &mut [E8], mut b: &mut [E8], n: usize) -> Vec<E> {
    let mut pt = vec![E::ZERO; n];
    for i in (0..n).rev() {
        let h = a.len() / 2;
        let t = psum(h, 32, |s, t| {
            let mut x = [Sum::zero(); 4];
            for k in s..t {
                eval::<2>(&mut x, &[[a[k], a[k + h]], [b[k], b[k + h]]], 2)
            }
            hsum4(&x)
        });
        pt[i] = send_plain(tr, claim, t);
        let (r, (a0, a1), (b0, b1)) = (E8::splat(pt[i]), a.split_at_mut(h), b.split_at_mut(h));
        let pairs = a0.par_iter_mut().zip(a1.par_iter()).chain(b0.par_iter_mut().zip(b1.par_iter()));
        pairs.with_min_len(32).for_each(|(x, y)| *x = lerp(*x, *y, r));
        (a, b) = (a0, b0)
    }
    pt
}
/// Lane j of limb y holds the half-words 8 i + j of the parts 2 y and 2 y + 1 of words, of which there are
/// 2^top, each of h blocks of eight half-words. Words past the end are zero.
#[inline(always)]
fn halves(words: &[u64], top: usize, h: usize, i: usize) -> E8 {
    let four = |b: usize| -> [u64; 4] {
        let at = 4 * (b * h + i);
        match words.get(at..at + 4) {
            Some(w) if b >> top == 0 => [w[0], w[1], w[2], w[3]],
            _ => core::array::from_fn(|j| words.get(at + j).filter(|_| b >> top == 0).map_or(0, |w| *w)),
        }
    };
    let mix = _mm512_setr_epi32(0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15);
    E8(crate::outer::arr::from_fn(|y| {
        let (a, b) = (four(2 * y), four(2 * y + 1));
        let both = K8::from_array([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]);
        K8(_mm512_permutexvar_epi32(mix, both.0))
    }))
}
/// Runs round R3 on the built tree, from the claim on the cell products at pc_in. The cells and words are
/// those of the two halves: the half is the last cell bit and the last word bit. alpha's value is sent
/// without the factor eq of the two half coordinates, which the verifier puts back.
pub fn prove_built(tr: &mut impl Tr, b: Built, words: &[u64], claim: E, pc_in: &[E]) -> CellOut<E> {
    let Built { l, t: mut layers, lc, wires, bits, mut z } = b;
    let nh = (2 * words.len()).next_power_of_two().max(8);
    assert!(pc_in.len() == lc && wires.at.len() == nh / 8 && nh > 8);
    layers.pop();
    let (mut claim, mut pr, mut pc) = (claim, pc_in.to_vec(), vec![]);
    // Layer j from the top is reduced through the arity of the layer above it.
    for &a in ARITY[..ARITY.len() - 1].iter() {
        let (ly, n, (eq, pad)) = (layers.pop().unwrap(), pc.len(), l.eq(&pr, l.busy));
        match a {
            2 => layer_rounds::<2>(tr, &mut claim, &mut pr, &mut pc, &l, ly, n, (&eq, pad)),
            4 => layer_rounds::<4>(tr, &mut claim, &mut pr, &mut pc, &l, ly, n, (&eq, pad)),
            _ => panic!("arity"),
        }
    }
    bottom(tr, &mut claim, &mut pr, &mut pc, &l);
    // Leaves: the slot rounds and the top TB row rounds come from a table; the index is top + (slot << TB).
    claim += E::ONE;
    let (full, lr1, ns, nr) = (l.place.len(), lc - TB, l.slots.len(), l.runs.len());
    let (h, ek) = (full >> TB, eq_table(&pc[CLS..]));
    let mut g = leaf_gram(&l, &bits, &pr[..lr1], &ek);
    let mut ps = [&pr[lr1..], &pc[..CLS]].concat();
    let pinv = inv_all(&ps);
    for i in (0..CLS + TB).rev() {
        let t = gram_round(&g, SO << TB, &eq_table(&ps[..i]));
        ps[i] = send_gruen::<2>(tr, &mut claim, pinv[i], t);
        gram_fold(&mut g, SO << TB, 1 << i, ps[i])
    }
    let es = eq_table(&ps);
    let mut by_run = Buf::<E8>::pooled(nr * KB);
    by_run.par_chunks_mut(KB).enumerate().for_each(|(q, o)| {
        let (top, mut acc) = (l.order[l.runs[q].start] as usize / h, [Sum::zero(); KB]);
        for r in (0..ns).filter(|r| !is_zero(l.u[q * ns + r])) {
            let e = E8::splat(es[top + (l.slots[r] << TB)]);
            acc.iter_mut().zip(ladder(l.u[q * ns + r])).for_each(|(a, u)| a.add(u, e))
        }
        o.iter_mut().zip(&acc).for_each(|(o, a)| *o = a.reduce())
    });
    let places = |i: usize| {
        (0..1 << TB)
            .map(move |t| (t, t * h + i))
            .filter(|x| l.place[x.1] != NONE)
            .map(|x| (x.0, l.place[x.1] as usize))
    };
    let sc: Vec<E> = (0..KB << TB)
        .flat_map(|x| l.slots.iter().map(move |s| (x, s)))
        .map(|(x, s)| ek[x >> TB] * es[x % (1 << TB) + (s << TB)])
        .collect();
    let (bb, uu) = rayon::join(
        || {
            table(KB * h, 32, |x| {
                places(x % h).fold(E8::zero(), |a, (t, i)| {
                    let terms = l.ex[i * ns..][..ns].iter().zip(&sc[(((x / h) << TB) + t) * ns..]);
                    terms.fold(a, |a, (e, c)| add_if(a, mask(*e, x / h), E8::splat(*c)))
                })
            })
        },
        || {
            table(KB * h, 128, |x| {
                places(x % h).fold(E8::zero(), |a, (_, i)| a + by_run[l.run_of[i] as usize * KB + x / h])
            })
        },
    );
    let v: Vec<_> = (0..KB).map(|k| [&bb, &uu].map(|b| Shared(b.ptr().wrapping_add(k * h)))).collect();
    // SAFETY: bb and uu hold KB h blocks each, and group k points to part k of h of each, so all regions are
    // disjoint; both buffers are owned here, and no reference into them is live during the call.
    let (rr, fin) = unsafe { rows::<2>(tr, &mut claim, &v, h, Some((&pr[..lr1], &mut eq_rows(&pr[..lr1])))) };
    let rho = [&rr[..], &ps].concat();
    let b: Vec<E> = fin.iter().zip(inv_all(&ek[..KB])).map(|(f, e)| f[0] * e).collect();
    let u: Vec<E> = fin.iter().map(|f| f[1]).collect();
    tr.send_e(&b);
    tr.send_e(&u);
    drop((bb, uu, by_run));
    // Twist: sum_i g^(2^i - 1) Frob^i(u_(KB-1-i)) = sum_x L_g(eq(rho, x)) Frob^(KB-1)(u(x)).
    let gch = tr.chal();
    let mut claim = (0..KB).rev().fold(E::ZERO, |a, i| a.sq() * gch + u[KB - 1 - i]);
    let g8 = E8::splat(gch);
    let images = |k: usize| (1..KB).fold(LinMap::basis(k), |a, _| g8 * a.sq() + LinMap::basis(k));
    let (map, (eq, _)) =
        rayon::join(|| LinMap::from_images(&table(NB, 1, images)), || l.eq(&rho[..lc], l.order.len()));
    // L_g is additive and u is the same on a run, so the rounds over the slots take the sum of a run's
    // weights. The basis elements go along with zero factors, and their folds define the folded weights as a
    // map of eq.
    let (unit, slot) = (nr + NB, eq_table(&rho[lc..]));
    let sums = table(unit, 16, |q| match l.runs.get(q) {
        Some(r) => eq[r.clone()].iter().fold(E8::zero(), |a, x| a + *x),
        None => LinMap::basis(q - nr),
    });
    let mut om = table(SO * unit, 16, |x| map.apply(sums[x % unit] * E8::splat(slot[x / unit])));
    let top = top_rounds(tr, &mut claim, &mut om, &mut z, CLS);
    let map = LinMap::from_images(&om[nr..unit]);
    let mut om = Buf::<E8>::pooled(full);
    let ((), zc) = rayon::join(
        || map_eq(&map, &rho[..lc], &mut om, false),
        || table(full, 128, |k| l.run_of.get(l.place[k] as usize).map_or(E8::zero(), |q| z[*q as usize])),
    );
    // SAFETY: om and zc are two buffers of full blocks, owned here, and no reference into them is live during
    // the call.
    let (pt, fin) = unsafe { rows::<2>(tr, &mut claim, &[[Shared(om.ptr()), Shared(zc.ptr())]], full, None) };
    let root = |v: E| (1..KB).fold(v, |a, _| sqrt_fast(a));
    let v = root(fin[0][1]);
    tr.send_e(&[v]);
    // Limbs: sum_(k<23) m1^k b_k = sum_h Wa(h) F(h), with F(h) = sum_k m1^k bit_k(half-word h).
    let m1 = tr.chal();
    let mut claim = (0..KB).rev().fold(E::ZERO, |a, k| a * m1 + b[k]);
    let mut pw = vec![E::ONE; KB];
    for k in 1..KB {
        pw[k] = pw[k - 1] * m1
    }
    pw.resize(32, E::ZERO);
    let mut ex = Buf::<E>::pooled(eq.len() * 8 * ns);
    let (xp, ()) = rayon::join(
        || pt.iter().chain(&top).map(|&p| root(p)).collect::<Vec<E>>(),
        || {
            ex.par_chunks_mut(8 * ns).zip(eq.par_iter()).with_min_len(8).for_each(|(o, e)| {
                for r in 0..ns {
                    let v = (*e * E8::splat(slot[l.slots[r]])).to_array();
                    o[r..].iter_mut().step_by(ns).zip(v).for_each(|(o, v)| *o = v)
                }
            })
        },
    );
    // Wa on the blocks with a wire, and g[8 a + b] = sum_h Wa(h, a) F(h, b) over the top bits a and b of a
    // half-word.
    const GROUP: usize = 128;
    let rank: [usize; SO] = core::array::from_fn(|s| l.slots.partition_point(|x| *x < s));
    let tb = top_halves(nh / 8);
    let (h, pw8) = ((nh / 8) >> tb, pack(&pw));
    let mut wa = Buf::<E8>::pooled(wires.live.len());
    let mut g = wa
        .par_chunks_mut(GROUP)
        .enumerate()
        .map(|(c, wa)| {
            let (mut g, mut at) = (vec![E::ZERO; 64], 0);
            for (n, o) in (c * GROUP..).zip(wa.iter_mut()) {
                let mut w = [E::ZERO; 8];
                for x in &wires.wire[wires.start[n] as usize..wires.start[n + 1] as usize] {
                    let (c, s) = (*x as usize / 8 / SO, *x as usize / 8 % SO);
                    w[*x as usize % 8] += ex[(8 * l.place[c / 8] as usize + c % 8) * ns + rank[s]]
                }
                *o = E8::from_slice(&w)
            }
            for part in
                wires.live[c * GROUP..][..wa.len()].chunk_by(|a, b| *a as usize / h == *b as usize / h)
            {
                let (n, a) = (part.len().next_multiple_of(2), part[0] as usize / h);
                let sum = BitSum::new(&[&wa[at..at + part.len()], &[E8::zero()][..n - part.len()]].concat());
                let mut bits = vec![0u64; ED * 8 * n];
                for (i, b) in part.iter().enumerate() {
                    let v = halves(words, tb, h, *b as usize % h);
                    (0..ED).for_each(|y| v.0[y].store(&mut bits[8 * (y * n + i)..]))
                }
                for (y, bits) in bits.chunks(8 * n).enumerate() {
                    let mut o = [E8::zero(); 8];
                    sum.apply(bits, &mut o);
                    for (b, o) in o.chunks(4).enumerate() {
                        let dot =
                            o.iter().zip(&pw8).take(BYTES).fold(E8W::zero(), |s, (x, p)| s + x.mul_wide(*p));
                        g[8 * a + 2 * y + b] += dot.reduce().hsum()
                    }
                }
                at += part.len()
            }
            g
        })
        .reduce(|| vec![E::ZERO; 64], |a, b| a.iter().zip(&b).map(|(x, y)| *x + *y).collect());
    drop(ex);
    let mut top = vec![E::ZERO; tb];
    for i in (0..tb).rev() {
        top[i] = send_plain(tr, &mut claim, gram_round(&g, 8, &vec![E::ONE; 1 << i]));
        gram_fold(&mut g, 8, 1 << i, top[i])
    }
    let co = eq_table(&top);
    let cw: Vec<E8> = (0..1 << tb).map(|a| E8::splat(co[a])).collect();
    // Byte k of the packed half-words is byte k mod 4 of part k div 4, and lane 7 - b of an image is that of
    // bit b.
    let images = |k: usize| {
        let weights = crate::outer::arr::from_fn::<E, 8, _>(|j| pw[8 * (k % 4) + 7 - j]);
        E8::from_slice(&weights) * E8::splat(co.get(k / 4).copied().unwrap_or(E::ZERO))
    };
    let map = LinMap::from_images(&(0..NB).map(images).collect::<Vec<_>>());
    let (wa, f) = rayon::join(
        || {
            table(h, 64, |i| {
                let terms =
                    (0..1 << tb).filter_map(|a| Some(wa.get(wires.at[a * h + i] as usize)?.mul_wide(cw[a])));
                terms.reduce(|a, b| a + b).map_or(E8::zero(), |x| x.reduce())
            })
        },
        || {
            table(h, 32, |i| {
                let x = halves(words, tb, h, i);
                if is_zero(x) { x } else { map.apply(x) }
            })
        },
    );
    // SAFETY: wa and f are two buffers of h blocks, owned here, and no reference into them is live during the
    // call.
    let (lp, fin) = unsafe { rows::<2>(tr, &mut claim, &[[Shared(wa.ptr()), Shared(f.ptr())]], h, None) };
    let lp = [lp, top].concat();
    // The weight over both halves is alpha's value times eq of the two half coordinates. That factor is zero
    // with chance 1/|E|, and then the proof fails.
    let va = fin[0][0] * (E::ONE + rho[lc - 1] + lp[lp.len() - 1]).inv();
    tr.send_e(&[va]);
    let c3_pt = lp[1..].to_vec();
    let c3_bits = super::word_bits(words, &c3_pt);
    tr.send_e(&c3_bits);
    CellOut { v, xp, alpha: Wire { row: rho, col: lp, val: va }, c3_pt, c3_bits }
}
