//! The arithmetic table's values and passes on the prover's side (aggregate-inner-proof.md, section 6): the
//! input of R6's tree, the folds of round tables, beta's weights, and a claim's value on the words of O3.

use super::*;
use crate::boolean::simd::Acc8;
use crate::boolean::simd::E8;
pub use crate::boolean::tables::*;
use crate::lattice::claims::ABSENT;
use crate::lattice::claims::Bits;
use crate::lattice::claims::NO_SECOND;

/// The input of R6's tree over V1: O3's entries as columns of 2^lm words, the map of the words and the bases
/// of the leaves.
pub struct Fixed {
    /// The columns, 2^lm words each.
    pub data: Vec<u64>,
    /// Each word of the tree, by index: its column in data, or ABSENT.
    pub map: Vec<u32>,
    /// The leaves, 64 a word: the base that a set bit takes.
    pub g: Vec<E>,
    /// log2 of the tree's words.
    pub(crate) lw: usize,
    /// The word coordinates that name a group of V1 and the half.
    pub cut: usize,
    /// log2 of the rows of a column.
    pub(crate) lm: usize,
}
impl Fixed {
    /// The bits of the tree.
    pub fn bits(&self) -> Bits<'_> {
        Bits {
            data: &self.data,
            stride: 1 << self.lm,
            log_rows: self.lm,
            log_words: self.lw,
            map: &self.map,
            second: NO_SECOND,
        }
    }
}
/// The bases of the leaves of every kind of group, by (word, bit), from ladders of eta_t, eta_t^2 and
/// eta_t^q: 64 TW entries a kind.
fn type_tables(eta: &[E; DF], etaq: [E; DF], kb: usize) -> Vec<(Grp, Vec<E>)> {
    let lad = |x: E, n: usize| -> Vec<E> {
        let mut v = vec![x];
        for _ in 1..n {
            let y = v.last().unwrap().sqr();
            v.push(y)
        }
        v
    };
    let le: Vec<Vec<E>> = eta.iter().map(|e| lad(*e, LIMB)).collect();
    let lq: Vec<Vec<E>> = etaq.iter().map(|e| lad(*e, kb)).collect();
    let lc: Vec<Vec<E>> = eta.iter().map(|e| lad(e.pow(CF), LIMB)).collect();
    let mut out = vec![];
    let mut types = vec![Grp::Rt, Grp::Rk];
    for v in 1..DF {
        types.push(Grp::B(v))
    }
    for gt in types {
        let t = (0..64 * TW)
            .map(|i| {
                let (w, b) = (i / 64, i % 64);
                match gt {
                    Grp::Rt | Grp::B(_) => {
                        let (t, e) = (2 * w + b / 32, b % 32);
                        if t >= DF || e >= LIMB || w >= FW {
                            return E::ONE;
                        }
                        match gt {
                            Grp::Rt => le[t][e],
                            Grp::B(v) => {
                                if t + v < DF {
                                    le[t + v][e]
                                } else {
                                    lc[t + v - DF][e]
                                }
                            }
                            _ => unreachable!(),
                        }
                    }
                    Grp::Rk => {
                        let j = 64 * w + b;
                        let (t, e) = (j / KS, j % KS);
                        if t >= DF || e >= kb { E::ONE } else { lq[t][e] }
                    }
                    Grp::Pad => E::ONE,
                }
            })
            .collect();
        out.push((gt, t));
    }
    out
}
/// The input of R6's tree for a table and R0's eta.
pub fn fixed(tab: &XTab, eta: &[E; DF]) -> Fixed {
    let (lm, grp) = (tab.lm, groups(tab));
    let ngrp = grp.len();
    let cut = (2 * ngrp).trailing_zeros() as usize;
    let lw = cut + LTW;
    let (mut first, mut map) = (vec![], vec![ABSENT; 1 << lw]);
    // Group g + ngrp hf is group g of half hf, and column j holds the words first[j] + TW i.
    for pi in 0..2 {
        let mut col = |at: usize| -> u32 {
            first.push((pi << tab.l3) + at);
            first.len() as u32 - 1
        };
        let mut mult_cols: Vec<Option<u32>> = vec![None; TW];
        for (g, &gt) in grp.iter().enumerate() {
            for w in 0..TW {
                map[w + TW * (g + ngrp * pi)] = match gt {
                    Grp::Rt if w < FW => col((g << lm) * TW + w),
                    Grp::Rk => col(tab.kp + ((g << lm) - tab.rows()) * TW + w),
                    Grp::B(_) if w < FW => *mult_cols[w].get_or_insert_with(|| col(tab.mult * TW + w)),
                    _ => ABSENT,
                };
            }
        }
    }
    let data: Vec<u64> = (0..first.len() << lm)
        .into_par_iter()
        .with_min_len(1024)
        .map(|i| tab.words[first[i >> lm] + (i & ((1 << lm) - 1)) * TW])
        .collect();
    let tt: Vec<_> = (0..2)
        .into_par_iter()
        .map(|pi| {
            let q = PRIMES[pi].0;
            let etaq = eta.map(|e| e.pow(q));
            type_tables(eta, etaq, crate::outer::exponent::kb(tab.nkeys))
        })
        .collect();
    let tab_of = |pi: usize, gt: Grp| tt[pi].iter().find(|x| x.0 == gt).map(|x| &x.1[..]);
    let g: Vec<E> = (0..64usize << lw)
        .into_par_iter()
        .with_min_len(1024)
        .map(|i| {
            let (v, b) = (i / 64, i % 64);
            let (w, g) = (v % TW, v / TW);
            if map[v] == ABSENT {
                E::ONE
            } else {
                tab_of(g / ngrp, grp[g % ngrp]).map_or(E::ONE, |t| t[64 * w + b])
            }
        })
        .collect();
    // A column of zeros multiplies by one, so the tree leaves it out. Its leaves stay in g, and the proof is
    // the same. Column 0 stays, since a tree needs one word.
    let zero: Vec<bool> = data.par_chunks(1 << lm).map(|c| c.iter().all(|x| *x == 0)).collect();
    for m in map.iter_mut().filter(|m| **m != ABSENT && **m > 0 && zero[**m as usize]) {
        *m = ABSENT
    }
    Fixed { data, map, g, lw, cut, lm }
}
/// Binds the lowest coordinate of v to r.
pub fn fold(v: &mut Vec<E>, r: E) {
    assert!(v.len().is_power_of_two());
    *v = if v.len() < 16 {
        v.as_chunks::<2>().0.iter().map(|x| x[0] + r * (x[0] + x[1])).collect()
    } else {
        let r = E8::splat(r);
        blocks(v.len() / 16, |k| {
            let (a, b) = deint(&v[16 * k..16 * k + 16]);
            a.add(a.add(b).mul(r))
        })
    }
}
/// fold on each vector.
pub fn fold_all(vs: &mut [Vec<E>], r: E) {
    let least = if vs[0].len() < 1024 { vs.len() } else { 1 };
    vs.par_iter_mut().with_min_len(least).for_each(|v| fold(v, r))
}
/// The table of eq without its lowest coordinate: eq(x, 0) + eq(x, 1) = 1.
pub(crate) fn drop_lowest(e: &[E]) -> Vec<E> {
    e.par_chunks(2).with_min_len(2048).map(|x| x[0] + x[1]).collect()
}
/// The link's part of R1: its product LL and its correction NL on the link block, 1 at its holes. Row x of
/// half hf is at x + 2^lk hf.
pub struct LinkVals {
    /// LL by row.
    pub(crate) ll: Vec<E>,
    /// NL by row.
    pub(crate) nn: Vec<E>,
}
/// The even and the odd entries of 16 values, as two vectors of eight lanes.
#[inline(always)]
pub(crate) fn deint(x: &[E]) -> (E8, E8) {
    use aggregate_simd::isa::*;
    let (a, b) = (E8::load_aos(&x[..8]), E8::load_aos(&x[8..16]));
    let (ie, io) =
        (_mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15));
    (
        E8(core::array::from_fn(|l| _mm512_permutex2var_epi64(a.0[l], ie, b.0[l]))),
        E8(core::array::from_fn(|l| _mm512_permutex2var_epi64(a.0[l], io, b.0[l]))),
    )
}
/// All coefficients of a polynomial of degree 3 from its values at 0, 1, x and x + 1, with x = E(2).
pub(crate) fn full_coeffs(ev: &[E; 4]) -> [E; 4] {
    static INV: std::sync::OnceLock<[E; 2]> = std::sync::OnceLock::new();
    let [ix, ix1] = *INV.get_or_init(|| [k64(2).inv(), k64(3).inv()]);
    // u = c1 + c2 x + c3 x^2 and v = c1 + c2 (x + 1) + c3 (x^2 + 1), so u + v = c2 + c3.
    let (u, v) = ((ev[2] + ev[0]) * ix, (ev[3] + ev[0]) * ix1);
    let c1 = ev[0] + ev[1] + u + v;
    let c3 = ((u + c1) * ix + u + v) * ix1;
    [ev[0], c1, u + v + c3, c3]
}
/// What R2 leaves for R3: the point over the cells, with the half last, and the value of C there.
#[derive(Clone, Debug, PartialEq)]
pub struct CellsOut {
    /// The point.
    pub(crate) pt: Vec<E>,
    /// The value.
    pub value: E,
}
/// What R5 leaves: the point over V1 and the value of V1 there.
#[derive(Clone, Debug, PartialEq)]
pub struct BasesOut {
    /// The point.
    pub(crate) px: Vec<E>,
    /// The value.
    pub(crate) v1: E,
}
/// W_beta(x) = sum over (cell c, slot s) with beta = x of eq(xp, c + 2^lc s). Bases repeat across cells, so
/// each slot adds its cells' weights into a table of its own, and the slots' weights join the tables.
pub(crate) fn beta_weights(tab: &XTab, xp: &[E]) -> Vec<E> {
    let (ec, es) = (par_eq_table(&xp[..tab.lc]), eq_table(&xp[tab.lc..]));
    let nw = 1usize << tab.lv1();
    let slots: Vec<(E8, Vec<E>)> = (0..DFP)
        .into_par_iter()
        .filter_map(|s| {
            let mut w = vec![];
            for (c, b) in tab.beta.iter().skip(s).step_by(DFP).enumerate().filter(|x| *x.1 != NONE) {
                w.resize(nw.max(8), E::ZERO);
                w[*b as usize] += ec[c]
            }
            (!w.is_empty()).then(|| (E8::splat(es[s]), w))
        })
        .collect();
    let mut w = blocks(nw.div_ceil(8), |k| {
        let mut a = Acc8::new();
        for (e, w) in &slots {
            let x = &w[8 * k..8 * k + 8];
            if x != [E::ZERO; 8] {
                a.add_prod(E8::load_aos(x), *e)
            }
        }
        a.reduce()
    });
    w.truncate(nw);
    w
}
/// c w for each c in turn: the weights of one half spread over the halves.
pub fn spread(w: &[E], cs: &[E]) -> Vec<E> {
    assert!(w.len().is_power_of_two());
    if w.len() < 8 {
        return cs.iter().flat_map(|c| w.iter().map(move |x| *c * *x)).collect();
    }
    let n = w.len() / 8;
    blocks(n * cs.len(), |k| E8::load_aos(&w[8 * (k % n)..][..8]).mul(E8::splat(cs[k / n])))
}
/// w[x] += c e[x].
pub fn add_scaled(w: &mut [E], e: &[E], c: E) {
    assert_eq!(w.len(), e.len());
    if w.len() < 8 {
        return w.iter_mut().zip(e).for_each(|(w, e)| *w += c * *e);
    }
    let c = E8::splat(c);
    let runs = w.par_chunks_mut(8).zip(e.par_chunks(8)).with_min_len(64);
    runs.for_each(|(w, e)| w.copy_from_slice(&aos(E8::load_aos(w).add(E8::load_aos(e).mul(c)))))
}
/// sum_l wbit[l] bit_l(x) by eight tables of the bytes of x.
pub struct ByteTabs(Vec<[E; 256]>);
impl ByteTabs {
    /// The tables for these bit weights.
    pub fn new(wbit: &[E]) -> Self {
        ByteTabs(
            (0..8)
                .map(|b| {
                    let mut t = [E::ZERO; 256];
                    for v in 1..256usize {
                        t[v] = t[v & (v - 1)] + wbit[8 * b + v.trailing_zeros() as usize]
                    }
                    t
                })
                .collect(),
        )
    }
    /// The weighted sum of the bits of x.
    #[inline]
    pub fn apply(&self, x: u64) -> E {
        let mut a = E::ZERO;
        for b in 0..8 {
            a += self.0[b][(x >> (8 * b)) as usize & 255]
        }
        a
    }
}
/// Region(rg, p, ww)'s value at a half coordinate: each half's value times eq(half, hf).
pub(crate) fn region_value_at(tab: &XTab, half: &[E], rg: usize, p: &[E], ww: &[E], bt: &ByteTabs) -> E {
    let ep = par_eq_table(p);
    eq_table(half)
        .iter()
        .enumerate()
        .map(|(pi, e)| *e * region_sum(tab, (pi << tab.l3) + tab.region(rg), &ep, ww, bt))
        .sum()
}
/// The sum over the entries e of region rg of ep[e] sum_w ww[w] bt(word w of e).
fn region_sum(tab: &XTab, base: usize, ep: &[E], ww: &[E], bt: &ByteTabs) -> E {
    (0..ep.len())
        .into_par_iter()
        .with_min_len(64)
        .map(|e| {
            if ep[e] == E::ZERO {
                return E::ZERO;
            }
            let mut a = E::ZERO;
            for w in 0..TW {
                if ww[w] != E::ZERO {
                    let x = tab.words[base + e * TW + w];
                    if x != 0 {
                        a += ww[w] * bt.apply(x)
                    }
                }
            }
            ep[e] * a
        })
        .sum()
}
/// R8's claim on CLEAR at zeta, over both halves, with its value summed in parallel and the half's coordinate
/// first among the rows.
pub(crate) fn copy_of(tab: &XTab, zeta: &[E], lay: &TableLayout) -> TableColumns {
    let (zeta, half) = zeta.split_at(lclear(tab));
    let e = par_eq_table(zeta);
    let value = |pi: usize| -> E {
        let words = tab.half(pi)[tab.clear..][..tab.nclear].par_iter().zip(&e).with_min_len(512);
        words.map(|(w, e)| *e * crate::boolean::field::K(*w)).sum()
    };
    let (wcol, prow) = lay.weights(R_CLEAR, &pad_entry(&zeta[LTW..], lay.le), &eq_table(&zeta[..LTW]));
    TableColumns {
        wcol,
        wbit: k64_bits(),
        prow: [half, &prow].concat(),
        value: eq_table(half).iter().enumerate().map(|(pi, h)| *h * value(pi)).sum(),
    }
}
