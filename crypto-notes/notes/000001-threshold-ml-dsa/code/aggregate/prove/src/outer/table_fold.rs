//! The prover of the fold of claims (aggregate-proof-system.md section 8), on the passes of the table
//! evaluator. The stack is cut into parts, the terms of one table and one row width; a claim works on the
//! parts whose table it weighs. Each phase makes, for each claim, a dense vector over the phase's coordinates
//! as a sum over its parts (in parallel), then runs the rounds on it: column instances, column bits, row
//! instances, low row bits (a part of width 6 turns to them one round earlier), and last the tables and the
//! selector, from one value at the point.
use super::fold::Fixed;
use super::fold::points_at;
use super::layout::Stack;
use super::system::Claim;
use super::table_eval::Eval;
use super::table_eval::Scr;
use super::table_eval::eq_blocks;
use super::terms::CB;
use super::terms::Terms;
use super::transcript::Prover;
use crate::outer::field::*;
use crate::outer::simd::E8;
use crate::outer::simd::E8W;
use rayon::prelude::*;

/// The parts of a stack, each with its evaluator.
pub struct FoldPlan {
    st: Stack,
    pieces: Vec<(usize, Eval)>,
}
/// The terms of a part.
const PIECE: usize = 2500;

/// A claim's vector over some coordinates, its weights eq over the bits not yet bound, and the factor of the
/// bound coordinates above its bits.
struct Dense {
    v: Vec<E8>,
    e: Vec<E8>,
    s: E,
    g: E,
    bits: usize,
}
impl Dense {
    /// A vector in blocks of eight and the claim's coordinates from its lowest bit on.
    fn new(mut v: Vec<E8>, p: &[E]) -> Dense {
        let bits = (3 + v.len().next_power_of_two().trailing_zeros() as usize).min(p.len());
        let nb = (1usize << bits).div_ceil(8);
        v.resize(nb, E8::zero());
        let mut e = vec![E8::zero(); nb];
        // SAFETY: e has nb blocks, nb is even or 1 (a power of two of blocks of eight), and bits covers the
        // coordinates that eq_blocks reads.
        unsafe { eq_blocks(&p[..bits], nb, e.as_mut_ptr()) };
        let mut s = E8W::zero();
        for (a, b) in v.iter().zip(&e) {
            s += a.mul_wide(*b)
        }
        // The slope of bit i weighs by eq over the bits below i: the top bit is summed out now, and the next
        // one in each fold.
        let h = (1usize << bits) / 2;
        if h >= 8 {
            let hb = h / 8;
            for x in 0..hb {
                let f = e[x + hb];
                e[x] += f
            }
            e.truncate(hb)
        } else if h > 0 {
            let mut a = e[0].to_array();
            for x in 0..h {
                let f = a[x + h];
                a[x] += f
            }
            for x in h..8 {
                a[x] = E::ZERO
            }
            e[0] = E8::from_slice(&a)
        }
        Dense { v, e, s: s.reduce().hsum(), g: E::ONE, bits }
    }
    /// The coordinates of the vector.
    fn bits(&self) -> usize {
        self.bits
    }
    /// The slope at bit i, below bits(), times g.
    fn slope(&self, i: usize) -> E {
        let h = 1usize << i;
        if h >= 8 {
            let (hb, mut s) = (h / 8, E8W::zero());
            for x in 0..hb {
                s += self.e[x].mul_wide(self.v[x] + self.v[x + hb])
            }
            return self.g * s.reduce().hsum();
        }
        let (v, e) = (self.v[0].to_array(), self.e[0].to_array());
        self.g * (0..h).map(|x| e[x] * (v[x] + v[x + h])).sum::<E>()
    }
    /// Binds bit i to r.
    fn fold(&mut self, i: usize, r: E) {
        let h = 1usize << i;
        if h >= 8 {
            let (hb, r8) = (h / 8, E8::splat(r));
            for x in 0..hb {
                let (a, b) = (self.v[x], self.v[x + hb]);
                self.v[x] = a + r8 * (a + b)
            }
            self.v.truncate(hb);
            // e now covers the bits below i; bit i - 1 is summed out.
            if hb >= 2 {
                let q = hb / 2;
                for x in 0..q {
                    let f = self.e[x + q];
                    self.e[x] += f
                }
                self.e.truncate(q)
            } else {
                let mut a = self.e[0].to_array();
                for x in 0..4 {
                    let f = a[x + 4];
                    a[x] += f
                }
                for x in 4..8 {
                    a[x] = E::ZERO
                }
                self.e[0] = E8::from_slice(&a)
            }
        } else {
            let (mut v, mut e) = (self.v[0].to_array(), self.e[0].to_array());
            for x in 0..h {
                v[x] += r * (v[x] + v[x + h])
            }
            for x in h..8 {
                v[x] = E::ZERO
            }
            let q = h / 2;
            for x in 0..q {
                let f = e[x + q];
                e[x] += f
            }
            for x in q.max(1)..8 {
                e[x] = E::ZERO
            }
            self.v[0] = E8::from_slice(&v);
            self.e[0] = E8::from_slice(&e);
        }
    }
    /// The value, the sum of e v, for the slope of a top bit.
    fn value(&self) -> E {
        self.s
    }
}

/// A table of bits that one fold adds to the stack at one table code. Column x holds words, and bit b of its
/// word i stands at matrix b >> 4 and row (b & 15) + 16 `rows[i]`.
pub struct Bits<'a, const W: usize> {
    /// The table code at which the table is added.
    pub code: usize,
    /// The row instance of each word of a column.
    pub rows: [usize; W],
    /// The columns: entry x of list l is column l + x 2^list_bits, with x below 2^entry_bits. All other
    /// columns are zero.
    pub lists: &'a [&'a [[u64; W]]],
    /// The log of the lists' count bound.
    pub list_bits: usize,
    /// The log of the entries of a list.
    pub entry_bits: usize,
}
impl<const W: usize> Bits<'_, W> {
    /// The weight of each bit of each word at a point of the rows, with these weights on the matrices.
    fn weights(&self, row: &[E], sel: &[E]) -> Vec<[E; 64]> {
        let low = eq_table(&row[..4]);
        let at = |x: usize| {
            (row[4..].iter().enumerate()).fold(E::ONE, |e, (k, &y)| e * (y + E::from_k(!(x >> k) as u64 & 1)))
        };
        self.rows
            .iter()
            .map(|&x| at(x))
            .map(|e| core::array::from_fn(|b| e * low[b & 15] * sel[b >> 4]))
            .collect()
    }
    /// The table of eq at a point of the columns over the lists, and the factor of its higher coordinates.
    fn columns(&self, col: &[E]) -> (Vec<E>, E) {
        let bits = self.list_bits + self.entry_bits;
        (eq_table(&col[..bits]), col[bits..].iter().fold(E::ONE, |e, &y| e * (E::ONE + y)))
    }
    /// For each column, the sum of the weights of its set bits.
    fn by_column(&self, weights: &[[E; 64]]) -> Vec<E8> {
        // The sums over the bits of each value of each byte.
        let sums = |w: &[E]| {
            let mut t = [E::ZERO; 256];
            (1..256).for_each(|v: usize| t[v] = t[v & (v - 1)] + w[v.trailing_zeros() as usize]);
            t
        };
        let bytes: Vec<[E; 256]> = weights.as_flattened().par_chunks(8).map(sums).collect();
        let word = |(i, &x): (usize, &u64)| {
            (0..8).map(|p| bytes[8 * i + p][(x >> (8 * p) & 255) as usize]).sum::<E>()
        };
        let column = |x: usize| {
            let words =
                self.lists.get(x & ((1 << self.list_bits) - 1)).and_then(|l| l.get(x >> self.list_bits));
            words.map_or(E::ZERO, |w| w.iter().enumerate().filter(|x| *x.1 != 0).map(word).sum())
        };
        let eight = |g: usize| E8::from_slice(&core::array::from_fn::<E, 8, _>(|i| column(8 * g + i)));
        (0..1usize << (self.list_bits + self.entry_bits - 3)).into_par_iter().map(eight).collect()
    }
    /// For each bit of each word, the table's extension over the columns at a point.
    fn by_bit(&self, col: &[E]) -> Vec<[E; 64]> {
        let (eq, pad) = self.columns(col);
        let word = |i: usize| {
            let mut sums = [[E::ZERO; 256]; 8];
            for (l, list) in self.lists.iter().enumerate() {
                for (w, &e) in
                    list.iter().zip(eq[l..].iter().step_by(1 << self.list_bits)).filter(|x| x.0[i] != 0)
                {
                    (0..8).for_each(|p| sums[p][(w[i] >> (8 * p) & 255) as usize] += e)
                }
            }
            core::array::from_fn(|b| {
                pad * (0..256).filter(|v| v >> (b & 7) & 1 == 1).map(|v| sums[b >> 3][v]).sum::<E>()
            })
        };
        (0..W).into_par_iter().map(word).collect()
    }
    /// The vector over the rows, from by_bit's values and weights on the matrices.
    fn by_row(&self, bits: &[[E; 64]], sel: &[E]) -> Vec<E8> {
        let mut v = vec![E::ZERO; 16 * (1 + self.rows.iter().max().unwrap_or(&0))];
        for (&x, f) in self.rows.iter().zip(bits) {
            (0..64).for_each(|b| v[16 * x + (b & 15)] += sel[b >> 4] * f[b])
        }
        crate::outer::simd::pack(&v)
    }
}

/// A table that one fold adds to the stack at one table code.
pub trait Added: Sync {
    /// The table's extension over the columns at one point.
    type Bound;
    /// The table code at which it is added.
    fn code(&self) -> usize;
    /// Whether it fits the stack.
    fn fits(&self, st: &Stack) -> bool;
    /// The vector over the columns at a point of the rows, with these weights on the matrices.
    fn over_columns(&self, row: &[E], sel: &[E]) -> Vec<E8>;
    /// The extension over the columns at a point.
    fn bound(&self, col: &[E]) -> Self::Bound;
    /// The vector over the rows, with these weights on the matrices.
    fn over_rows(&self, at: &Self::Bound, sel: &[E]) -> Vec<E8>;
    /// The value at each matrix.
    fn over_selector(&self, at: &Self::Bound, row: &[E]) -> [E; 4];
}
impl<const W: usize> Added for Bits<'_, W> {
    type Bound = Vec<[E; 64]>;
    fn code(&self) -> usize {
        self.code
    }
    fn fits(&self, st: &Stack) -> bool {
        (3..=st.mu).contains(&(self.list_bits + self.entry_bits))
            && self.lists.len() <= 1 << self.list_bits
            && self.lists.iter().all(|l| l.len() <= 1 << self.entry_bits)
            && self.rows.iter().all(|x| x >> (st.m - 4) == 0)
    }
    fn over_columns(&self, row: &[E], sel: &[E]) -> Vec<E8> {
        self.by_column(&self.weights(row, sel))
    }
    fn bound(&self, col: &[E]) -> Self::Bound {
        self.by_bit(col)
    }
    fn over_rows(&self, at: &Self::Bound, sel: &[E]) -> Vec<E8> {
        self.by_row(at, sel)
    }
    fn over_selector(&self, at: &Self::Bound, row: &[E]) -> [E; 4] {
        let mut v = [E::ZERO; 4];
        for (e, f) in self.weights(row, &[E::ONE; 4]).iter().zip(at) {
            (0..64).for_each(|b| v[b >> 4] += e[b] * f[b])
        }
        v
    }
}

/// The parts of a list: the terms of one table and row width, cut into pieces of about most terms, the
/// costliest first.
fn parts(t: &Terms, most: usize) -> Vec<(usize, Eval)> {
    let mut jobs: Vec<(usize, Vec<super::terms::Term>)> = Vec::new();
    let mut all = t.terms.clone();
    all.par_sort_unstable_by_key(|x| (x.ty, t.tpls[x.tpl as usize].rb, x.tpl));
    for g in all.chunk_by(|a, b| (a.ty, t.tpls[a.tpl as usize].rb) == (b.ty, t.tpls[b.tpl as usize].rb)) {
        let n = g.len().div_ceil(g.len().div_ceil(most));
        let mut cur: Vec<super::terms::Term> = Vec::new();
        for h in g.chunk_by(|a, b| a.tpl == b.tpl) {
            cur.extend(h);
            if cur.len() >= n {
                jobs.push((g[0].ty as usize, core::mem::take(&mut cur)))
            }
        }
        if !cur.is_empty() {
            jobs.push((g[0].ty as usize, cur))
        }
    }
    let mut v: Vec<(usize, Eval)> = jobs
        .into_par_iter()
        .map(|(ty, terms)| {
            (ty, Eval::with(&Terms { st: t.st, dims: t.dims.clone(), tpls: t.tpls.clone(), terms }, u32::MAX))
        })
        .collect();
    v.retain(|x| x.1.cost() > 0 && !x.1.is_empty());
    v.sort_by_key(|x| core::cmp::Reverse(x.1.cost()));
    v
}

impl FoldPlan {
    /// The plan of a stack's list.
    pub fn new(t: &Terms) -> FoldPlan {
        FoldPlan { st: t.st, pieces: parts(t, PIECE) }
    }
    /// Proves the fold of these claims, with the fixed coordinates at their constants. Returns the
    /// accumulator, or None if a claim is false.
    pub fn prove_fixed(&self, claims: &[Claim<E>], fixed: Fixed, tr: &mut Prover) -> Option<Claim<E>> {
        self.prove_with::<Bits<0>>(claims, fixed, None, tr)
    }
    /// prove_fixed on the stack with a table added.
    pub fn prove_with<T: Added>(
        &self,
        claims: &[Claim<E>],
        fixed: Fixed,
        added: Option<&T>,
        tr: &mut Prover,
    ) -> Option<Claim<E>> {
        let st = self.st;
        assert!(added.is_none_or(|t| t.code() >> st.lty == 0 && t.fits(&st)));
        assert!(claims.iter().all(|x| x.0.len() == st.vars()));
        let (nj, o_row, o_sel, o_ty, a) = (claims.len(), st.mu, st.mu + st.m, st.mu + st.m + 2, st.vars());
        // The tables that the claims can weigh: the block of 2^free codes from first on.
        let free = st.lty - fixed.types;
        let (first, top) = ((1 << st.lty) - (1 << free), a - fixed.types);
        let parts = &self.pieces;
        let gamma = tr.chal();
        let mut w: Vec<E> = core::iter::successors(Some(E::ONE), |g| Some(*g * gamma)).take(nj).collect();
        let (mut pts, held) = points_at(&st, claims, fixed);
        let mut cur = vec![E::ZERO; nj];
        // The tasks: a claim, a part that it weighs, and eq(P.sel, .) times the weight.
        let ess: Vec<Vec<E>> = pts.iter().map(|p| eq_table(&p[o_sel..o_ty])).collect();
        let ets: Vec<Vec<E>> = pts.iter().map(|p| eq_table(&p[o_ty..])).collect();
        let tasks: Vec<(usize, usize, Vec<E>)> = parts
            .iter()
            .enumerate()
            .flat_map(|(i, x)| {
                (0..nj)
                    .filter(|&j| !ets[j][x.0].is_zero())
                    .map(|j| (j, i, ess[j].iter().map(|&e| e * ets[j][x.0]).collect()))
                    .collect::<Vec<_>>()
            })
            .collect();
        // One round on coordinate k over the vectors (claim, first coordinate, vector).
        let round = |k: usize,
                     ds: &mut Vec<(usize, usize, Dense)>,
                     pts: &mut Vec<Vec<E>>,
                     cur: &mut Vec<E>,
                     w: &mut Vec<E>,
                     tr: &mut Prover| {
            let bind = |x: &mut (usize, usize, Dense), r: E| {
                if k >= x.1 + x.2.bits() { x.2.g *= E::ONE + r } else { x.2.fold(k - x.1, r) }
            };
            if let Some(r) = fixed.at(&st, k) {
                return ds.iter_mut().for_each(|x| bind(x, E::from_k(r)));
            }
            let slope = |x: &(usize, usize, Dense)| {
                let (j, base, d) = (x.0, x.1, &x.2);
                let top = base + d.bits();
                if k >= top {
                    d.g * d.value() * pts[j][top..k].iter().fold(E::ONE, |s, &y| s * (E::ONE + y))
                } else {
                    d.slope(k - base)
                }
            };
            let big = ds.len() > 1 && ds.iter().any(|x| k < x.1 + x.2.bits() && k >= x.1 + 10);
            let sl: Vec<E> =
                if big { ds.par_iter().map(slope).collect() } else { ds.iter().map(slope).collect() };
            let mut d = vec![E::ZERO; nj];
            for (x, s) in ds.iter().zip(sl) {
                d[x.0] += s
            }
            let m0: Vec<E> = (0..nj).map(|j| cur[j] + pts[j][k] * d[j]).collect();
            let (mut c0, mut c2) = (E::ZERO, E::ZERO);
            for j in 0..nj {
                c0 += w[j] * (E::ONE + pts[j][k]) * m0[j];
                c2 += w[j] * d[j]
            }
            tr.send_e(&[c0, c2]);
            let r = tr.chal();
            for j in 0..nj {
                w[j] *= eq1(pts[j][k], r);
                pts[j][k] = r;
                cur[j] = m0[j] + r * d[j]
            }
            if big {
                ds.par_iter_mut().for_each(|x| bind(x, r))
            } else {
                ds.iter_mut().for_each(|x| bind(x, r))
            }
        };
        // Vectors over the instances of a side, summed by claim and, for rows, by width.
        let fill = |side: usize, pts: &Vec<Vec<E>>| -> Vec<(usize, usize, Dense)> {
            let key =
                |t: &(usize, usize, Vec<E>)| (t.0, if side == 0 { o_row + parts[t.1].1.width() } else { CB });
            let mut keys: Vec<(usize, usize)> = tasks.iter().map(key).collect();
            keys.sort();
            keys.dedup();
            let outs: Vec<std::sync::Mutex<Vec<E8>>> = keys.iter().map(|_| Default::default()).collect();
            tasks.par_iter().with_max_len(1).for_each(|t| {
                let (p, e) = (&pts[t.0], &parts[t.1].1);
                let mut v = vec![E8::zero(); e.blocks(side)];
                e.fill(side, &p[o_row..o_sel], &p[..o_row], &t.2, &mut v);
                let mut o = outs[keys.binary_search(&key(t)).unwrap()].lock().unwrap();
                if o.len() < v.len() {
                    core::mem::swap(&mut *o, &mut v)
                }
                for (x, y) in o.iter_mut().zip(v) {
                    *x += y
                }
            });
            let top = if side == 0 { o_sel } else { o_row };
            keys.into_par_iter()
                .zip(outs)
                .map(|((j, base), v)| (j, base, Dense::new(v.into_inner().unwrap(), &pts[j][base..top])))
                .collect()
        };
        // Vectors over the low bits, summed by claim.
        let low = |out: Vec<(usize, [E; 64])>,
                   base: usize,
                   bits: usize,
                   pts: &Vec<Vec<E>>|
         -> Vec<(usize, usize, Dense)> {
            let mut s: std::collections::BTreeMap<usize, [E; 64]> = Default::default();
            for (j, v) in out {
                let o = s.entry(j).or_insert([E::ZERO; 64]);
                for i in 0..64 {
                    o[i] += v[i]
                }
            }
            s.into_iter()
                .map(|(j, v)| {
                    (
                        j,
                        base,
                        Dense::new(crate::outer::simd::pack(&v[..1 << bits]), &pts[j][base..base + bits]),
                    )
                })
                .collect()
        };

        let mut ds = fill(1, &pts);
        for x in &ds {
            cur[x.0] =
                x.2.value() * pts[x.0][CB + x.2.bits()..o_row].iter().fold(E::ONE, |s, &y| s * (E::ONE + y))
        }
        // The claims that weigh the added table, each with its weights on the matrices. Its vector over the
        // columns stays through both phases of the columns.
        let weighing: Vec<(usize, Vec<E>)> = added.map_or(Vec::new(), |t| {
            let weighs = (0..nj).filter(|&j| !ets[j][t.code()].is_zero());
            weighs.map(|j| (j, ess[j].iter().map(|&e| e * ets[j][t.code()]).collect())).collect()
        });
        let listed = ds.len();
        for (t, (j, sel)) in added.iter().flat_map(|t| weighing.iter().map(move |x| (t, x))) {
            let d = Dense::new(t.over_columns(&pts[*j][o_row..o_sel], sel), &pts[*j][..o_row]);
            cur[*j] += d.value() * pts[*j][d.bits()..o_row].iter().fold(E::ONE, |s, &y| s * (E::ONE + y));
            ds.push((*j, 0, d))
        }
        let holds = held && cur.iter().zip(claims).all(|(a, b)| *a == b.1);
        for k in (CB..o_row).rev() {
            round(k, &mut ds, &mut pts, &mut cur, &mut w, tr)
        }
        let kept = ds.split_off(listed);
        let out = tasks
            .par_iter()
            .with_max_len(1)
            .map(|t| {
                let (p, e, mut o) = (&pts[t.0], &parts[t.1].1, [E::ZERO; 64]);
                e.spread(
                    &e.kappa_at(&p[o_row..o_sel], &p[..o_row]),
                    1,
                    &p[o_row..o_sel],
                    &p[..o_row],
                    &t.2,
                    &mut o,
                );
                (t.0, o)
            })
            .collect();
        let mut ds = low(out, 0, CB, &pts);
        ds.extend(kept);
        for k in (0..CB).rev() {
            round(k, &mut ds, &mut pts, &mut cur, &mut w, tr)
        }
        let mut ds = fill(0, &pts);
        let at_columns = added.map(|t| (t, t.bound(&pts[0][..o_row])));
        for ((t, f), (j, sel)) in at_columns.iter().flat_map(|t| weighing.iter().map(move |x| (t, x))) {
            ds.push((*j, o_row, Dense::new(t.over_rows(f, sel), &pts[*j][o_row..o_sel])))
        }
        // kappa at the point, for every part of the block, made when its row instances are bound.
        let mut kq: Vec<Option<Scr>> = parts.iter().map(|_| None).collect();
        for k in (o_row..o_sel).rev() {
            let rb = k + 1 - o_row;
            if parts.iter().any(|x| x.1.width() == rb) {
                let q = &pts[0];
                kq.par_iter_mut().zip(parts).with_max_len(1).for_each(|(s, x)| {
                    if x.1.width() == rb && x.0 >> free == first >> free {
                        *s = Some(x.1.kappa_at(&q[o_row..o_sel], &q[..o_row]))
                    }
                });
                let out = tasks
                    .par_iter()
                    .with_max_len(1)
                    .filter(|t| parts[t.1].1.width() == rb)
                    .map(|t| {
                        let (p, mut o) = (&pts[t.0], [E::ZERO; 64]);
                        if let Some(s) = &kq[t.1] {
                            parts[t.1].1.spread(s, 0, &p[o_row..o_sel], &p[..o_row], &t.2, &mut o)
                        }
                        (t.0, o)
                    })
                    .collect();
                ds.retain(|x| x.1 != o_row + rb);
                ds.extend(low(out, o_row, rb, &pts));
            }
            round(k, &mut ds, &mut pts, &mut cur, &mut w, tr);
        }
        let q = &pts[0];
        let by: Vec<(usize, [E; 4])> = kq
            .par_iter_mut()
            .zip(parts)
            .with_max_len(1)
            .filter_map(|(s, x)| s.as_mut().map(|s| (x.0, x.1.by_selector(s, &q[o_row..o_sel], &q[..o_row]))))
            .collect();
        let mut v = vec![[E::ZERO; 4]; (1usize << free).max(8)];
        for (ty, x) in by {
            for s in 0..4 {
                v[ty - first][s] += x[s]
            }
        }
        if let Some((t, f)) = at_columns.filter(|x| x.0.code() >> free == first >> free) {
            v[t.code() - first]
                .iter_mut()
                .zip(t.over_selector(&f, &q[o_row..o_sel]))
                .for_each(|(x, y)| *x += y)
        }
        let mut ds: Vec<(usize, usize, Dense)> = (0..nj)
            .map(|j| {
                (
                    j,
                    o_ty,
                    Dense::new(
                        crate::outer::simd::pack(
                            &v.iter().map(|x| (0..4).map(|s| ess[j][s] * x[s]).sum()).collect::<Vec<E>>(),
                        ),
                        &pts[j][o_ty..top],
                    ),
                )
            })
            .collect();
        for k in (o_ty..top).rev() {
            round(k, &mut ds, &mut pts, &mut cur, &mut w, tr)
        }
        let et = eq_table(&pts[0][o_ty..top]);
        let s: Vec<E> = (0..8)
            .map(|x| if x < 4 { et.iter().zip(&v).map(|(e, y)| *e * y[x]).sum() } else { E::ZERO })
            .collect();
        let mut ds: Vec<(usize, usize, Dense)> = (0..nj)
            .map(|j| (j, o_sel, Dense::new(crate::outer::simd::pack(&s), &pts[j][o_sel..o_ty])))
            .collect();
        for k in (o_sel..o_ty).rev() {
            round(k, &mut ds, &mut pts, &mut cur, &mut w, tr)
        }
        tr.send_e(&[cur[0]]);
        holds.then(|| (pts.swap_remove(0), cur[0]))
    }
}
