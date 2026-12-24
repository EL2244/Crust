//! The registry polynomial R(row; block; word; slot, index), the gate's slopes, and the accumulation of claims.
use prover::{block::*, circuit::*, field::*, hash::*, prove::*, verify::*};
use rayon::prelude::*;

/// Numbers of row, block and index variables. There are always 8 word variables and 5 slot variables.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Dims {
    pub ng: usize,
    pub nb: usize,
    pub ib: usize,
}
impl Dims {
    pub fn vars(&self) -> usize {
        self.ng + self.nb + 8 + 5 + self.ib
    }
    /// Rows, blocks, words, and slot with index.
    pub fn split<'a, T>(&self, p: &'a [T]) -> [&'a [T]; 4] {
        let (a, b) = (self.ng, self.ng + self.nb);
        [&p[..a], &p[a..b], &p[b..b + 8], &p[b + 8..self.vars()]]
    }
    /// A point of a smaller registry, with zeros in the further coordinates.
    pub fn embed(&self, small: Dims, p: &[F]) -> Vec<F> {
        let n = [self.ng, self.nb, 8, 5 + self.ib];
        small.split(p).iter().zip(n).flat_map(|(x, n)| x.iter().cloned().chain(std::iter::repeat(F::ZERO)).take(n)).collect()
    }
}

/// Index 0 holds the block matrices, and index i > 0 a circuit, a piece of a family, or nothing.
#[derive(Clone)]
pub struct Table {
    pub at: Vec<Option<Circuit>>,
}
fn eq(r: &[F]) -> Vec<F> {
    eq_table(r, F::ONE)
}

impl Table {
    pub fn nonzeros(&self, ib: usize) -> usize {
        self.at[..1 << ib].iter().flatten().map(|c| c.nnz()).sum()
    }
    /// The products of each index's matrices with the column weights ej (words) and eb (blocks).
    fn right(&self, ib: usize, ej: &[F], eb: &[F]) -> Vec<(usize, Mv)> {
        (0..1usize << ib).into_par_iter().filter_map(|i| Some((i, if i == 0 { Mv::block(ej, eb) } else { Mv::glue(self.at[i].as_ref()?, ej, eb) }))).collect()
    }
    pub fn eval(&self, d: Dims, p: &[F]) -> F {
        let [r, b, w, s] = d.split(p).map(eq);
        self.right(d.ib, &w, &b).iter().fold(F::ZERO, |t, (i, v)| t + v.dot(&s[NS * i..], &r))
    }
    /// The table with its row variables bound to pr.
    fn bind_rows(&self, d: Dims, pr: &[F]) -> Bound {
        let (er, hi) = (eq(pr), pr[14..].iter().fold(F::ONE, |s, x| s * (F::ONE + *x)));
        let mg: Vec<_> = (0..1 << d.ib).map(|i| marg(&er, self.at[i].as_ref().map_or(d.ng, |c| c.kb))).collect();
        let entries = (0..NS << d.ib).into_par_iter().map(|s| {
            let mut o = [vec![], vec![]];
            if s < 3 {
                let mut cf = [F::ZERO; 3];
                cf[s] = F::ONE;
                let m = left_mul(cf, &eq_table(&pr[8..14], hi), &eq(&pr[..8]));
                o[0] = m.iter().enumerate().filter(|e| !e.1.is_zero()).map(|(i, e)| (i as u32, *e)).collect();
            } else if let Some(ci) = &self.at[s / NS] {
                left(ci, s % NS, F::ONE, &er, &mg[s / NS].0, |v, local, u| o[local as usize].push((v, u)));
            }
            o
        });
        Bound { entries: entries.collect(), low: mg.into_iter().map(|m| m.1).collect() }
    }
}

/// For each slot and index, the entries (column, value) that stand once and those that stand for all copies of a repeated part.
/// low holds the factors of the copies.
struct Bound {
    entries: Vec<[Vec<(u32, F)>; 2]>,
    low: Vec<Vec<F>>,
}
impl Bound {
    /// Sums over slots, indices and words, leaving n blocks.
    fn by_block(&self, es: &[F], ej: &[F], n: usize) -> Vec<F> {
        let mut o = vec![Wide::zero(); n];
        for (i, es) in es.chunks(NS).enumerate() {
            let (kb, mut rep) = (self.low[i].len().trailing_zeros(), vec![]);
            for (s, e) in es.iter().enumerate() {
                let l = &self.entries[i * NS + s];
                if e.is_zero() || l[0].len() + l[1].len() == 0 {
                    continue;
                }
                let ej: Vec<F> = ej.iter().map(|y| *y * *e).collect();
                l[0].iter().for_each(|y| o[y.0 as usize >> 8].acc(y.1.wide(&ej[y.0 as usize & 255])));
                if !l[1].is_empty() {
                    rep.resize(n >> kb, Wide::zero());
                    l[1].iter().for_each(|y| rep[y.0 as usize >> 8 >> kb].acc(y.1.wide(&ej[y.0 as usize & 255])));
                }
            }
            for (o, u) in o.chunks_mut(self.low[i].len()).zip(&rep) {
                let u = u.red();
                o.iter_mut().zip(&self.low[i]).for_each(|(a, e)| a.acc(u.wide(e)));
            }
        }
        o.iter().map(|w| w.red()).collect()
    }
    /// Binds the block variables to br, leaving 256 words for each slot and index.
    fn by_word(&self, br: &[F]) -> Vec<Vec<F>> {
        let eb = eq(br);
        let f = |(s, l): (usize, &[Vec<(u32, F)>; 2])| {
            let mut w = vec![Wide::zero(); 256];
            l[0].iter().for_each(|y| w[y.0 as usize & 255].acc(y.1.wide(&eb[y.0 as usize >> 8])));
            if !l[1].is_empty() {
                let low = &self.low[s / NS];
                let kb = low.len().trailing_zeros() as usize;
                let eh = eq_table(&br[kb..], dot(&eq(&br[..kb]), low));
                l[1].iter().for_each(|y| w[y.0 as usize & 255].acc(y.1.wide(&eh[y.0 as usize >> 8 >> kb])));
            }
            w.iter().map(|x| x.red()).collect()
        };
        self.entries.par_iter().enumerate().map(f).collect()
    }
}
fn mix(es: &[F], words: &[Vec<F>]) -> Vec<F> {
    let mut n = vec![F::ZERO; 256];
    for (e, m) in es.iter().zip(words).filter(|x| !x.0.is_zero()) {
        n.iter_mut().zip(m).for_each(|(a, y)| *a += *e * *y);
    }
    n
}

/// The gate's polynomial: the extension of a small registry, named by its key.
pub struct Subcube {
    pub table: Table,
    pub dims: Dims,
    pub key: Dg,
}
impl Multilinear for Subcube {
    fn vars(&self) -> usize {
        self.dims.vars()
    }
    fn digest(&self) -> Dg {
        h3(tweak(T_TR, 10, 0, 0), &self.key, &[self.dims.ng as u64, self.dims.nb as u64, self.dims.ib as u64, 0], &[0; 4])
    }
    fn eval(&self, x: &[F]) -> F {
        self.table.eval(self.dims, x)
    }
    fn slopes(&self, r: &[F], next: &mut dyn FnMut(F) -> F) {
        // n is the polynomial on the cube of one group of variables, with earlier groups at the challenges and later ones at r.
        let mut phase = |mut n: Vec<F>, r: &[F]| -> Vec<F> {
            let mut x = vec![];
            for j in 0..r.len() {
                let diff: Vec<F> = n.chunks(2).map(|p| p[0] + p[1]).collect();
                x.push(next(dot(&diff, &eq(&r[j + 1..]))));
                n = n.chunks(2).zip(&diff).map(|(p, d)| p[0] + x[j] * *d).collect();
            }
            x
        };
        let d = self.dims;
        let [rr, rb, rw, rs] = d.split(r);
        let (eb, ej, es) = (eq(rb), eq(rw), eq(rs));
        let mut n = vec![F::ZERO; 1 << d.ng];
        self.table.right(d.ib, &ej, &eb).iter().for_each(|(i, v)| v.expand(&es[NS * i..], &mut n));
        let bound = self.table.bind_rows(d, &phase(n, rr));
        let words = bound.by_word(&phase(bound.by_block(&es, &ej, 1 << d.nb), rb));
        let ew = eq(&phase(mix(&es, &words), rw));
        phase(words.iter().map(|m| dot(m, &ew)).collect(), rs);
    }
}

/// Row weights of a claim: a point, or the rows of the block matrices (word point, z and s_6(z)).
pub enum Rows {
    Point(Vec<Fv>),
    Skip(Vec<Fv>, Fv, Fv),
}
/// An index that the circuit fixes, or, when a test deletes that rule, one given by witnessed bits.
pub enum Index {
    Fixed(usize),
    Bits(Vec<Fv>),
}
impl Index {
    fn value(&self) -> usize {
        match self {
            Index::Fixed(i) => *i,
            Index::Bits(b) => b.iter().enumerate().map(|(i, x)| (x.v.0[0] as usize) << i).sum(),
        }
    }
}
/// Weights on slots and indices: a point, or slot coefficients times a weight on each listed index.
pub enum Slots {
    Point(Vec<Fv>),
    Listed(Vec<Fv>, Vec<(Index, Fv)>),
}
/// The claim <R, weights> = v. mv holds the products that the verifier of the child already has, and copy the part of the circuit that treats it.
pub struct Claim {
    pub rows: Rows,
    pub slots: Slots,
    pub blk: Vec<Fv>,
    pub word: Vec<Fv>,
    pub v: Fv,
    pub mv: Vec<Mv>,
    pub copy: usize,
}
impl Claim {
    pub fn point(d: Dims, p: &[Fv], v: Fv, copy: usize) -> Claim {
        let [r, b, w, s] = d.split(p).map(|x| x.to_vec());
        Claim { rows: Rows::Point(r), slots: Slots::Point(s), blk: b, word: w, v, mv: vec![], copy }
    }
}

/// The prover's messages in an accumulation: computed from a table and recorded, or read back.
#[derive(Default)]
pub struct Messages<'a> {
    pub table: Option<&'a Table>,
    pub words: Vec<u64>,
    pub at: usize,
}
impl Messages<'_> {
    fn take(&mut self, n: usize, live: impl FnOnce() -> Vec<u64>) -> Vec<u64> {
        if self.table.is_some() {
            self.words.extend(live());
        }
        self.at += n;
        (self.at - n..self.at).map(|i| *self.words.get(i).unwrap_or(&0)).collect()
    }
}
type Pairs = Vec<(Vec<F>, Vec<F>)>;
fn rounds(c: &mut Cx, tr: &mut Tr, ms: &mut Messages, t: &mut Fv, ps: &mut Pairs, n: usize, out: &mut Vec<Kv>) -> Vec<Fv> {
    let mut one = || {
        let m = ms.take(6, || {
            let m = ps.par_iter().map(|p| sc_msg(&p.0, &p.1)).reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
            [m[0].0, m[1].0].concat()
        });
        let r = round(c, tr, &mut Rd { p: &m, i: 0 }, t);
        out.extend_from_slice(&tr.st[..3]);
        ps.par_iter_mut().for_each(|p| *p = (fold1(&p.0, r.v), fold1(&p.1, r.v)));
        r
    };
    (0..n).map(|_| one()).collect()
}
/// The factors of eq(a, r), with a extended by zeros.
fn eq_factors(c: &mut Cx, a: &[Fv], r: &[Fv]) -> Vec<Fv> {
    r.iter().enumerate().map(|(i, x)| c.not(&a.get(i).map_or(x.clone(), |y| x.add(y)))).collect()
}

/// One sumcheck over all claims. Returns the words of the output point and value.
pub fn accumulate(c: &mut Cx, d: Dims, tr: &mut Tr, ms: &mut Messages, cl: &[Claim]) -> Vec<Kv> {
    let (z, table) = (Fv::default(), ms.table);
    let mu = powers(c, &tr.chal(), cl.len() - 1);
    let mut t = c.dot(cl.iter().map(|x| &x.v).zip(&mu), &z);
    let (mut out, live) = (vec![], if table.is_some() { cl } else { &cl[..0] });
    let tab = |r: &[Fv]| eq(&vals(r));
    let slot_table = |s: &Slots| match s {
        Slots::Point(p) => tab(p),
        Slots::Listed(coef, l) => {
            let mut o = vec![F::ZERO; NS << d.ib];
            l.iter().for_each(|(i, w)| coef.iter().enumerate().for_each(|(s, y)| o[NS * i.value() + s] += y.v * w.v));
            o
        }
    };
    let wt: Vec<[Vec<F>; 3]> = live.par_iter().map(|x| [slot_table(&x.slots), tab(&x.blk), tab(&x.word)]).collect();
    let first = |i: usize| {
        let (x, [es, eb, ej]) = (&live[i], &wt[i]);
        let er = match &x.rows {
            Rows::Point(p) => eq_table(&vals(p), mu[i].v),
            Rows::Skip(p, z, _) => skip_rows(z.v, &vals(p)).iter().map(|e| *e * mu[i].v).collect(),
        };
        let mut n = vec![F::ZERO; er.len()];
        match &x.slots {
            Slots::Point(p) => table.unwrap().right(p.len() - 5, ej, eb).iter().for_each(|(i, v)| v.expand(&es[NS * i..], &mut n)),
            Slots::Listed(coef, l) => {
                let scaled = |w: &Fv| -> Vec<F> { coef.iter().map(|y| y.v * w.v).collect() };
                l.iter().zip(&x.mv).for_each(|((_, w), v)| v.expand(&scaled(w), &mut n))
            }
        }
        (er, n)
    };
    let mut ps: Pairs = (0..live.len()).into_par_iter().map(first).collect();
    let pr = rounds(c, tr, ms, &mut t, &mut ps, d.ng, &mut out);
    let scale = |v: &[F], s: F| -> Vec<F> { v.iter().map(|y| *y * s).collect() };
    let bound = table.map(|r| r.bind_rows(d, &vals(&pr)));
    ps = wt.par_iter().zip(&ps).map(|([es, eb, ej], p)| (scale(eb, p.0[0]), bound.as_ref().unwrap().by_block(es, ej, eb.len()))).collect();
    let br = rounds(c, tr, ms, &mut t, &mut ps, d.nb, &mut out);
    let words = bound.map_or(vec![], |b| b.by_word(&vals(&br)));
    ps = wt.par_iter().zip(&ps).map(|([es, _, ej], p)| (scale(ej, p.0[0]), mix(es, &words))).collect();
    let wr = rounds(c, tr, ms, &mut t, &mut ps, 8, &mut out);
    if table.is_some() {
        let (mut v, ew) = (vec![F::ZERO; NS << d.ib], tab(&wr));
        wt.iter().zip(&ps).for_each(|(x, p)| v.iter_mut().zip(&x[0]).for_each(|(a, e)| *a += *e * p.0[0]));
        ps = vec![(v, words.iter().map(|m| dot(m, &ew)).collect())];
    }
    let sr = rounds(c, tr, ms, &mut t, &mut ps, 5 + d.ib, &mut out);
    let (e64, e32, eid) = (eq_tab(c, &pr[8..14], 64), eq_tab(c, &sr[..5], NS), eq_tab(c, &sr[5..], 1 << d.ib));
    let weight = |c: &mut Cx, x: &Claim| {
        let mut f = match &x.rows {
            Rows::Point(p) => eq_factors(c, p, &pr),
            Rows::Skip(p, y, s6) => {
                let l: Vec<Fv> = (0..64).map(|i| c.div(s6, &y.add(&c.cf(F::k(omega(i)))))).collect();
                [eq_factors(c, p, &pr[..8]), vec![c.dot(l.iter().zip(&e64), &z)], eq_factors(c, &[], &pr[14..])].concat()
            }
        };
        match &x.slots {
            Slots::Point(p) => f.extend(eq_factors(c, p, &sr)),
            Slots::Listed(coef, l) => {
                let mut at = |i: &Index| match i {
                    Index::Fixed(i) => eid[*i].clone(),
                    Index::Bits(b) => eq_pt(c, b, &sr[5..]),
                };
                let e: Vec<Fv> = l.iter().map(|x| at(&x.0)).collect();
                f.push(if l.len() == 1 { e[0].clone() } else { c.dot(e.iter().zip(l.iter().map(|x| &x.1)), &z) }); // a single circuit has weight 1
                f.push(c.dot(coef.iter().zip(&e32), &z));
            }
        }
        f.extend(eq_factors(c, &x.blk, &br));
        f.extend(eq_factors(c, &x.word, &wr));
        prod(c, &f)
    };
    let us: Vec<Fv> = cl.iter().map(|x| c.copy(x.copy, |c| weight(c, x))).collect();
    let s = c.dot(us.iter().zip(&mu), &z);
    let cheat = base::hint("acc.solve", &[0])[0] == 1; // a cheating prover solves the check for the output value
    let v: Vec<Kv> = ms.take(3, || if cheat { t.v * s.v.inv() } else { ps[0].1[0] }.0.to_vec()).iter().map(|w| c.word(*w)).collect();
    c.enforce(&s, &Fv::pack(&v), &t);
    out.extend(v);
    out
}
