//! Lemma 10 of the hiding binary-field proof: the matrix claims of the children become one point claim on the registry's table
//! M(row; block, word; slot, id). Id 0 holds the block's matrices, and id i > 0 the glue of circuit i.
use crate::block::{self, Kind};
use crate::channel::{fold1, sc_msg};
use crate::circuit::{Circuit, Right};
use crate::transcript::{Rd, Transcript};
use crate::verify::{Column, High, Row};
use prover::circuit::{Cx, Fv, Kv, NS};
use prover::field::*;
use prover::verify::{dot, eq_tab, marg, powers, prod, vals};
use rayon::prelude::*;

/// Numbers of variables: rows, id, blocks, words. An accumulator is a point (rows, blocks, words, slot, id) and a value.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Dims {
    pub ng: usize,
    pub ib: usize,
    pub nb: usize,
    pub wb: usize,
}
impl Dims {
    pub fn len(&self) -> usize {
        self.ng + self.nb + self.wb + 5 + self.ib + 1
    }
}
/// The matrices of a registry.
pub struct Tables<'a> {
    pub kind: Kind,
    pub circuits: &'a [Option<Circuit>],
}
impl Tables<'_> {
    fn right(&self, ib: usize, word: &[F], blk: &[F]) -> Vec<(usize, Right)> {
        let one =
            |id: usize| Some((id, if id == 0 { Right::block(self.kind, word, blk) } else { self.circuits[id].as_ref()?.right(word, blk) }));
        (0..1usize << ib).into_par_iter().filter_map(one).collect()
    }
    pub fn decide(&self, d: Dims, acc: &[u64]) -> bool {
        let a: Vec<F> = acc.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
        let e = |s: usize, n: usize| eq_table(&a[s..s + n], F::ONE);
        let (rows, select) = (e(0, d.ng), e(d.ng + d.nb + d.wb, 5 + d.ib));
        self.right(d.ib, &e(d.ng + d.nb, d.wb), &e(d.ng, d.nb)).iter().fold(F::ZERO, |s, (i, v)| s + v.dot(&select[NS * i..], &rows))
            == a[d.len() - 1]
    }
}
/// Weights on (slot, id): a point, or a table over the slots with a point for the id.
pub enum Select {
    Eq(Vec<Fv>),
    Table(Vec<Fv>, Vec<Fv>),
}
impl Select {
    fn table(&self) -> Vec<F> {
        match self {
            Select::Eq(p) => eq_table(&vals(p), F::ONE),
            Select::Table(s, id) => {
                eq_table(&vals(id), F::ONE).iter().flat_map(|i| (0..NS).map(move |j| s.get(j).map_or(F::ZERO, |y| y.v * *i))).collect()
            }
        }
    }
}
/// v = sum over terms (i, j, k) of k M(rows[i]; columns[j]); k = None stands for 1. For the prover, right[i] is M times
/// the columns of row i's terms, if the child's verifier has left it. copy is the part of the circuit that holds the child.
pub struct Claim {
    pub rows: Vec<(Row, Select)>,
    pub columns: Vec<Column>,
    pub terms: Vec<(usize, usize, Option<Fv>)>,
    pub v: Fv,
    pub right: Vec<Vec<F>>,
    pub copy: usize,
}
type Pairs = Vec<(Vec<F>, Vec<F>)>;
fn rounds(c: &mut Cx, tr: &mut Transcript, t: &mut Fv, ps: &mut Pairs, n: usize, out: &mut Vec<Kv>) -> Vec<Fv> {
    let round = |_| {
        let h = ps.par_iter().map(|p| sc_msg(&p.0, &p.1)).reduce(|| [F::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]]);
        let m = tr.elems(c, &mut Rd { p: &[h[0].0, h[1].0].concat(), i: 0 }, 2);
        let r = tr.challenge();
        let u = c.mul_add(&r, &m[1], &t.add(&m[1]));
        *t = c.mul_add(&r, &u, &m[0]);
        out.extend_from_slice(&tr.st[..3]);
        ps.par_iter_mut().for_each(|p| *p = (fold1(&p.0, r.v), fold1(&p.1, r.v)));
        r
    };
    (0..n).map(round).collect()
}
/// the factors of eq(a, r), with a padded by zeros
fn eq_factors(c: &mut Cx, a: &[Fv], r: &[Fv]) -> Vec<Fv> {
    r.iter().enumerate().map(|(i, x)| c.not(&a.get(i).map_or(x.clone(), |y| x.add(y)))).collect()
}

/// Returns the words of the new accumulator. The tables are given when the circuit runs on values.
pub fn accumulate(c: &mut Cx, tables: Option<&Tables>, d: Dims, tr: &mut Transcript, claims: &[Claim]) -> Vec<Kv> {
    let (Dims { ng, ib, nb, wb }, one, zero) = (d, F::ONE, Fv::default());
    let nu = powers(c, &tr.challenge(), claims.len() - 1);
    let mut t = c.dot(claims.iter().map(|x| &x.v).zip(&nu), &zero);
    let (mut out, live) = (vec![], if tables.is_some() { claims } else { &claims[..0] });
    let table = |r: &[Fv]| eq_table(&vals(r), one);

    // the rows
    let part = |(k, i): (usize, usize)| {
        let (x, (row, select)) = (&live[k], &live[k].rows[i]);
        let n = x.right.get(i).cloned().unwrap_or_else(|| {
            let Select::Eq(p) = select else { panic!("a child's claim comes with its right side") };
            let (s, mut n) = (select.table(), vec![F::ZERO; 1 << ng]);
            for (id, v) in tables.unwrap().right(p.len() - 5, &table(&x.columns[0].word), &x.columns[0].high.table()) {
                v.expand(&s[NS * id..], &mut n);
            }
            n
        });
        let u = row.table(nu[k].v);
        let n = n[..u.len()].to_vec();
        (u, n)
    };
    let parts: Vec<(usize, usize)> = live.iter().enumerate().flat_map(|(k, x)| (0..x.rows.len()).map(move |i| (k, i))).collect();
    let mut ps: Pairs = parts.par_iter().copied().map(part).collect();
    let row_point = rounds(c, tr, &mut t, &mut ps, ng, &mut out);

    // M(row point; .; slot, id) as lists of entries, single and shared among copies, and each circuit's factors for its copies
    let (mut entries, mut copies): (Vec<[Vec<(u32, F)>; 2]>, Vec<Vec<F>>) = Default::default();
    // per term: the tables over (slot, id), blocks and words
    let mut terms: Vec<(Vec<F>, Vec<F>, Vec<F>)> = vec![];
    if let Some(tb) = tables {
        let er = table(&row_point);
        let low = eq_table(&vals(&row_point[..14]), row_point[14..].iter().fold(one, |s, x| s * (one + x.v)));
        let split: Vec<_> = (0..1 << ib).map(|id| marg(&er, tb.circuits[id].as_ref().map_or(ng, |c| c.kb))).collect();
        let slot = |s: usize| {
            let mut o = [vec![], vec![]];
            if s < 3 {
                o[0] = block::left(tb.kind, std::array::from_fn(|k| F::k((k == s) as u64)), 0, &low);
            } else if let Some(ci) = &tb.circuits[s / NS] {
                ci.left(s % NS, one, &er, &split[s / NS].0, |v, local, u| o[local as usize].push((v, u)));
            }
            o
        };
        entries = (0..NS << ib).into_par_iter().map(slot).collect();
        copies = split.into_iter().map(|m| m.1).collect();
        let mut factors = vec![];
        for (k, x) in live.iter().enumerate() {
            for (i, j, coef) in &x.terms {
                factors.push(ps[parts.iter().position(|p| *p == (k, *i)).unwrap()].0[0] * coef.as_ref().map_or(one, |e| e.v));
                let mut high = x.columns[*j].high.table();
                high.resize(high.len().max(if wb == 7 { 256 } else { 64 }), F::ZERO);
                terms.push((x.rows[*i].1.table(), high, table(&x.columns[*j].word)));
            }
        }
        let over_blocks = |(x, factor): (&(Vec<F>, Vec<F>, Vec<F>), &F)| {
            let mut n = vec![Wide::zero(); x.1.len()];
            for (id, select) in x.0.chunks(NS).enumerate() {
                let (mut shared, kb) = (vec![], copies[id].len().trailing_zeros());
                for (e, o) in select.iter().zip(&entries[id * NS..]).filter(|(e, o)| !e.is_zero() && o[0].len() + o[1].len() > 0) {
                    let ej: Vec<F> = x.2.iter().map(|y| *y * *e).collect();
                    o[0].iter().for_each(|y| n[y.0 as usize >> 8].acc(y.1.wide(&ej[y.0 as usize & 255])));
                    if !o[1].is_empty() {
                        shared.resize(n.len() >> kb, Wide::zero());
                        o[1].iter().for_each(|y| shared[y.0 as usize >> 8 >> kb].acc(y.1.wide(&ej[y.0 as usize & 255])));
                    }
                }
                for (o, u) in n.chunks_mut(copies[id].len()).zip(&shared) {
                    let u = u.red();
                    o.iter_mut().zip(&copies[id]).for_each(|(a, e)| a.acc(u.wide(e)));
                }
            }
            (x.1.iter().map(|y| *y * *factor).collect(), n.iter().map(|w| w.red()).collect())
        };
        ps = terms.par_iter().zip(&factors).map(over_blocks).collect();
    }
    let block_point = rounds(c, tr, &mut t, &mut ps, nb, &mut out);

    // the words, and then the slot and the id
    let eb = table(&block_point);
    let over_words = |(s, o): (usize, &[Vec<(u32, F)>; 2])| -> Vec<F> {
        let mut w = vec![Wide::zero(); 1 << wb];
        o[0].iter().for_each(|y| w[y.0 as usize & 255].acc(y.1.wide(&eb[y.0 as usize >> 8])));
        if !o[1].is_empty() {
            let kb = copies[s / NS].len().trailing_zeros() as usize;
            let eh = eq_table(&vals(&block_point[kb..]), dot(&table(&block_point[..kb]), &copies[s / NS]));
            o[1].iter().for_each(|y| w[y.0 as usize & 255].acc(y.1.wide(&eh[y.0 as usize >> 8 >> kb])));
        }
        w.iter().map(|x| x.red()).collect()
    };
    let by_word: Vec<Vec<F>> = entries.par_iter().enumerate().map(over_words).collect();
    let words = |(x, p): (&(Vec<F>, Vec<F>, Vec<F>), &(Vec<F>, Vec<F>))| {
        let mut n = vec![F::ZERO; 1 << wb];
        for (e, m) in x.0.iter().zip(&by_word).filter(|x| !x.0.is_zero()) {
            n.iter_mut().zip(m).for_each(|(a, b)| *a += *e * *b);
        }
        (x.2.iter().map(|y| *y * p.0[0]).collect(), n)
    };
    ps = terms.par_iter().zip(&ps).map(words).collect();
    let word_point = rounds(c, tr, &mut t, &mut ps, wb, &mut out);
    if tables.is_some() {
        let (mut v, ew) = (vec![F::ZERO; NS << ib], table(&word_point));
        for (x, p) in terms.iter().zip(&ps) {
            v.iter_mut().zip(&x.0).for_each(|(a, e)| *a += *e * p.0[0]);
        }
        ps = vec![(v, by_word.iter().map(|m| dot(m, &ew)).collect())];
    }
    let select_point = rounds(c, tr, &mut t, &mut ps, 5 + ib, &mut out);

    // the weight of every claim at the new point
    let skips = claims.iter().any(|x| x.rows.iter().any(|r| matches!(r.0, Row::Skip(..))));
    let slices = claims.iter().any(|x| x.columns.iter().any(|r| matches!(r.high, High::Slices(..))));
    let row_bits = if skips { eq_tab(c, &row_point[8..14], 64) } else { vec![] };
    let column_bits = if slices { eq_tab(c, &block_point[..6], 64) } else { vec![] };
    let slots = eq_tab(c, &select_point[..5], NS);
    let weigh = |c: &mut Cx, x: &Claim| {
        let mut rows = vec![];
        for (row, select) in &x.rows {
            let mut f = match row {
                Row::Eq(p) => eq_factors(c, p, &row_point),
                Row::Skip(p, z, s6) => {
                    let lagrange: Vec<Fv> = (0..64).map(|i| c.div(s6, &z.add(&c.cf(F::k(omega(i)))))).collect();
                    [
                        eq_factors(c, p, &row_point[..8]),
                        vec![c.dot(lagrange.iter().zip(&row_bits), &zero)],
                        eq_factors(c, &[], &row_point[14..]),
                    ]
                    .concat()
                }
            };
            match select {
                Select::Eq(p) => f.extend(eq_factors(c, p, &select_point)),
                Select::Table(s, id) => {
                    f.push(c.dot(s.iter().zip(&slots), &zero));
                    f.extend(eq_factors(c, id, &select_point[5..]));
                }
            }
            rows.push(f);
        }
        let mut columns = vec![];
        for col in &x.columns {
            let high = match &col.high {
                High::Eq(p) => eq_factors(c, p, &block_point),
                High::Slices(s) => [vec![c.dot(s.iter().zip(&column_bits), &zero)], eq_factors(c, &[], &block_point[6..])].concat(),
            };
            columns.push([high, eq_factors(c, &col.word, &word_point)].concat());
        }
        if x.terms.len() == 1 {
            return prod(c, &[&rows[0][..], &columns[0]].concat());
        }
        let [rows, columns] = [rows, columns].map(|v| v.iter().map(|f| prod(c, f)).collect::<Vec<_>>());
        let unit = c.cf(one);
        let per_row = |i: usize| c.dot(x.terms.iter().filter(|t| t.0 == i).map(|t| (t.2.as_ref().unwrap_or(&unit), &columns[t.1])), &zero);
        let sums: Vec<Fv> = (0..rows.len()).map(per_row).collect();
        c.dot(rows.iter().zip(&sums), &zero)
    };
    let weights: Vec<Fv> = claims.iter().map(|x| c.copy(x.copy, |c| weigh(c, x))).collect();
    let s = c.dot(weights.iter().zip(&nu), &zero);
    let v = ps.first().map_or(F::ZERO, |p| p.1[0]).0.map(|w| c.word(w));
    c.enforce(&s, &Fv::pack(&v), &t);
    out.extend(v);
    out
}
