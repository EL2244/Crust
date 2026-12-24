//! The glue matrices of a registry, compiled for evaluation at tensor weights.
//!
//! The entries of one row in one block form a *pattern*, a sum of terms coef[s] y^k e[word] with factors in K. Patterns repeat, so a
//! matrix is a list of *groups* (row, block, pattern) and costs one product a group. Rows that several circuits share are kept once.
use crate::field::*;
use crate::matrix::*;
use crate::simd::V;
use std::collections::HashMap;
use std::sync::OnceLock;

/// How the rows and blocks of a part stand for those of the master table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    /// as they are
    Flat,
    /// row y and block u stand for the rows 2^kb y + n and the blocks 2^kb u + n, copy by copy
    Local,
    /// row y stands for the rows 2^kb y + n, and blocks are as they are
    Global,
}
/// Pairs sorted by a key, with the end of each key's run.
#[derive(Default)]
struct Runs(Vec<u32>, Vec<[u16; 2]>);
impl Runs {
    fn new(mut v: Vec<(u32, u32, u32)>, n: usize) -> Runs {
        v.sort_unstable();
        let mut e = vec![0; n];
        v.iter().enumerate().for_each(|(i, x)| e[x.0 as usize] = i as u32 + 1);
        (1..n).for_each(|i| e[i] = e[i].max(e[i - 1]));
        Runs(e, v.iter().map(|x| [x.1 as u16, x.2 as u16]).collect())
    }
    /// For each key, the sum of a[.] b[.] over its pairs.
    #[inline(always)]
    fn sums<T>(&self, a: &[Spread], b: &[Spread], f: impl Fn(Wide) -> T) -> Vec<T> {
        let mut i = 0;
        let run = |&e: &u32| {
            let mut w = SpreadSum::zero();
            for g in &self.1[i..e as usize] {
                w.fma(a[g[0] as usize], b[g[1] as usize]);
            }
            i = e as usize;
            f(w.wide())
        };
        self.0.iter().map(run).collect()
    }
}
pub struct Part {
    pub kind: Kind,
    pub kb: usize,
    /// the circuits that have these rows
    pub ids: Vec<usize>,
    /// the rows are row0, row0 + 1, ..; row0 is a multiple of 256
    pub row0: usize,
    /// the blocks, or none if they are 0, 1, ..
    pub blocks: Option<Vec<u32>>,
    /// terms (s, k, word); k = 3 is e[word] + y e[word + 1] + y^2 e[word + 2]
    terms: Vec<[u8; 3]>,
    /// patterns after the terms, as sums of earlier ones: ends in unit and in scaled
    ends: Vec<[u32; 2]>,
    unit: Vec<u32>,
    scaled: Vec<[u64; 2]>,
    /// (block, pattern) by row, (row, pattern) by block, (row, block) by pattern
    by_row: Runs,
    by_block: Runs,
    by_pattern: Runs,
    pairs: OnceLock<Pairs>,
}
/// The distinct pairs (block, pattern): the pair of each group, the end of each block's pairs, the pattern of each pair.
struct Pairs {
    of_group: Vec<u32>,
    ends: Vec<u32>,
    pattern: Vec<u16>,
}
/// (s, row, entries)
type Row<'a> = (usize, usize, &'a [(u32, F)]);
impl Part {
    /// The entries of these rows that lie in blocks chosen by keep. Rows, blocks and patterns are numbered in 16 bits, so a large set is split.
    fn new(kind: Kind, kb: usize, ids: &[usize], rows: &[Row], keep: &dyn Fn(u32) -> bool) -> Vec<Part> {
        let shift = if kind == Kind::Local { kb } else { 0 };
        let (mut terms, mut term_of, mut sums, mut sum_of) = (vec![], HashMap::new(), vec![], HashMap::new());
        let mut groups = vec![];
        const SUM: u32 = 1 << 31;
        for &(s, r, row) in rows {
            for e in row.chunk_by(|a, b| a.0 >> 8 == b.0 >> 8).filter(|e| keep(e[0].0 >> 8)) {
                let mut term = |k: usize, c: u32| {
                    let t = [s as u8, k as u8, c as u8];
                    *term_of.entry(t).or_insert_with(|| {
                        terms.push(t);
                        terms.len() as u32 - 1
                    })
                };
                let (mut p, mut i) = (vec![], 0);
                while i < e.len() {
                    let (c, k) = (e[i].0, e[i].1 .0[0]);
                    if e[i..].starts_with(&[(c, F([k, 0, 0])), (c + 1, F([0, k, 0])), (c + 2, F([0, 0, k]))]) {
                        p.push((term(3, c), k));
                        i += 2;
                    } else {
                        p.extend((0..3).filter(|&l| e[i].1 .0[l] != 0).map(|l| (term(l, c), e[i].1 .0[l])));
                    }
                    i += 1;
                }
                groups.push((r as u32, e[0].0 >> 8 >> shift, intern(p, &mut sums, &mut sum_of, SUM)));
            }
        }
        // groups of one row and block merge into one, under the sum of their patterns
        groups.sort_unstable();
        let merge =
            |g: &[(u32, u32, u32)]| (g[0].0, g[0].1, intern(g.iter().map(|x| (x.2, 1)).collect(), &mut sums, &mut sum_of, SUM));
        let mut groups: Vec<_> = groups.chunk_by(|a, b| (a.0, a.1) == (b.0, b.1)).map(merge).collect();
        if groups.is_empty() {
            return vec![];
        }
        let (row0, row1) = (groups[0].0 & !255, groups[groups.len() - 1].0 + 1);
        let mut used: Vec<u32> = groups.iter().map(|g| g.1).collect();
        used.sort_unstable();
        used.dedup();
        let span = used[used.len() - 1] as usize + 1;
        let blocks = (span > 4096.max(4 * used.len())).then_some(used);
        let nblocks = blocks.as_ref().map_or(span, |b| b.len());
        if nblocks.max((row1 - row0) as usize).max(terms.len() + sums.len()) > 1 << 16 {
            let (a, b): (Vec<Row>, _) = rows.iter().partition(|r| (r.1 as u32) < (groups[0].0 + row1) / 2);
            return Part::new(kind, kb, ids, &a, keep).into_iter().chain(Part::new(kind, kb, ids, &b, keep)).collect();
        }
        let fix = |p: u32| if p >= SUM { p - SUM + terms.len() as u32 } else { p };
        for g in &mut groups {
            *g = (g.0 - row0, blocks.as_ref().map_or(g.1, |b| b.binary_search(&g.1).unwrap() as u32), fix(g.2));
        }
        let (mut ends, mut unit, mut scaled) = (vec![], vec![], vec![]);
        for p in &sums {
            unit.extend(p.iter().filter(|x| x.1 == 1).map(|x| fix(x.0)));
            scaled.extend(p.iter().filter(|x| x.1 != 1).map(|x| [fix(x.0) as u64, x.1]));
            ends.push([unit.len() as u32, scaled.len() as u32]);
        }
        let by_row = Runs::new(groups.clone(), (row1 - row0) as usize);
        let by_block = Runs::new(groups.iter().map(|g| (g.1, g.0, g.2)).collect(), nblocks);
        let by_pattern = Runs::new(groups.iter().map(|g| (g.2, g.0, g.1)).collect(), terms.len() + sums.len());
        let (ids, row0) = (ids.to_vec(), row0 as usize);
        vec![Part {
            kind,
            kb,
            ids,
            row0,
            blocks,
            terms,
            ends,
            unit,
            scaled,
            by_row,
            by_block,
            by_pattern,
            pairs: OnceLock::new(),
        }]
    }
    fn pairs(&self) -> &Pairs {
        self.pairs.get_or_init(|| {
            let mut p = self.by_row.1.clone();
            p.sort_unstable();
            p.dedup();
            let of_group = self.by_row.1.iter().map(|x| p.binary_search(x).unwrap() as u32).collect();
            let ends = Runs::new(p.iter().map(|x| (x[0] as u32, 0, 0)).collect(), self.nblocks()).0;
            Pairs { of_group, ends, pattern: p.iter().map(|x| x[1]).collect() }
        })
    }
    pub fn nrows(&self) -> usize {
        self.by_row.0.len()
    }
    pub fn nblocks(&self) -> usize {
        self.by_block.0.len()
    }
    /// groups, pairs, patterns and their terms
    pub fn size(&self) -> [usize; 4] {
        [self.by_row.1.len(), self.pairs().pattern.len(), self.terms.len() + self.ends.len(), self.unit.len() + self.scaled.len()]
    }
    /// The values of all patterns.
    pub fn patterns(&self, coef: &[F], e: &[F]) -> Vec<F> {
        let mut t = Vec::with_capacity(self.terms.len() + self.ends.len());
        t.extend(self.terms.iter().map(|&[s, k, j]| {
            let j = j as usize;
            coef[s as usize]
                * if k == 3 { e[j] + (e[j + 1] + e[j + 2].muly()).muly() } else { (0..k).fold(e[j], |x, _| x.muly()) }
        }));
        let (mut a, mut b) = (0, 0);
        for &[u, v] in &self.ends {
            let mut s = self.unit[a..u as usize].iter().fold(F::ZERO, |s, x| s + t[*x as usize]);
            if b < v as usize {
                let mut w = Wide::zero();
                self.scaled[b..v as usize].iter().for_each(|x| w.acc(t[x[0] as usize].widek(x[1])));
                s += w.red();
            }
            (a, b) = (u as usize, v as usize);
            t.push(s);
        }
        t
    }
    /// The same for eight claims.
    pub fn patterns8(&self, coef: &[F8], e: &[F8]) -> Vec<F8> {
        let mut t = Vec::with_capacity(self.terms.len() + self.ends.len());
        t.extend(self.terms.iter().map(|&[s, k, j]| {
            let j = j as usize;
            coef[s as usize].mul(if k == 3 {
                e[j].add(e[j + 1].add(e[j + 2].muly()).muly())
            } else {
                (0..k).fold(e[j], |x, _| x.muly())
            })
        }));
        let (mut a, mut b) = (0, 0);
        for &[u, v] in &self.ends {
            let mut s = self.unit[a..u as usize].iter().fold(F8::zero(), |s, x| s.add(t[*x as usize]));
            if b < v as usize {
                let mut w = W8::zero();
                self.scaled[b..v as usize].iter().for_each(|x| w.fmak(t[x[0] as usize], V::splat64(x[1])));
                s = s.add(w.red());
            }
            (a, b) = (u as usize, v as usize);
            t.push(s);
        }
        t
    }
    /// Row by row, at the weights of the blocks and the values of the patterns.
    pub fn right(&self, blocks: &[Spread], patterns: &[Spread]) -> Vec<F> {
        self.by_row.sums(blocks, patterns, Wide::red)
    }
    /// The same for eight claims, added to o.
    pub fn right8(&self, blocks: &[F8], patterns: &[F8], o: &mut [F8]) {
        let mut i = 0;
        for (o, &e) in o.iter_mut().zip(&self.by_row.0) {
            if i < e as usize {
                let mut w = W8::zero();
                self.by_row.1[i..e as usize].iter().for_each(|g| w.fma(blocks[g[0] as usize], patterns[g[1] as usize]));
                (*o, i) = (o.add(w.red()), e as usize);
            }
        }
    }
    /// Block by block, at the weights of the rows.
    pub fn left(&self, rows: &[Spread], patterns: &[Spread]) -> Vec<F> {
        self.by_block.sums(rows, patterns, Wide::red)
    }
    /// The weights of the rows, summed for each pair (block, pattern).
    pub fn pair_weights(&self, rows: &[F]) -> Vec<F> {
        let (mut u, mut i) = (vec![F::ZERO; self.pairs().pattern.len()], 0);
        for (&e, x) in self.by_row.0.iter().zip(rows) {
            self.pairs().of_group[i..e as usize].iter().for_each(|&p| u[p as usize] += *x);
            i = e as usize;
        }
        u
    }
    pub fn left8(&self, pairs: &[F], patterns: &[F8], o: &mut [F8]) {
        let (mut i, pr) = (0, self.pairs());
        for (o, &e) in o.iter_mut().zip(&pr.ends) {
            let mut w = W8::zero();
            (i..e as usize).for_each(|j| w.fma(F8::all(&pairs[j]), patterns[pr.pattern[j] as usize]));
            (*o, i) = (o.add(w.red()), e as usize);
        }
    }
    /// The table on (s, word), at index 256 s + word, at the weights of rows and blocks.
    pub fn words(&self, rows: &[Spread], blocks: &[Spread]) -> Vec<F> {
        let mut w = self.by_pattern.sums(rows, blocks, |w| w);
        for (p, &[u, v]) in self.ends.iter().enumerate().rev() {
            let ([a, b], x) = (if p > 0 { self.ends[p - 1] } else { [0, 0] }, w[self.terms.len() + p]);
            self.unit[a as usize..u as usize].iter().for_each(|t| w[*t as usize].acc(x));
            if b < v {
                let x = x.red();
                self.scaled[b as usize..v as usize].iter().for_each(|t| w[t[0] as usize].acc(x.widek(t[1])));
            }
        }
        let mut o = vec![F::ZERO; NS * 256];
        for (x, &[s, k, j]) in w.iter().zip(&self.terms) {
            let (x, i) = (x.red(), s as usize * 256 + j as usize);
            let y = [x, x.muly(), x.muly().muly()];
            if k == 3 {
                (0..3).for_each(|l| o[i + l] += y[l]);
            } else {
                o[i] += y[k as usize];
            }
        }
        o
    }
}
impl Part {
    pub fn write(&self, o: &mut Vec<u64>) {
        put(o, &[self.kind as u64, self.kb as u64, self.row0 as u64, self.blocks.is_some() as u64]);
        put(o, &self.ids);
        put(o, self.blocks.as_deref().unwrap_or(&[]));
        put(o, &self.terms);
        put(o, &self.ends);
        put(o, &self.unit);
        put(o, &self.scaled);
        for r in [&self.by_row, &self.by_block, &self.by_pattern] {
            put(o, &r.0);
            put(o, &r.1);
        }
    }
    pub fn read(w: &mut &[u64]) -> Part {
        let h: Vec<usize> = get(w);
        let (ids, blocks) = (get(w), Some(get(w)).filter(|_| h[3] == 1));
        let (terms, ends, unit, scaled) = (get(w), get(w), get(w), get(w));
        let [by_row, by_block, by_pattern] = [0; 3].map(|_| Runs(get(w), get(w)));
        let (kind, pairs) = ([Kind::Flat, Kind::Local, Kind::Global][h[0]], OnceLock::new());
        Part { kind, kb: h[1], ids, row0: h[2], blocks, terms, ends, unit, scaled, by_row, by_block, by_pattern, pairs }
    }
}
/// The number of a pattern: a lone term is itself, and a sum is flagged.
fn intern(p: Vec<(u32, u64)>, sums: &mut Vec<Vec<(u32, u64)>>, of: &mut HashMap<Vec<(u32, u64)>, u32>, flag: u32) -> u32 {
    if p.len() == 1 && p[0].1 == 1 {
        return p[0].0;
    }
    flag | *of.entry(p).or_insert_with_key(|p| {
        sums.push(p.clone());
        sums.len() as u32 - 1
    })
}
/// The parts of a list of circuits. Their sum over the parts that name an id is that circuit's matrices.
pub fn compile(cs: &[&Circuit]) -> Vec<Part> {
    let mut out = vec![];
    let mut classes: HashMap<(usize, usize), Vec<&Circuit>> = HashMap::new();
    cs.iter().for_each(|c| classes.entry((c.kb, c.tb)).or_default().push(c));
    let mut classes: Vec<_> = classes.into_iter().collect();
    classes.sort_by_key(|c| c.0);
    for ((kb, tb), cs) in classes {
        fn main(c: &Circuit, s: usize) -> &Csr {
            if c.kb == 0 {
                &c.top[s]
            } else {
                &c.rep[s]
            }
        }
        assert!(cs.iter().all(|c| kb > 0 || c.rep.iter().all(|m| m.rows() == 0)));
        // the rows, by the set of circuits that have them at the same place
        let mut sets: HashMap<Vec<usize>, Vec<Row>> = HashMap::new();
        for s in 0..NS {
            for n in 0..cs.iter().map(|c| main(c, s).rows()).max().unwrap() {
                let mut l: Vec<&Circuit> =
                    cs.iter().copied().filter(|c| n < main(c, s).rows() && !main(c, s).row(n).is_empty()).collect();
                while let Some(c) = l.first() {
                    let row = main(c, s).row(n);
                    let (same, rest): (Vec<&Circuit>, _) = l.iter().partition(|d| main(d, s).row(n) == row);
                    sets.entry(same.iter().map(|d| d.id as usize).collect()).or_default().push((s, n, row));
                    l = rest;
                }
            }
        }
        // small common parts go back to their circuits
        for ids in sets.keys().filter(|k| k.len() > 1).cloned().collect::<Vec<_>>() {
            if sets[&ids].iter().map(|r| r.2.len()).sum::<usize>() * (ids.len() - 1) < 3000 {
                let rows = sets.remove(&ids).unwrap();
                ids.iter().for_each(|&i| sets.entry(vec![i]).or_default().extend(&rows));
            }
        }
        let mut sets: Vec<_> = sets.into_iter().collect();
        sets.sort_by(|a, b| a.0.cmp(&b.0));
        for (ids, rows) in sets {
            if kb == 0 {
                out.extend(Part::new(Kind::Flat, 0, &ids, &rows, &|_| true));
            } else {
                out.extend(Part::new(Kind::Local, kb, &ids, &rows, &|u| u as usize >= tb));
                out.extend(Part::new(Kind::Global, kb, &ids, &rows, &|u| (u as usize) < tb));
            }
        }
        // the rows after the copies, one part for each first row
        for c in cs.iter().filter(|_| kb > 0) {
            let mut bases: Vec<usize> = (0..NS).map(|s| c.base(s)).collect();
            bases.sort();
            bases.dedup();
            for b in bases {
                let of = |s: usize| (0..c.top[s].rows()).map(move |n| (s, b + n, c.top[s].row(n)));
                let rows: Vec<Row> = (0..NS).filter(|&s| c.base(s) == b).flat_map(of).collect();
                out.extend(Part::new(Kind::Flat, 0, &[c.id as usize], &rows, &|_| true));
            }
        }
    }
    out
}
