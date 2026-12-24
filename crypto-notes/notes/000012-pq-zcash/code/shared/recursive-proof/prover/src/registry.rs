//! The registry: circuits, their key, and the master table M at the weights of a claim.
use crate::block;
use crate::field::*;
use crate::hash::*;
use crate::matrix::*;
use crate::node::{Claim, Dims};
use crate::parts::*;
use crate::wide;
use std::collections::HashMap;

/// A circuit with the numbers that the key hashes beside it.
pub struct Line<'a> {
    pub rank: u64,
    pub slots: usize,
    pub iota: usize,
    pub circuit: &'a Circuit,
}
/// The block file: the narrow triple, the wide triple and the constants phi, psi.
pub fn block_file() -> Vec<u64> {
    let mut o = vec![];
    block::narrow().image(&mut o);
    wide::file(&mut o);
    o
}
/// BLAKE3 of the shape, the copies, the lists and the triples.
pub fn digest(c: &Circuit, wide_image: &[u64]) -> Dg {
    plain(bytes_of(&image(c, wide_image)))
}
/// The words that digest hashes.
pub fn image(c: &Circuit, wide_image: &[u64]) -> Vec<u64> {
    let mut o = c.sh.words_hashed();
    o.extend([c.kb as u64, c.tb as u64]);
    c.lists(false, &mut o);
    if c.sh.wide() {
        o.extend(wide_image);
    }
    block::narrow().image(&mut o);
    o
}
/// The registry key (section 4 of the page on the relations), for the circuits in this order.
pub fn key(lines: &[Line]) -> Dg {
    key_with(lines, &[])
}
/// The same, with the digests of the regions at the end.
pub fn key_with(lines: &[Line], regions: &[Dg]) -> Dg {
    let image = wide::image();
    let mut m = [&[1][..], &const_key("agg"), &image].concat();
    for l in lines {
        m.extend([l.circuit.id, l.rank, l.rank, l.slots as u64, l.iota as u64]);
        let mut words = self::image(l.circuit, &image);
        if let Some(g) = l.circuit.sh.ring.filter(|g| !g.lane()) {
            words.extend(regions[g.table].iter().chain(&[g.kc as u64]));
        }
        m.extend(plain(bytes_of(&words)));
    }
    if lines.iter().any(|l| l.circuit.sh.ring.is_some_and(|g| g.lane())) {
        m.extend(regions.concat());
    }
    blake2b(u64::from_le_bytes(*b"pqreg\0\0\0"), &m)
}

/// The compiled matrices of all circuits.
pub struct Registry {
    pub parts: Vec<Part>,
}
impl Registry {
    pub fn new(circuits: &[&Circuit]) -> Registry {
        Registry { parts: compile(circuits) }
    }
    /// The extension of M at a point: rows, blocks, words, matrix number and id.
    pub fn eval(&self, d: Dims, point: &[F]) -> F {
        self.value(&Claim::Point(d, point.to_vec()))
    }
    /// The decider, on the words of an accumulator.
    pub fn decide(&self, d: Dims, acc: &[u64]) -> bool {
        let a = elems(acc);
        acc.len() == d.words() && self.eval(d, &a[..d.point()]) == a[d.point()]
    }
    /// The true value of a claim. It is summed block by block, since blocks are fewer than rows.
    pub fn value(&self, c: &Claim) -> F {
        let mut w = Weights::new(self, c);
        let (parts, rows) = (std::mem::take(&mut w.parts), w.rows.clone());
        let span = |f: fn(&Part) -> Option<(usize, usize)>| self.reach_of(&parts, f);
        let (mut er, mut eb) =
            (EqTables::new(rows.clone(), span(Part::row_span)), EqTables::new(w.blocks.clone(), span(Part::block_span)));
        let mut sum = F::ZERO;
        for (p, coef) in &parts {
            let p = &self.parts[*p];
            let (k, n) = (p.block_shift(), p.left(er.rows(p).1, &Spread::all(&p.patterns(coef, &w.words))));
            sum += dot(&n, eb.blocks(p).0) * eq_points(&rows[..k], &w.blocks[..k]);
        }
        sum + self.rights(vec![w])[0].value()
    }
    /// The compiled matrices as words, for a fast start.
    pub fn to_words(&self) -> Vec<u64> {
        let mut o = vec![];
        self.parts.iter().for_each(|p| p.write(&mut o));
        o
    }
    pub fn from_words(mut w: &[u64]) -> Registry {
        let mut parts = vec![];
        while !w.is_empty() {
            parts.push(Part::read(&mut w));
        }
        Registry { parts }
    }
    /// M times the weights on blocks, words, matrices and ids, for each claim.
    pub fn rights(&self, w: Vec<Weights>) -> Vec<Right> {
        let mut out: Vec<Right> = w.into_iter().map(|w| Right { w, v: vec![], low: vec![F::ZERO; 256] }).collect();
        for r in &mut out {
            let eb = r.w.first_blocks();
            for &(t, c) in &r.w.triples {
                let n = if t == 0 { block::right_mul(c, &eb, &r.w.words) } else { wide::right(c, &eb, &r.w.words) };
                add(&mut r.v, Stretch::plain(n));
            }
        }
        for group in lanes(&out.iter().map(|r| &r.w).collect::<Vec<_>>()) {
            if let [i] = group[..] {
                let r = &mut out[i];
                let mut eq = EqTables::new(r.w.blocks.clone(), self.reach(&r.w, Part::block_span));
                for (p, coef) in &r.w.parts {
                    let p = &self.parts[*p];
                    let n = p.right(&eq.blocks(p).1, &Spread::all(&p.patterns(coef, &r.w.words)));
                    add(&mut r.v, Stretch::rows(p, n, &r.w.blocks));
                }
                continue;
            }
            let w: Vec<&Weights> = group.iter().map(|&i| &out[i].w).collect();
            let point: Vec<F8> = (0..w[0].blocks.len()).map(|b| across(&w, |w| w.blocks[b])).collect();
            let (words, mut tables, mut sums) = (words8(&w), HashMap::new(), LaneSums::default());
            for (k, (p, _)) in w[0].parts.iter().enumerate() {
                let p = &self.parts[*p];
                let t = p.patterns8(&coefs8(&w, k), &words);
                let shift = p.block_shift();
                let o = sums.room(p, p.row_span().map(|_| p.row0), p.nrows());
                let reach = || eq_lanes(&point[shift..], self.reach(w[0], Part::block_span)[shift]);
                match &p.blocks {
                    None => p.right8(tables.entry(shift).or_insert_with(reach), &t, o),
                    Some(b) => p.right8(&eq_lanes_at(&point[shift..], b), &t, o),
                };
            }
            for (p, shared, n) in sums.0 {
                for (&i, n) in group.iter().zip(split(&n, group.len())) {
                    let r = &mut out[i];
                    let s = Stretch::rows(p, n, &r.w.blocks);
                    add(&mut r.v, Stretch { start: if shared { 0 } else { s.start }, ..s });
                }
            }
        }
        for r in &mut out {
            r.v.iter().for_each(|s| s.low(&r.w.rows_high, &mut r.low));
        }
        out
    }
    /// For each shift, the length of the table of eq that serves the parts of w.
    pub fn reach(&self, w: &Weights, span: fn(&Part) -> Option<(usize, usize)>) -> [usize; 9] {
        self.reach_of(&w.parts, span)
    }
    pub fn reach_of(&self, parts: &[(usize, Vec<F>)], span: fn(&Part) -> Option<(usize, usize)>) -> [usize; 9] {
        let mut n = [0; 9];
        parts.iter().filter_map(|p| span(&self.parts[p.0])).for_each(|(shift, end)| n[shift] = n[shift].max(end));
        n
    }
}
/// Tables longer than this are not shared between parts.
const SHARED: usize = 1 << 16;
impl Part {
    pub fn row_shift(&self) -> usize {
        if self.kind == Kind::Flat {
            0
        } else {
            self.kb
        }
    }
    pub fn block_shift(&self) -> usize {
        if self.kind == Kind::Local {
            self.kb
        } else {
            0
        }
    }
    /// The shift and the end of the part's rows, if they come from a shared table.
    pub fn row_span(&self) -> Option<(usize, usize)> {
        Some((self.row_shift(), self.row0 + self.nrows())).filter(|x| x.1 <= SHARED)
    }
    pub fn block_span(&self) -> Option<(usize, usize)> {
        self.blocks.is_none().then(|| (self.block_shift(), self.nblocks()))
    }
}
/// eq at one point, for the rows or blocks of parts.
pub struct EqTables {
    point: Vec<F>,
    reach: [usize; 9],
    shared: [Option<(Vec<F>, Vec<Spread>)>; 9],
    own: (Vec<F>, Vec<Spread>),
}
impl EqTables {
    pub fn new(point: Vec<F>, reach: [usize; 9]) -> EqTables {
        EqTables { point, reach, shared: Default::default(), own: Default::default() }
    }
    fn both(v: Vec<F>) -> (Vec<F>, Vec<Spread>) {
        let s = Spread::all(&v);
        (v, s)
    }
    fn shared(&mut self, shift: usize, from: usize) -> (&[F], &[Spread]) {
        let t = self.shared[shift].get_or_insert_with(|| Self::both(eq_prefix(&self.point[shift..], F::ONE, self.reach[shift])));
        (&t.0[from..], &t.1[from..])
    }
    fn at(&mut self, shift: usize, idx: impl Iterator<Item = usize>, end: usize) -> (&[F], &[Spread]) {
        let p = &self.point[shift..];
        let (l, h) = (eq_table(&p[..8], F::ONE), eq_prefix(&p[8..], F::ONE, end.div_ceil(256)));
        self.own = Self::both(idx.map(|i| l[i & 255] * h[i >> 8]).collect());
        (&self.own.0, &self.own.1)
    }
    pub fn rows(&mut self, p: &Part) -> (&[F], &[Spread]) {
        match p.row_span() {
            Some((shift, _)) => self.shared(shift, p.row0),
            None => self.at(p.row_shift(), p.row0..p.row0 + p.nrows(), p.row0 + p.nrows()),
        }
    }
    pub fn blocks(&mut self, p: &Part) -> (&[F], &[Spread]) {
        match &p.blocks {
            None => self.shared(p.block_shift(), 0),
            Some(b) => self.at(p.block_shift(), b.iter().map(|&u| u as usize), *b.last().unwrap() as usize + 1),
        }
    }
}
/// The first n entries of eq, for eight points at once.
fn eq_lanes(point: &[F8], n: usize) -> Vec<F8> {
    let mut t = vec![F8::all(&F::ONE)];
    for (b, x) in point.iter().enumerate().rev() {
        let two = |e: &F8| {
            let p = e.mul(*x);
            [e.add(p), p]
        };
        t = t.iter().flat_map(two).take(n.div_ceil(1 << b).max(1)).collect();
    }
    t.resize(n, F8::zero());
    t
}
fn eq_lanes_at(point: &[F8], idx: &[u32]) -> Vec<F8> {
    let (l, h) = (eq_lanes(&point[..8], 256), eq_lanes(&point[8..], (*idx.last().unwrap() as usize >> 8) + 1));
    idx.iter().map(|&i| l[i as usize & 255].mul(h[i as usize >> 8])).collect()
}
fn across(w: &[&Weights], f: impl Fn(&Weights) -> F) -> F8 {
    F8::from_fn(|l| w.get(l).map_or(F::ZERO, |w| f(w)))
}
pub fn words8(w: &[&Weights]) -> Vec<F8> {
    (0..256).map(|j| across(w, |w| w.words[j])).collect()
}
/// The coefficients of part number k in each claim's list.
pub fn coefs8(w: &[&Weights], k: usize) -> Vec<F8> {
    (0..NS).map(|s| across(w, |w| w.parts[k].1[s])).collect()
}
/// The first n lanes, as lists.
pub fn split(v: &[F8], n: usize) -> Vec<Vec<F>> {
    let mut o = vec![vec![F::ZERO; v.len()]; n];
    for (k, c) in v.chunks(8).enumerate() {
        let t: [[F; 8]; 8] = std::array::from_fn(|i| c.get(i).map_or([F::ZERO; 8], |x| x.un()));
        for (l, o) in o.iter_mut().enumerate() {
            o[8 * k..].iter_mut().zip(&t).for_each(|(o, t)| *o = t[l]);
        }
    }
    o
}
/// Vectors for eight claims, summed over the parts of one kind before they are split: (a part, whether it stands for several, the sum).
#[derive(Default)]
pub struct LaneSums<'a>(pub Vec<(&'a Part, bool, Vec<F8>)>);
impl<'a> LaneSums<'a> {
    /// Room for n entries: at a place in the sum of p's kind, or else in a vector of its own.
    pub fn room(&mut self, p: &'a Part, at: Option<usize>, n: usize) -> &mut [F8] {
        let like = |s: &(&Part, bool, Vec<F8>)| at.is_some() && s.1 && (s.0.kind, s.0.kb) == (p.kind, p.kb);
        let i = self.0.iter().position(like).unwrap_or_else(|| {
            self.0.push((p, at.is_some(), vec![]));
            self.0.len() - 1
        });
        let (s, at) = (&mut self.0[i].2, at.unwrap_or(0));
        s.resize(s.len().max(at + n), F8::zero());
        &mut s[at..at + n]
    }
}
/// Groups of up to eight claims on the same parts, to be run in lanes. Fewer than three run alone.
pub fn lanes(w: &[&Weights]) -> Vec<Vec<usize>> {
    let mut by: HashMap<(usize, Vec<usize>), Vec<usize>> = HashMap::new();
    for (i, w) in w.iter().enumerate().filter(|w| !w.1.parts.is_empty()) {
        by.entry((w.blocks.len(), w.parts.iter().map(|p| p.0).collect())).or_default().push(i);
    }
    let cut = |c: &[usize]| if c.len() < 3 { c.iter().map(|&i| vec![i]).collect() } else { vec![c.to_vec()] };
    by.values().flat_map(|v| v.chunks(8).flat_map(cut)).collect()
}

/// The weights of a claim, as a product of short tables.
pub struct Weights {
    /// the point on the rows, if the claim reads glue
    pub rows: Vec<F>,
    /// on the low eight bits of the row, and on the others
    pub rows_low: Vec<F>,
    pub rows_high: Vec<F>,
    /// the point on the blocks, or else a table on the first 64
    pub blocks: Vec<F>,
    pub table: Option<Vec<F>>,
    pub words: Vec<F>,
    /// the weights on (s, id), from this index on
    pub sel: (usize, Vec<F>),
    /// the triples (0 narrow, 1 wide) and the parts that the claim reads, with their coefficients
    pub triples: Vec<(usize, [F; 3])>,
    pub parts: Vec<(usize, Vec<F>)>,
}
impl Weights {
    pub fn new(r: &Registry, c: &Claim) -> Weights {
        let eq = |p: &[F]| eq_table(p, F::ONE);
        let (rows_low, rows_high, blocks, table, words, sel) = match c {
            Claim::Point(d, p) => {
                let o = d.ng + d.nb;
                (eq(&p[..8]), eq(&p[8..d.ng]), p[d.ng..o].to_vec(), None, eq(&p[o..o + 8]), (0, eq(&p[o + 8..])))
            }
            Claim::Bits { wide, rows, z, alpha, ell, s } => {
                let high = if *wide { eq(&rows[8..]) } else { lagrange(*z, 6) };
                (
                    eq(&rows[..8]),
                    high,
                    vec![],
                    Some(s.clone()),
                    eq(ell),
                    (3 * *wide as usize, vec![*alpha, *alpha * *alpha, F::ONE]),
                )
            }
            Claim::Glue { id, coef, rows, cols } => {
                (eq(&rows[..8]), eq(&rows[8..]), cols[8..].to_vec(), None, eq(&cols[..8]), (NS * *id as usize, coef.clone()))
            }
        };
        let at = |i: usize| i.checked_sub(sel.0).and_then(|i| sel.1.get(i)).copied().unwrap_or(F::ZERO);
        let triples = (0..2).map(|t| (t, [0, 1, 2].map(|k| at(3 * t + k)))).filter(|t| t.1 != [F::ZERO; 3]).collect();
        let coef = |p: &Part| -> Vec<F> { (0..NS).map(|s| p.ids.iter().fold(F::ZERO, |a, i| a + at(NS * i + s))).collect() };
        let parts = r.parts.iter().map(coef).enumerate().filter(|p| p.1.iter().any(|x| !x.is_zero())).collect();
        let rows = match c {
            Claim::Point(d, p) => p[..d.ng].to_vec(),
            Claim::Glue { rows, .. } => rows.clone(),
            _ => vec![],
        };
        Weights { rows, rows_low, rows_high, blocks, table, words, sel, triples, parts }
    }
    /// The weights of the first 64 blocks, which stand for bits at id 0.
    pub fn first_blocks(&self) -> Vec<F> {
        self.table.clone().unwrap_or_else(|| eq_prefix(&self.blocks, F::ONE, 64))
    }
}
/// The vector with n[i] el[c] at index (start + i) el.len() + c, or with n[i] at index at[i].
pub struct Stretch {
    el: Vec<F>,
    start: usize,
    n: Vec<F>,
    at: Option<Vec<u32>>,
}
impl Stretch {
    pub fn plain(n: Vec<F>) -> Stretch {
        Stretch { el: vec![F::ONE], start: 0, n, at: None }
    }
    /// The copy factors of a part, given the point on the other side.
    fn copies(p: &Part, other: &[F]) -> Vec<F> {
        eq_table(&other[..p.block_shift()], F::ONE)
    }
    /// A vector on the rows of p, given the point on the blocks.
    fn rows(p: &Part, n: Vec<F>, blocks: &[F]) -> Stretch {
        let el = if p.kind == Kind::Global { vec![F::ONE; 1 << p.kb] } else { Stretch::copies(p, blocks) };
        Stretch { el, start: p.row0, n, at: None }
    }
    /// A vector on the blocks of p, given the point on the rows.
    pub fn blocks(p: &Part, n: Vec<F>, rows: &[F]) -> Stretch {
        Stretch { el: Stretch::copies(p, rows), start: 0, n, at: p.blocks.clone() }
    }
    /// o[l] += sum_h u[h] v[256 h + l]
    pub fn low(&self, u: &[F], o: &mut [F]) {
        let k = self.el.len();
        let (q, mut col) = (256 / k, vec![F::ZERO; 256 / k]);
        if let Some(at) = &self.at {
            at.iter().zip(&self.n).for_each(|(&i, x)| col[i as usize % q] += *x * u[i as usize / q]);
        } else if q < 8 {
            self.n.iter().enumerate().for_each(|(i, x)| col[i % q] += *x * u[(self.start + i) / q]);
        } else {
            let mut w = vec![W8::zero(); q / 8];
            for (c, u) in self.n.chunks(q).zip(&u[self.start / q..]) {
                w.iter_mut().zip(c.chunks(8)).for_each(|(w, c)| w.fma(F8::load_n(c), F8::all(u)));
            }
            col = w.iter().flat_map(|w| w.red().un()).collect();
        }
        for (o, a) in o.chunks_mut(k).zip(col) {
            o.iter_mut().zip(&self.el).for_each(|(o, e)| *o += if k == 1 { a } else { a * *e });
        }
    }
    /// o[h] += sum_l e[l] v[256 h + l]
    pub fn high(&self, e: &[F], o: &mut [F]) {
        let f: Vec<F> = e.chunks(self.el.len()).map(|c| dot(c, &self.el)).collect();
        let q = f.len();
        if let Some(at) = &self.at {
            return at.iter().zip(&self.n).for_each(|(&i, x)| o[i as usize / q] += *x * f[i as usize % q]);
        }
        let f = F8::pack(&f);
        for (o, c) in o[self.start / q..].iter_mut().zip(self.n.chunks(q)) {
            let mut w = W8::zero();
            c.chunks(8).zip(&f).for_each(|(c, f)| w.fma(F8::load_n(c), *f));
            *o += w.sum();
        }
    }
}
/// Adds s to a list, into a member with the same copy factors if the two lie near the start.
pub fn add(v: &mut Vec<Stretch>, s: Stretch) {
    let near = |s: &Stretch| s.at.is_none() && s.start + s.n.len() <= SHARED;
    match v.iter_mut().find(|t| near(t) && near(&s) && t.start <= s.start && t.el == s.el) {
        Some(t) => {
            let o = s.start - t.start;
            t.n.resize(t.n.len().max(o + s.n.len()), F::ZERO);
            t.n[o..].iter_mut().zip(&s.n).for_each(|(a, b)| *a += *b);
        }
        None => v.push(s),
    }
}
/// A claim's weights, the vector on the rows that they give, and its sum over the high bits.
pub struct Right {
    pub w: Weights,
    pub v: Vec<Stretch>,
    pub low: Vec<F>,
}
impl Right {
    pub fn value(&self) -> F {
        dot(&self.low, &self.w.rows_low)
    }
}
