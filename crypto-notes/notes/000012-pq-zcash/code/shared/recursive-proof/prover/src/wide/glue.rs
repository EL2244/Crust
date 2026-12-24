//! The glue of a wide circuit: its values on a table, eight copies at a time, and its zero check (W1).
use crate::field::*;
use crate::matrix::{Circuit, Csr, NS, S_DA, S_DB, S_DC};
use crate::simd::V;
use crate::verify::dot_weight;
use crate::wide::table::{transpose8, Tiles};

/// Lane l of a vector over eight copies holds this copy.
const fn copy_of(l: usize) -> usize {
    (l >> 1) + 4 * (l & 1)
}

/// An entry at a word of a copied block: twice the place of its first vector in the table, plus the parity of the word.
#[derive(Clone, Copy)]
struct Local {
    place: u32,
    /// the words of the value, if all are bits
    bits: u8,
    value: F,
}
const GENERAL: u8 = 255;

/// The repeated rows of one matrix: entries at copied blocks, and at the others.
#[derive(Default)]
struct Repeated {
    ends: Vec<u32>,
    local: Vec<Local>,
    shared: Csr,
}

/// A circuit, arranged for the wide prover. Without at least eight copies, all rows are plain, and kb = 3 only groups them.
pub struct Glue {
    pub kb: usize,
    rep: Vec<Repeated>,
    top: Vec<Csr>,
    /// positions 2 u + (j mod 2) that plain rows or shared entries read, after all those of the blocks that are not copied
    pub positions: Vec<u32>,
    /// the number of pairs (block without its copy bits, parity of the word)
    pub slots: usize,
    /// All entries, by the place in the weight table of L4 that they add to: (column, row, end of its terms). A term is a row
    /// of a matrix, numbered through all matrices, and a value from the list.
    targets: Vec<(u32, u8, u32)>,
    terms: Vec<(u32, u32)>,
    values: Vec<F>,
}

impl Glue {
    pub fn new(c: &Circuit) -> Glue {
        let (flat, rows) = (c.kb < 3, c.sh.rows);
        let kb = if flat { 3 } else { c.kb };
        assert!(kb <= 8);
        for (s, lead) in (0..3).map(|s| (s, 0)).chain((S_DA..NS).map(|s| (s, S_DC))) {
            assert_eq!(c.rep[s].rows(), c.rep[lead].rows(), "matrices of one constraint differ in their repeated rows");
        }
        let slots = if flat { 0 } else { (2 * Glue::blocks(c).div_ceil(1 << kb)).next_multiple_of(8) };
        let mut g =
            Glue { kb, rep: vec![], top: vec![], positions: vec![], slots, targets: vec![], terms: vec![], values: vec![F::ONE] };
        let (mut all, mut first, mut known) = (vec![], 0, std::collections::HashMap::from([(F::ONE.0, 0)]));
        g.positions.extend(0..2 * if flat { Glue::blocks(c) } else { c.tb }.next_multiple_of(4) as u32);
        let (dense, mut seen) = (g.positions.len() as u32, std::collections::HashMap::new());
        for s in 0..NS {
            let (mut rep, mut top) = (Repeated::default(), c.top[s].clone());
            if flat && c.rep[s].rows() > 0 {
                let mut all = vec![vec![]; c.rows(s)];
                c.entries(s, |r, col, v| all[r].push((col, *v)));
                top = Csr::default();
                all.iter().for_each(|r| top.push(r));
            }
            let mut shared = |col: u32| {
                let p = 2 * (col >> 8) + (col & 1);
                if p < dense {
                    return (slots as u32 + p, col as u8 >> 1);
                }
                let i = *seen.entry(p).or_insert_with(|| {
                    g.positions.push(p);
                    g.positions.len() - 1
                });
                ((slots + i) as u32, col as u8 >> 1)
            };
            for y in 0..if flat { 0 } else { c.rep[s].rows() } {
                let (local, rest): (Vec<_>, Vec<_>) = c.rep[s].row(y).iter().partition(|e| (e.0 >> 8) as usize >= c.tb);
                for &(col, value) in &local {
                    let (u, j) = ((col >> 8) as usize, (col & 255) as usize);
                    assert_eq!(u % (1 << kb), 0);
                    let place = (u >> 11) * (rows * 512 + 8) + (j >> 1) * 512 + (u & 2047) / 4;
                    let bits = if value.0.iter().all(|&x| x < 2) {
                        value.0[0] + 2 * value.0[1] + 4 * value.0[2]
                    } else {
                        GENERAL as u64
                    };
                    rep.local.push(Local { place: (2 * place + (j & 1)) as u32, bits: bits as u8, value });
                    all.push((((2 * (u >> kb) + (j & 1)) as u32, j as u8 >> 1), first + y as u32, value));
                }
                rep.ends.push(rep.local.len() as u32);
                rep.shared.push(&rest);
            }
            for (m, o) in [(&rep.shared, first), (&top, first + rep.ends.len() as u32)] {
                (0..m.rows()).for_each(|y| all.extend(m.row(y).iter().map(|e| (shared(e.0), o + y as u32, e.1))));
            }
            first += (rep.ends.len() + top.rows()) as u32;
            g.rep.push(rep);
            g.top.push(top);
        }
        all.sort_unstable_by_key(|e| (e.0 .0 / 8, e.0 .1, e.0 .0, e.1));
        for run in all.chunk_by(|a, b| a.0 == b.0) {
            for &(_, row, value) in run {
                let v = *known.entry(value.0).or_insert_with(|| {
                    g.values.push(value);
                    g.values.len() as u32 - 1
                });
                g.terms.push((row, v));
            }
            g.targets.push((run[0].0 .0, run[0].0 .1, g.terms.len() as u32));
        }
        g
    }
    fn rows(&self, s: usize) -> usize {
        self.rep[s].ends.len() + self.top[s].rows().div_ceil(1 << self.kb)
    }
    /// The last block that the glue reads, plus one.
    pub fn blocks(c: &Circuit) -> usize {
        let last = |m: &[Csr], k: usize| m.iter().flat_map(|x| &x.ent).map(|e| (e.0 >> 8) as usize + k).max().unwrap_or(0);
        last(&c.rep, 1 << c.kb).max(last(&c.top, 1)).max(c.tb).max(1)
    }

    /// Adds coef[s] e(row) M_s(row, column) to the weights of L4, where e = eq(point, .). add(column, row of the table, value)
    /// gets the entries at copied blocks without their factor for the copy.
    pub fn weigh(&self, coef: &[F], point: &[F], mut add: impl FnMut(usize, usize, F)) {
        let n = (0..NS).map(|s| self.rows(s)).max().unwrap();
        let (copy, high) = (eq_table(&point[..self.kb], F::ONE), eq_prefix(&point[self.kb..], F::ONE, n));
        let mut u = vec![];
        for s in 0..NS {
            let (rep, c) = (self.rep[s].ends.len(), F8::all(&coef[s]));
            u.extend(high[..rep].iter().map(|e| *e * coef[s]));
            let copy: Vec<F8> = F8::pack(&copy).iter().map(|e| e.mul(c)).collect();
            let top = high[rep..].iter().flat_map(|e| copy.iter().flat_map(|k| k.mul(F8::all(e)).un()));
            u.extend(top.take(self.top[s].rows()));
        }
        let mut first = 0;
        for &(col, row, end) in &self.targets {
            let (mut plain, mut sum) = (F::ZERO, Wide::zero());
            for &(y, v) in &self.terms[first..end as usize] {
                if v == 0 {
                    plain += u[y as usize];
                } else {
                    sum.acc(u[y as usize].wide(&self.values[v as usize]));
                }
            }
            add(col as usize, row as usize, plain + sum.red());
            first = end as usize;
        }
    }
}

/// The values w_s on one table.
struct Values<'a> {
    g: &'a Glue,
    base: *const V,
    /// for each matrix, the shared part of its repeated rows, and its plain rows
    shared: Vec<Vec<F>>,
    top: Vec<Vec<F>>,
}
impl<'a> Values<'a> {
    fn new(g: &'a Glue, t: &Tiles) -> Values<'a> {
        let eval = |m: &Csr| -> Vec<F> {
            let row = |y: usize| {
                let mut s = Wide::zero();
                m.row(y).iter().for_each(|e| s.acc(e.1.widek(t.get(e.0))));
                s.red()
            };
            (0..m.rows()).map(row).collect()
        };
        let used = |s: usize| s != 3;
        let shared = (0..NS).map(|s| if used(s) { eval(&g.rep[s].shared) } else { vec![] }).collect();
        let top = (0..NS).map(|s| if used(s) { eval(&g.top[s]) } else { vec![] }).collect();
        Values { g, base: t.row(0, 0), shared, top }
    }
    /// Row y of w_s, for copies 8 o to 8 o + 7.
    #[inline(always)]
    fn at(&self, s: usize, y: usize, o: usize) -> F8 {
        let rep = &self.g.rep[s];
        if y >= rep.ends.len() {
            let r = ((y - rep.ends.len()) << self.g.kb) + 8 * o;
            return F8::from_fn(|l| self.top[s].get(r + copy_of(l)).copied().unwrap_or(F::ZERO));
        }
        let mut v = F8::all(&self.shared[s][y]);
        let (mut w, mut general) = (W8::zero(), false);
        for e in &rep.local[if y == 0 { 0 } else { rep.ends[y - 1] as usize }..rep.ends[y] as usize] {
            let (a, b) = unsafe {
                let p = self.base.add((e.place >> 1) as usize + 2 * o);
                (*p, *p.add(1))
            };
            let x = if e.place & 1 == 0 { a.unpacklo64(b) } else { a.unpackhi64(b) };
            match e.bits {
                1 => v.0[0] = v.0[0].xor(x),
                2 => v.0[1] = v.0[1].xor(x),
                4 => v.0[2] = v.0[2].xor(x),
                GENERAL => {
                    w.fmak(F8::all(&e.value), x);
                    general = true;
                }
                m => (0..3).for_each(|l| v.0[l] = v.0[l].xor(x.mask64(0u8.wrapping_sub(m >> l & 1)))),
            }
        }
        if general {
            v.add(w.red())
        } else {
            v
        }
    }
}

/// The factors a, b, c of eight rows.
type Triple = [F8; 3];

/// Exchanges the lanes with the index of the array.
fn transpose(m: &[Triple; 8]) -> [Triple; 8] {
    let mut o = *m;
    for t in 0..3 {
        for l in 0..3 {
            let mut w: [V; 8] = std::array::from_fn(|i| m[i][t].0[l]);
            transpose8(&mut w);
            (0..8).for_each(|i| o[i][t].0[l] = w[i]);
        }
    }
    o
}

/// A lane of constraints a b + c. Row (i, l, g), low part first, is lane l of parts[i][g].
struct Lane {
    parts: Vec<Vec<Triple>>,
}
impl Lane {
    /// From the rows for eight copies at a time.
    fn new(kb: usize, rows: usize, f: impl Fn(usize, usize) -> Triple) -> Lane {
        let groups = rows.div_ceil(8).max(1);
        let mut parts: Vec<Vec<Triple>> = (0..1 << kb).map(|_| Vec::with_capacity(groups)).collect();
        for g in 0..groups {
            for o in 0..1 << (kb - 3) {
                let m = transpose(&std::array::from_fn(|i| if 8 * g + i < rows { f(8 * g + i, o) } else { [F8::zero(); 3] }));
                (0..8).for_each(|l| parts[8 * o + copy_of(l)].push(m[l]));
            }
        }
        Lane { parts }
    }
    /// When one part is left, its lanes become the parts.
    fn regroup(&mut self) {
        let mut parts: Vec<Vec<Triple>> = vec![vec![]; 8];
        for c in self.parts[0].chunks(8) {
            let m = transpose(&std::array::from_fn(|i| c.get(i).copied().unwrap_or([F8::zero(); 3])));
            (0..8).for_each(|l| parts[l].push(m[l]));
        }
        self.parts = parts;
    }
    /// The constant and the leading coefficient of a round on the low bit; low weighs pairs of parts, high lanes and groups.
    fn message(&self, low: &[F], high: &[F8]) -> [F; 2] {
        let mut h = [F::ZERO; 2];
        for (p, w) in self.parts.chunks(2).zip(low) {
            let (mut s, mut t) = (W8::zero(), W8::zero());
            for ((x, y), e) in p[0].iter().zip(&p[1]).zip(high) {
                s.fma(x[0].mul(x[1]).add(x[2]), *e);
                t.fma(x[0].add(y[0]).mul(x[1].add(y[1])), *e);
            }
            h = [h[0] + s.sum() * *w, h[1] + t.sum() * *w];
        }
        h
    }
    fn bind(&mut self, x: F) {
        let x = F8::all(&x);
        let fold = |p: &mut [Vec<Triple>]| {
            let mut o = std::mem::take(&mut p[0]);
            o.iter_mut().zip(&p[1]).for_each(|(u, v)| (0..3).for_each(|i| u[i] = u[i].fold(v[i], x)));
            o
        };
        self.parts = self.parts.chunks_mut(2).map(fold).collect();
    }
}

/// W1. r holds r_3.. and send(h_1, h_2) returns the challenge. Returns the challenges, the running value, and a, b, c of both lanes.
pub fn zero_check(g: &Glue, t: &Tiles, r: &[F], eta: F, send: &mut dyn FnMut(&[F]) -> F) -> (Vec<F>, F, [[F; 3]; 2]) {
    let (v, kb, octets) = (Values::new(g, t), g.kb, 1 << (g.kb - 3));
    let (mut y, mut claim) = (vec![], F::ZERO);
    let mut round = |h: [F; 2], y: &mut Vec<F>| {
        let r = r[y.len()];
        let h1 = (claim + h[0]) * r.inv() + h[1];
        let x = send(&[h1, h[1]]);
        claim = h[0] + x * (h1 + x * h[1]);
        y.push(x);
        x
    };
    // The sums of eight products on the grid {0, 1, infinity}^3 give the three rounds on their index.
    let rows = (S_DA..NS).chain([S_DC]).map(|s| g.rows(s)).max().unwrap();
    let at = |i: usize| (i & 1) + 3 * (i >> 1 & 1) + 9 * (i >> 2);
    let (copy, high) = (eq_table(&r[3..3 + kb], eta * eta), eq_prefix(&r[3 + kb..], F::ONE, rows));
    let mut grid = vec![F::ZERO; 27];
    for first in (0..rows).step_by(64) {
        let e: Vec<[F; 8]> =
            high[first..rows.min(first + 64)].iter().map(|e| std::array::from_fn(|i| e.mulk(dot_weight(i)))).collect();
        for o in 0..octets {
            let (mut s, mut p) = ([W8::zero(); 27], [[F8::zero(); 2]; 27]);
            for (y, e) in (first..).zip(&e) {
                for i in 0..8 {
                    p[at(i)] = [v.at(S_DA + i, y, o).mul(F8::all(&e[i])), v.at(S_DB + i, y, o)];
                }
                for i in 0..27 {
                    let u = if i >= 18 {
                        9
                    } else if i % 9 >= 6 {
                        3
                    } else {
                        (i % 3 == 2) as usize
                    };
                    if u > 0 {
                        p[i] = [p[i - u][0].add(p[i - 2 * u][0]), p[i - u][1].add(p[i - 2 * u][1])];
                    }
                    s[i].fma(p[i][0], p[i][1]);
                }
                s[0].fma(v.at(S_DC, y, o), F8::all(&e[0]));
            }
            let w = F8::from_fn(|l| copy[8 * o + copy_of(l)]);
            grid.iter_mut().zip(&s).for_each(|(g, s)| *g += dot8(&[s.red()], &[w]));
        }
    }
    for b in 0..3 {
        let mut h = [F::ZERO; 2];
        for (i, e) in eq_table(&r[b + 1..3], F::ONE).iter().enumerate() {
            h = [h[0] + *e * grid[at(2 * i)], h[1] + *e * grid[at(2 * i) + 2]];
        }
        let x = round(h, &mut y);
        grid = grid.chunks(3).map(|p| p[0] + x * (p[0] + p[1] + p[2] + x * p[2])).collect();
    }
    let e = eq_table(&y, F::ONE);
    let e: [[F8; 2]; 8] = std::array::from_fn(|i| [F8::all(&e[i].mulk(dot_weight(i))), F8::all(&e[i])]);
    let sums = Lane::new(kb, rows, |y, o| {
        let (mut a, mut b) = (W8::zero(), W8::zero());
        for i in 0..8 {
            a.fma(v.at(S_DA + i, y, o), e[i][0]);
            b.fma(v.at(S_DB + i, y, o), e[i][1]);
        }
        [a.red(), b.red(), v.at(S_DC, y, o).mul(e[0][0])]
    });
    let products = Lane::new(kb, (0..3).map(|s| g.rows(s)).max().unwrap(), |y, o| std::array::from_fn(|s| v.at(s, y, o)));
    drop(v);
    let (mut lanes, mu) = ([products, sums], [eta, eta * eta]);
    let (mut high, mut end) = (vec![], 3);
    while y.len() < r.len() {
        let b = y.len();
        if b == end {
            // the next variables index the parts; those above them index lanes and groups
            if b > 3 {
                lanes.iter_mut().for_each(Lane::regroup);
            }
            end = b + if b == 3 { kb } else { 3 };
            let groups = lanes.iter().map(|l| l.parts[0].len()).max().unwrap();
            high = F8::pack(&eq_prefix(&r[end.min(r.len())..], F::ONE, 8 * groups));
        }
        let low = eq_prefix(&r[b + 1..end.min(r.len())], F::ONE, 1 << (end - b - 1));
        let h = lanes.iter().zip(mu).fold([F::ZERO; 2], |s, (l, m)| {
            let h = l.message(&low, &high);
            [s[0] + m * h[0], s[1] + m * h[1]]
        });
        let x = round(h, &mut y);
        lanes.iter_mut().for_each(|l| l.bind(x));
    }
    (y, claim, lanes.map(|l| l.parts[0][0].map(|x| x.un()[0])))
}
