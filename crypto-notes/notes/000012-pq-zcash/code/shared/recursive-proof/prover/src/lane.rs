//! The bit lane: how the matrices of a region are evaluated, and the prover's rounds on the block index.
//! Segments of a region that have one shape form a unit, whose 2^kb members share their rows and XOR nodes.
use crate::bits8::*;
use crate::block::RW;
use crate::field::*;
use crate::product::{Left, Xl};
use crate::prove::{fold1, sum_msg};

/// ext: (node, then the flat node of each member)*; xs: (out, a, b). Row t of member c is at slot + (t << kb) + c.
#[derive(Clone, Default)]
pub struct Unit {
    pub kb: usize,
    pub slot: usize,
    pub c0: usize,
    pub c1: usize,
    pub xs: Vec<[u32; 3]>,
    pub rows: Vec<[u32; 3]>,
    pub ext: Vec<u32>,
}
/// The words that the members of a unit read at one place. Kind 0: one word for all members; 1: member c at p + 256 c; 2: listed.
/// e holds the ends of the cell's uses in sc (whole words), tl (mask and rotation) and bn (eight masks at a time).
#[derive(Clone)]
pub struct Cell {
    pub kind: u8,
    pub p: u32,
    pub e: [u32; 3],
}
#[derive(Clone, Default)]
pub struct Plan {
    pub nn: usize,
    pub base: usize,
    pub end: usize,
    pub s: usize,
    pub units: Vec<Unit>,
    pub cells: Vec<Cell>,
    pub lst: Vec<u32>,
    pub sc: Vec<u32>,
    pub tl: Vec<(u32, u32)>,
    pub tau: Vec<(u64, u8)>,
    pub bn: Vec<[u32; 8]>,
    pub bt: Vec<[u64; 8]>,
    pub bm: Vec<[u64; 8]>,
    /// the rows on three plain words: the slot of the first, and the places, eight rows at a time (the place after the last is zero)
    pub simple: (usize, Vec<[[u32; 8]; 3]>),
}
pub fn sum2(a: [F; 2], b: [F; 2]) -> [F; 2] {
    [a[0] + b[0], a[1] + b[1]]
}
/// The weights of the masks under given weights of row and column lanes: all lanes, each shared mask, each batch of masks.
pub struct Phi(F, Vec<F>, Vec<F8>);

/// A column point; the weights of blocks with 0 to 6 low bits summed out, and those of words; and the weight of each place
/// 256 block + word of the region, with a zero at the end.
pub struct Columns {
    y: Vec<F>,
    t: Vec<Vec<F>>,
    pub all: Vec<F>,
}
/// The committed words, as the rounds on blocks read them.
pub struct Words<'a> {
    pub w: &'a [u64],
    pub stride: usize,
    /// committed words in a block
    pub nw: usize,
    /// blocks from here on are zero
    pub used: usize,
}
impl Words<'_> {
    /// Word j of the blocks b..b + n, n <= 8.
    #[inline(always)]
    pub fn col(&self, b: usize, j: usize, n: usize) -> [u64; 8] {
        std::array::from_fn(|i| if i < n && b + i < self.used { self.w[(b + i) * self.stride + j] } else { 0 })
    }
}
/// The product lane's share of the rounds on blocks: its weights on one copy, the weights of the copies, and its value on each.
pub struct LaneClaim<'a> {
    pub xl: &'a Xl,
    pub left: Left,
    pub copies: (Vec<F>, Vec<F>),
}
impl Plan {
    fn rg(&self, c: usize, k: usize) -> std::ops::Range<usize> {
        (if c == 0 { 0 } else { self.cells[c - 1].e[k] as usize })..self.cells[c].e[k] as usize
    }
    fn at(&self, u: &Unit, t: usize) -> (usize, usize) {
        let q = u.slot + (t << u.kb);
        (self.base + q / RW, q % RW)
    }
    fn word(&self, c: &Cell, i: usize) -> usize {
        match c.kind {
            0 => c.p as usize,
            1 => c.p as usize + 256 * i,
            _ => self.lst[c.p as usize + i] as usize,
        }
    }
    /// For each of the three matrices, the weights that the rows put on their nodes at the row point x (8 + s coordinates or more),
    /// without the factor of the member.
    fn row_weights(&self, x: &[F]) -> [Vec<F>; 3] {
        let mut a = [0; 3].map(|_| vec![F::ZERO; self.nn.next_multiple_of(8)]);
        let eb = eq_prefix(&x[6..], F::ONE, 4 << self.s);
        for u in &self.units {
            let ej = eq_table(&x[u.kb..6], F::ONE);
            for (t, r) in u.rows.iter().enumerate() {
                let (b, j) = self.at(u, t);
                let e = ej[(j & 63) >> u.kb] * eb[4 * b + j / 64];
                (0..3).for_each(|k| a[k][r[k] as usize] += e);
            }
        }
        a
    }
    /// The simple rows, eight at a time: the index of their 64 rows, that of the eight among them, and their places.
    fn simple(&self) -> impl Iterator<Item = (usize, usize, &[[u32; 8]; 3])> {
        let at = |i: usize| (self.simple.0 / 8 + i, RW / 8);
        self.simple
            .1
            .iter()
            .enumerate()
            .map(move |(i, p)| (4 * (self.base + at(i).0 / at(i).1) + at(i).0 % at(i).1 / 8, at(i).0 % 8, p))
    }
    /// Their weights at the row point x, times k.
    fn simple_weights(&self, x: &[F], k: F) -> Vec<F8> {
        let (ej, eb) = (eq_table8(&x[..6], k), eq_prefix(&x[6..], F::ONE, 4 << self.s));
        self.simple().map(|(b, j, _)| ej[j].mul(F8::all(&eb[b]))).collect()
    }
    /// Their sum at the points x and y, which has the same weight on all lanes of the diagonal.
    fn simple_sum(&self, c: [F; 3], x: &[F], y: &Columns) -> F {
        let mut s = [W8::zero(); 3];
        for (p, e) in self.simple.1.iter().zip(self.simple_weights(x, F::ONE)) {
            (0..3).for_each(|k| s[k].fma(e, pick(&y.all, &p[k])));
        }
        dot(&c, &s.map(|s| s.sum()))
    }
    /// Carries weights from XOR nodes down to the sums of leaves.
    fn down(&self, mut a: Vec<F>, x: &[F]) -> Vec<F> {
        a[0] = F::ZERO;
        for u in &self.units {
            let lo = eq_table(&x[..u.kb], F::ONE);
            for n in u.xs.iter().rev() {
                let v = a[n[0] as usize];
                a[n[1] as usize] += v;
                a[n[2] as usize] += v;
            }
            for e in u.ext.chunks(1 + lo.len()) {
                let v = a[e[0] as usize];
                for (f, l) in e[1..].iter().zip(&lo) {
                    a[*f as usize] += v * *l;
                }
            }
        }
        a
    }
    /// The weights of the nodes, for coefficients c of the matrices.
    pub fn back(&self, c: [F; 3], x: &[F]) -> Vec<F> {
        let (mut a, c) = (self.row_weights(x), c.map(|c| F8::all(&c)));
        for i in (0..a[0].len()).step_by(8) {
            let mut s = W8::zero();
            (0..3).for_each(|k| s.fma(F8::load(&a[k][i..]), c[k]));
            s.red().store(&mut a[0][i..]);
        }
        self.down(std::mem::take(&mut a[0]), x)
    }
    /// The column weights of the cells of u, summed over its members.
    fn cell_columns(&self, u: &Unit, lo: &[F], y: &Columns) -> Vec<F> {
        let (k, e) = (eq_points(lo, &y.y[8..8 + lo.len()]), eq_table(lo, F::ONE));
        let one = |c: &Cell| {
            let p = c.p as usize;
            match c.kind {
                0 => y.all[p],
                1 => y.t[7][p & 255] * k * y.t[u.kb][p >> 8 >> u.kb],
                _ => {
                    let mut s = Wide::zero();
                    self.lst[p..].iter().zip(&e).for_each(|(q, e)| s.acc(y.all[*q as usize].wide(e)));
                    s.red()
                }
            }
        };
        self.cells[u.c0..u.c1].iter().map(one).collect()
    }
    /// The weights at the column point y (word 8, block s).
    pub fn columns(&self, y: &[F]) -> Columns {
        let mut t = vec![eq_table(&y[8..8 + self.s], F::ONE)];
        for k in 0..6 {
            t.push(t[k].chunks(2).map(|p| p[0] + p[1]).collect());
        }
        t.push(eq_table(&y[..8], F::ONE));
        let (mut all, ej) = (vec![F::ZERO; 256 * self.end + 1], F8::pack(&t[7]));
        for (o, e) in all.chunks_exact_mut(256).zip(&t[0]).skip(self.base) {
            o.chunks_mut(8).zip(&ej).for_each(|(o, j)| j.mul(F8::all(e)).store(o));
        }
        Columns { y: y.to_vec(), t, all }
    }
    fn whole(&self, c: usize, a: &[F]) -> F {
        self.sc[self.rg(c, 0)].iter().fold(F::ZERO, |s, n| s + a[*n as usize])
    }
    /// Whether the cell has whole-word uses only.
    fn plain(&self, c: usize) -> bool {
        self.rg(c, 1).len() + self.rg(c, 2).len() == 0
    }
    fn dense(&self, c: usize, a: &[F]) -> Plane {
        let mut d = plane0();
        for b in self.rg(c, 2) {
            scatter(&mut d, prepare(pick(a, &self.bn[b])), &self.bt[b]);
        }
        finish(&mut d);
        d
    }
    /// The matrix with rows and columns summed out down to their lanes, at index row lane + 64 column lane; a = back(c, x).
    pub fn lanes(&self, c: [F; 3], a: &[F], x: &[F], y: &Columns) -> Vec<F> {
        let (mut w, mut id, mut g0) = (vec![Wide::zero(); self.tau.len()], Wide::zero(), [W8::zero(); 8]);
        for u in &self.units {
            for (c, v) in (u.c0..u.c1).zip(self.cell_columns(u, &x[..u.kb], y)) {
                id.acc(self.whole(c, a).wide(&v));
                for e in &self.tl[self.rg(c, 1)] {
                    w[e.0 as usize].acc(a[e.1 as usize].wide(&v));
                }
                if !self.rg(c, 2).is_empty() {
                    let (d, v) = (self.dense(c, a), F8::all(&v));
                    for g in 0..8 {
                        g0[g].fma(d[g], v);
                    }
                }
            }
        }
        let mut g = vec![plane0(); 64];
        g[0] = g0.map(|x| x.red());
        add_masked(&mut g[0], !0, F8::all(&(id.red() + self.simple_sum(c, x, y))));
        for (t, w) in self.tau.iter().zip(&w) {
            add_masked(&mut g[t.1 as usize], t.0, F8::all(&w.red()));
        }
        let mut o = vec![F::ZERO; 4096];
        for r in 0..64 {
            for (l, e) in unplane(&g[r]).enumerate() {
                o[(l + r) % 64 + 64 * l] = e;
            }
        }
        o
    }
    pub fn phi(&self, lr: &[F], lc: &[F]) -> Phi {
        let le: Vec<F> = (0..4096).map(|i| lc[i % 64] * lr[(i % 64 + i / 64) % 64]).collect();
        let m = plane(|l| le[l]).map(prepare);
        let masked = |&(mut m, r): &(u64, u8)| {
            let mut s = F::ZERO;
            while m != 0 {
                s += le[64 * r as usize + m.trailing_zeros() as usize];
                m &= m - 1;
            }
            s
        };
        let batch = |w: &[u64; 8]| {
            let mut s = acc0();
            gather(&mut s, &m, w);
            gathered(&s)
        };
        Phi(masked(&(!0, 0)), self.tau.iter().map(masked).collect(), self.bm.iter().map(batch).collect())
    }
    fn cell_weight(&self, c: usize, a: &[F], ph: &Phi) -> F {
        let mut s = self.whole(c, a).wide(&ph.0);
        for e in &self.tl[self.rg(c, 1)] {
            s.acc(a[e.1 as usize].wide(&ph.1[e.0 as usize]));
        }
        let r = self.rg(c, 2);
        if r.is_empty() {
            return s.red();
        }
        let mut v = W8::zero();
        for b in r {
            v.fma(pick(a, &self.bn[b]), ph.2[b]);
        }
        s.red() + v.sum()
    }
    /// The matrix at the row point x and the column point y, under the lane weights of ph.
    pub fn eval(&self, c: [F; 3], x: &[F], y: &Columns, ph: &Phi) -> F {
        let (a, mut s, mut id) = (self.back(c, x), Wide::zero(), Wide::zero());
        for u in &self.units {
            for (c, v) in (u.c0..u.c1).zip(self.cell_columns(u, &x[..u.kb], y)) {
                if self.plain(c) {
                    id.acc(self.whole(c, &a).wide(&v));
                } else {
                    s.acc(self.cell_weight(c, &a, ph).wide(&v));
                }
            }
        }
        s.red() + (id.red() + self.simple_sum(c, x, y)) * ph.0
    }
    /// For each matrix, the weights of the words, at index 256 block + word, at a row point and under lane weights.
    pub fn left(&self, x: &[F], ph: &Phi) -> [Vec<F>; 3] {
        let mut o = self.row_weights(x).map(|a| self.left_one(self.down(a, x), x, ph));
        for (p, e) in self.simple.1.iter().zip(self.simple_weights(x, ph.0)) {
            (0..3).for_each(|k| p[k].iter().zip(e.un()).for_each(|(p, e)| o[k][*p as usize] += e));
        }
        o.iter_mut().for_each(|o| o.truncate(256 * self.end));
        o
    }
    fn left_one(&self, a: Vec<F>, x: &[F], ph: &Phi) -> Vec<F> {
        let mut o = vec![F::ZERO; 256 * self.end + 1];
        for u in &self.units {
            let lo = eq_table(&x[..u.kb], F::ONE);
            for c in u.c0..u.c1 {
                let (v, q) = (self.cell_weight(c, &a, ph), &self.cells[c]);
                if q.kind == 0 {
                    o[q.p as usize] += v;
                } else {
                    for (i, l) in lo.iter().enumerate() {
                        o[self.word(q, i)] += v * *l;
                    }
                }
            }
        }
        o
    }
    /// The values of the rows of u, summed over its members with the weights eq(lo, .); v takes the values of the nodes.
    fn forward(&self, u: &Unit, c: &[F; 3], lo: &[F], y: &Columns, ph: &Phi, v: &mut [F]) -> Vec<F> {
        let w = self.cell_columns(u, lo, y);
        let all = w.chunks(8).flat_map(|w| F8::load_n(w).mul(F8::all(&ph.0)).un());
        for ((c, s), w) in (u.c0..u.c1).zip(all).zip(w.iter().copied()) {
            for n in &self.sc[self.rg(c, 0)] {
                v[*n as usize] += s;
            }
            for e in &self.tl[self.rg(c, 1)] {
                v[e.1 as usize] += w * ph.1[e.0 as usize];
            }
            for b in self.rg(c, 2) {
                for (n, e) in self.bn[b].iter().zip(F8::all(&w).mul(ph.2[b]).un()) {
                    v[*n as usize] += e;
                }
            }
        }
        let lo = eq_table(lo, F::ONE);
        for e in u.ext.chunks(1 + lo.len()) {
            let mut s = Wide::zero();
            for (f, l) in e[1..].iter().zip(&lo) {
                s.acc(v[*f as usize].wide(l));
            }
            v[e[0] as usize] = s.red();
        }
        for n in &u.xs {
            v[n[0] as usize] = v[n[1] as usize] + v[n[2] as usize];
        }
        let rows = |r: &[[u32; 3]]| {
            let mut s = W8::zero();
            (0..3).for_each(|k| s.fma(F8::all(&c[k]), F8::from_fn(|i| v[r.get(i).map_or(0, |r| r[k]) as usize])));
            s.red().un()
        };
        u.rows.chunks(8).flat_map(rows).take(u.rows.len()).collect()
    }
    /// The prover's sum rounds on the block index, for a table with 2^kc copies of the region: block u of copy n is block 2^kc u + n.
    /// x is the point of the zero check, lz the weights of the row lanes, mm the weights on the bits of an ordinary block, and val the
    /// value of each block's bit constraints under the weights of its rows. Returns the challenges, and the weights and the bits folded
    /// over the blocks, at index 256 lane + word.
    #[allow(clippy::too_many_arguments)]
    pub fn rounds(
        &self,
        kc: usize,
        c: [F; 3],
        x: &[F],
        lz: &[F],
        mm: &[F],
        mut val: Vec<F>,
        w: &Words,
        lane: Option<LaneClaim>,
        mut send: impl FnMut([F; 2]) -> F,
    ) -> (Vec<F>, Vec<F>, Vec<F>) {
        let (nb, nw, nv) = (x.len() - 8 - kc, w.nw, w.stride / 8);
        // from this many folded bits on, the folded bits of all columns are kept
        let kept = 6.max(kc + 3);
        let groups = w.used.div_ceil(1 << kept);
        assert!(kc <= 6 && nb >= self.s);
        let lr: Vec<Plane> = (0..64).map(|r| plane(|l| lz[(l + r) % 64])).collect();
        let halve = |v: &mut Vec<F8>, r: F8| {
            v.resize(v.len().div_ceil(2 * nv) * 2 * nv, F8::zero());
            for i in 0..v.len() / 2 {
                let o = i + i / nv * nv;
                v[i] = v[o].fold(v[o + nv], r);
            }
            v.truncate(v.len() / 2);
        };
        // the rounds on the copy: every weight is eq(., copy) times a weight on one copy
        let mut e = eq_table(&x[8..], F::ONE);
        val.resize(e.len(), F::ZERO);
        let (mut rs, mut copies) = (vec![], lane.as_ref().map(|l| l.copies.clone()));
        let mut own = val.clone();
        let mp: Vec<Plane> = (0..nw).map(|j| plane(|l| mm[256 * l + j]).map(prepare)).collect();
        let (b0, b1) = (self.base << kc, self.end << kc);
        let ordinary = mm.iter().any(|x| !x.is_zero());
        for (g, o) in val[b0..b1].chunks_mut(8).enumerate().filter(|_| ordinary) {
            let mut s = acc0();
            for j in 0..nw {
                gather(&mut s, &mp[j], &w.col(b0 + 8 * g, j, 8));
            }
            o.iter_mut().zip(gathered(&s).un()).for_each(|(o, v)| *o = v);
        }
        for _ in 0..kc {
            let r = send(copies.iter().fold(sum_msg(&e, &own), |h, p| sum2(h, sum_msg(&p.0, &p.1))));
            (e, own, val) = (fold1(&e, r), fold1(&own, r), fold1(&val, r));
            copies = copies.map(|p| (fold1(&p.0, r), fold1(&p.1, r)));
            rs.push(r);
        }
        e[self.base..self.end].fill(F::ZERO);
        let ec = eq_table(&rs, F::ONE);
        // ze: the words under the weights lz, which is all that whole-word uses read
        let l0: Vec<Plane> = ec.iter().map(|e| lr[0].map(|x| prepare(x.mul(F8::all(e))))).collect();
        let under = |b: &[u64], i: usize| {
            let mut s = acc0();
            b.chunks(w.stride).zip(&l0).for_each(|(b, m)| gather(&mut s, m, b[8 * i..8 * i + 8].try_into().unwrap()));
            gathered(&s)
        };
        let mut ze: Vec<F8> = w.w[..w.used * w.stride].chunks(w.stride << kc).flat_map(|b| (0..nv).map(move |i| under(b, i))).collect();
        let hi = eq_points(&x[8..8 + kc], &rs);
        let x = [&x[..8], &x[8 + kc..]].concat();
        let a = self.back(c.map(|k| k * hi), &x);
        // id: weights of whole-word uses. join[k]: dense weights that enter once k bits are folded; until then sm[k] has their sums.
        let mut id = vec![F::ZERO; self.end * w.stride + 1];
        for (p, e) in self.simple.1.iter().zip(self.simple_weights(&x, hi)) {
            for k in 0..3 {
                let at = |p: u32| (p as usize >> 8) * w.stride + (p as usize & 255);
                p[k].iter().zip(e.mul(F8::all(&c[k])).un()).for_each(|(p, e)| id[at(*p)] += e);
            }
        }
        id.pop();
        let mut join: Vec<Vec<(u32, Plane)>> = vec![vec![]; 7];
        let mut sm: Vec<(Vec<F>, Vec<F>)> = (0..7).map(|k| (eq_table(&x[..k], F::ONE), vec![F::ZERO; 1 << k])).collect();
        for u in &self.units {
            let n = 1usize << u.kb;
            let mut sums = vec![acc0(); (n << kc).div_ceil(8)];
            for c in u.c0..u.c1 {
                let q = &self.cells[c];
                if !self.rg(c, 0).is_empty() {
                    let v = self.whole(c, &a);
                    for i in 0..if q.kind == 0 { 1 } else { n } {
                        let p = self.word(q, i);
                        id[(p >> 8) * w.stride + (p & 255)] += if q.kind == 0 { v } else { v * sm[u.kb].0[i] };
                    }
                }
                if self.plain(c) {
                    continue;
                }
                let (mut d, mut m, mut r) = (self.dense(c, &a), [W8::zero(); 8], 0);
                let mut any = if self.rg(c, 2).is_empty() { 0 } else { !0u64 };
                for x in self.tl[self.rg(c, 1)].iter().map(Some).chain([None]) {
                    let t = x.map_or((0, 64), |x| self.tau[x.0 as usize]);
                    if t.1 != r {
                        for g in 0..8 {
                            if any >> (8 * g) & 255 != 0 {
                                m[g].fma(d[g], lr[r as usize][g]);
                                d[g] = F8::zero();
                            }
                        }
                        (r, any) = (t.1, 0);
                    }
                    if let Some(x) = x {
                        add_masked(&mut d, t.0, F8::all(&a[x.1 as usize]));
                        any |= t.0;
                    }
                }
                let m = m.map(|x| x.red());
                match q.kind {
                    0 => join[0].push((q.p, m)),
                    1 => {
                        let t = m.map(prepare);
                        for (g, s) in sums.iter_mut().enumerate() {
                            gather(s, &t, &w.col((q.p as usize >> 8 << kc) + 8 * g, q.p as usize & 255, n << kc));
                        }
                        join[u.kb].push((q.p >> 8 >> u.kb << 8 | q.p & 255, m));
                    }
                    _ => {
                        for i in 0..n {
                            let l = F8::all(&sm[u.kb].0[i]);
                            join[0].push((self.word(q, i) as u32, m.map(|x| x.mul(l))));
                        }
                    }
                }
            }
            let sums: Vec<F> = sums.iter().flat_map(|s| gathered(s).un()).collect();
            for (x, y) in sm[u.kb].1.iter_mut().zip(sums.chunks(1 << kc)) {
                *x += dot(y, &ec);
            }
        }
        let mut id = F8::pack(&id);
        let lane = lane.map(|l| (l.xl, l.left.scaled(copies.unwrap().0[0])));
        let mut gm = lane.as_ref().map_or(vec![], |x| x.0.gram(&x.1, &ec, w));
        let (mut cur, mut zd): (Vec<(u32, Plane)>, Vec<Plane>) = Default::default();
        for b in 0..=nb {
            // the bits of column j folded over the blocks so far: from the words while that is at most 2^kept blocks, then kept in zd
            let et: Vec<F8> = F8::pack(&eq_table(&rs[..(kc + b).min(kept)], F::ONE)).into_iter().map(prepare).collect();
            let zf = |q: usize, j: usize| {
                let mut s = plane0();
                for (g, t) in et.iter().enumerate() {
                    scatter(&mut s, *t, &transposed(&w.col((q << (b + kc)) + 8 * g, j, 1 << (b + kc))));
                }
                finish(&mut s);
                s
            };
            if b <= 6 {
                let k = F8::all(&sm[b].0[0]);
                cur.extend(join[b].drain(..).map(|x| if b > 0 { (x.0, x.1.map(|y| y.mul(k))) } else { x }));
            }
            if let (3, Some(x)) = (b, &lane) {
                cur.extend(x.0.folded(&x.1, &rs[kc..]));
            }
            if b + kc == kept {
                zd = (0..groups * nw).map(|i| zf(i / nw, i % nw)).collect();
            }
            if b == nb {
                break;
            }
            let key =
                |(i, x): (usize, &(u32, Plane))| ((x.0 >> 9 << 9 | (x.0 & 255) << 1 | x.0 >> 8 & 1) as u64) << 32 | i as u64;
            let mut ks: Vec<u64> = cur.iter().enumerate().map(key).collect();
            ks.sort_unstable();
            let pairs: Vec<&[u64]> = ks.chunk_by(|p, q| p >> 33 == q >> 33).collect();
            // (m0, m0 + m1) for a pair of blocks, a column and eight lanes
            let two = |g: &[u64], i: usize| {
                let mut m = [F8::zero(); 2];
                for k in g {
                    let x = cur[*k as u32 as usize].1[i];
                    m = [if k >> 32 & 1 == 0 { m[0].add(x) } else { m[0] }, m[1].add(x)];
                }
                m
            };
            zd.resize(zd.len().div_ceil(2 * nw) * 2 * nw, plane0());
            let mut s = [W8::zero(); 2];
            for g in &pairs {
                let (q, j) = (2 * (g[0] >> 41) as usize, (g[0] >> 33 & 255) as usize);
                let (u, v);
                let z = if b + kc < kept {
                    (u, v) = (zf(q, j), zf(q + 1, j));
                    [&u, &v]
                } else {
                    [&zd[q * nw + j], &zd[(q + 1) * nw + j]]
                };
                for i in 0..8 {
                    let m = two(g, i);
                    if g[0] >> 32 & 1 == 0 {
                        s[0].fma(m[0], z[0][i]);
                    }
                    s[1].fma(m[1], z[0][i].add(z[1][i]));
                }
            }
            for v in [&mut id, &mut ze] {
                v.resize(v.len().div_ceil(2 * nv) * 2 * nv, F8::zero());
            }
            for (p, q) in id.chunks(2 * nv).zip(ze.chunks(2 * nv)) {
                for i in 0..nv {
                    s[0].fma(p[i], q[i]);
                    s[1].fma(p[i].add(p[i + nv]), q[i].add(q[i + nv]));
                }
            }
            let mut h = sum2([s[0].sum(), s[1].sum()], sum_msg(&e, &val));
            let n = if gm.len() > 1 { 8 >> b } else { 0 };
            for p in (0..n).step_by(2) {
                h[0] += gm[p * n + p];
                h[1] += gm[p * n + p] + gm[p * n + p + 1] + gm[(p + 1) * n + p] + gm[(p + 1) * n + p + 1];
            }
            let r = send(sm.iter().skip(b + 1).fold(h, |h, p| sum2(h, sum_msg(&p.0, &p.1))));
            rs.push(r);
            let rv = F8::all(&r);
            if n > 0 {
                let (u, m) = (fold1(&gm, r), n / 2);
                let at = |i: usize, o: usize| u[(2 * (i / m) + o) * m + i % m];
                gm = (0..m * m).map(|i| at(i, 0) + r * (at(i, 0) + at(i, 1))).collect();
            }
            for p in sm.iter_mut().skip(b + 1) {
                *p = (fold1(&p.0, r), fold1(&p.1, r));
            }
            (e, val) = (fold1(&e, r), fold1(&val, r));
            halve(&mut id, rv);
            halve(&mut ze, rv);
            for i in 0..zd.len() / 2 {
                let o = i + i / nw * nw;
                for g in 0..8 {
                    zd[i][g] = zd[o][g].fold(zd[o + nw][g], rv);
                }
            }
            zd.truncate(zd.len() / 2);
            let mut next = vec![(0, plane0()); pairs.len()];
            for (g, o) in pairs.iter().zip(&mut next) {
                o.0 = (g[0] >> 33) as u32;
                for i in 0..8 {
                    let m = two(g, i);
                    o.1[i] = m[0].add(rv.mul(m[1]));
                }
            }
            cur = next;
        }
        let (mut m, mut z): (Vec<F>, _) = (mm.iter().map(|x| *x * e[0]).collect(), vec![F::ZERO; 1 << 14]);
        for (j, v) in id.iter().flat_map(|x| x.un()).enumerate().take(nw) {
            for (l, y) in unplane(&zd[j]).enumerate() {
                z[256 * l + j] = y;
                m[256 * l + j] += v * lz[l];
            }
        }
        for (j, v) in &cur {
            for (l, y) in unplane(v).enumerate() {
                m[256 * l + *j as usize] += y;
            }
        }
        (rs, m, z)
    }
}
/// One claim's part in the rounds of a fold on the row index: the sum over rows of eq(x, row) M(row; ph, y).
pub struct Rows<'a> {
    p: &'a Plan,
    ph: std::rc::Rc<Phi>,
    c: [F; 3],
    x: Vec<F>,
    y: Columns,
    v: Vec<F>,
    el: Vec<F>,
    rv: Vec<Vec<F>>,
    /// the values of the simple rows
    simple: Vec<F8>,
    r: Vec<F>,
    /// ps[k] covers the units with kb = k until round k, and ps[0] those that have joined
    pub ps: Vec<(Vec<F>, Vec<F>)>,
}
impl<'a> Rows<'a> {
    /// a = back(c, x); mu is the weight of the claim.
    pub fn new(p: &'a Plan, ph: std::rc::Rc<Phi>, c: [F; 3], x: &[F], y: Columns, a: &[F], mu: F) -> Rows<'a> {
        let start = |k: usize| {
            let e = eq_table(&x[..(k + 5) % 6 + 1], mu);
            let n = e.len();
            (e, vec![F::ZERO; n])
        };
        let (v, el, rv) = (vec![F::ZERO; p.nn], eq_prefix(&x[6..], F::ONE, 4 << p.s), vec![vec![]; p.units.len()]);
        let mut o = Rows { p, ph, c, x: x.to_vec(), y, v, el, rv, simple: vec![], r: vec![], ps: (0..7).map(start).collect() };
        o.join();
        let (k, mut n) = (c.map(|c| F8::all(&(c * o.ph.0))), [W8::zero(); 8]);
        for (b, j, q) in p.simple() {
            let mut s = W8::zero();
            (0..3).for_each(|i| s.fma(k[i], pick(&o.y.all, &q[i])));
            o.simple.push(s.red());
            n[j].fma(s.red(), F8::all(&o.el[b]));
        }
        o.ps[0].1.iter_mut().zip(n.iter().flat_map(|n| n.red().un())).for_each(|(x, n)| *x += n);
        let (t, y) = (&o.y.t, &o.y.y);
        for u in p.units.iter().filter(|u| u.kb > 0) {
            let (mut n, mut s) = (vec![Wide::zero(); 1 << u.kb], [Wide::zero(); 2]);
            for c in u.c0..u.c1 {
                let (w, q) = (p.cell_weight(c, a, &o.ph), &p.cells[c]);
                let k = q.p as usize;
                if q.kind < 2 {
                    let h = u.kb * q.kind as usize;
                    s[q.kind as usize].acc((w * t[7][k & 255]).wide(&t[h][k >> 8 >> h]));
                } else {
                    for (n, k) in n.iter_mut().zip(&p.lst[k..]) {
                        n.acc(w.wide(&o.y.all[*k as usize]));
                    }
                }
            }
            for e in u.ext.chunks(1 + n.len()) {
                for (n, f) in n.iter_mut().zip(&e[1..]) {
                    n.acc(a[e[0] as usize].wide(&o.v[*f as usize]));
                }
            }
            for ((x, n), e) in o.ps[u.kb].1.iter_mut().zip(n).zip(eq_table(&y[8..8 + u.kb], s[1].red())) {
                *x += n.red() + e + s[0].red();
            }
        }
        o
    }
    fn join(&mut self) {
        let (b, p) = (self.r.len(), self.p);
        let mut n = vec![Wide::zero(); 64 >> b];
        for (i, u) in p.units.iter().enumerate().filter(|u| u.1.kb == b) {
            self.rv[i] = p.forward(u, &self.c, &self.r, &self.y, &self.ph, &mut self.v);
            if b < 6 {
                for (t, v) in self.rv[i].iter().enumerate() {
                    let (q, j) = p.at(u, t);
                    n[(j & 63) >> b].acc(v.wide(&self.el[4 * q + j / 64]));
                }
            }
        }
        for (x, n) in self.ps[0].1.iter_mut().zip(n) {
            *x += n.red();
        }
    }
    pub fn msg(&self) -> [F; 2] {
        self.ps.iter().filter(|p| !p.0.is_empty()).fold([F::ZERO; 2], |h, p| sum2(h, sum_msg(&p.0, &p.1)))
    }
    /// After six rounds, ps is one pair over the remaining coordinates of x.
    pub fn fold(&mut self, r: F) {
        self.r.push(r);
        for p in &mut self.ps {
            *p = (fold1(&p.0, r), fold1(&p.1, r));
        }
        let b = self.r.len();
        if b > 6 {
            return;
        }
        self.ps[b] = Default::default();
        self.join();
        if b == 6 {
            let mut n = vec![Wide::zero(); self.el.len()];
            for (u, v) in self.p.units.iter().zip(&self.rv) {
                let e = eq_table(&self.r[u.kb..], F::ONE);
                for (t, v) in v.iter().enumerate() {
                    let (q, j) = self.p.at(u, t);
                    n[4 * q + j / 64].acc(v.wide(&e[(j & 63) >> u.kb]));
                }
            }
            let (e, mut last, mut s) = (eq_table8(&self.r, F::ONE), 0, W8::zero());
            for ((b, j, _), v) in self.p.simple().zip(&self.simple) {
                if b != last {
                    n[last].acc(s.wide());
                    (last, s) = (b, W8::zero());
                }
                s.fma(*v, e[j]);
            }
            n[last].acc(s.wide());
            self.ps = vec![(eq_table(&self.x[6..], self.ps[0].0[0]), n.iter().map(|x| x.red()).collect())];
        }
    }
}
