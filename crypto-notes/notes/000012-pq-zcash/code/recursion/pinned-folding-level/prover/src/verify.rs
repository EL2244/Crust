//! The verifier, written once over the circuit builder: a native check, or a circuit for recursion.
use crate::block;
use crate::circuit::{Circuit, Right};
use crate::commit::Format;
use crate::shape::*;
use crate::transcript::*;
use prover::block::{lagrange, J_IO};
use prover::circuit::{Count, Cx, Dv, Fv, In, Kv, Mode};
use prover::field::*;
use prover::hash::*;
use prover::verify::{dot, eq_at, eq_pt, eq_tab, fixed_r, fold, mle, powers, prod, slot_coef, vals, PadPos, P_SKIP, P_STAR};

/// Weights on the rows of a matrix: a point, or the Lagrange basis at z (with s_6(z)) over a point for the word.
#[derive(Clone)]
pub enum Row {
    Eq(Vec<Fv>),
    Skip(Vec<Fv>, Fv, Fv),
}
impl Row {
    pub fn table(&self, scale: F) -> Vec<F> {
        match self {
            Row::Eq(p) => eq_table(&vals(p), scale),
            Row::Skip(p, z, _) => {
                let e = eq_table(&vals(p), scale);
                lagrange(z.v).iter().flat_map(|l| e.iter().map(|y| *y * *l).collect::<Vec<_>>()).collect()
            }
        }
    }
}
/// Weights on the high part of a column: a point, or 64 values.
#[derive(Clone)]
pub enum High {
    Eq(Vec<Fv>),
    Slices(Vec<Fv>),
}
impl High {
    pub fn table(&self) -> Vec<F> {
        match self {
            High::Eq(p) => eq_table(&vals(p), F::ONE),
            High::Slices(s) => vals(s),
        }
    }
}
#[derive(Clone)]
pub struct Column {
    pub high: High,
    pub word: Vec<Fv>,
}
/// The claim v = sum over terms (i, j, k) of k rows[i]^T (c0 A + c1 B + c2 C) columns[j], with c the second part of rows[i].
/// right[i] is the matrix of rows[i] times the sum of its terms' columns, for the prover of the accumulation.
pub struct BlockClaim {
    pub rows: Vec<(Row, Vec<Fv>)>,
    pub columns: Vec<Column>,
    pub terms: Vec<(usize, usize, Fv)>,
    pub v: [Kv; 3],
    pub right: Vec<Vec<F>>,
}
/// The claim v = sum over slots s of coef[s] eq(row)^T M_s eq(column).
pub struct GlueClaim {
    pub coef: Vec<Fv>,
    pub row: Vec<Fv>,
    pub column: Column,
    pub v: [Kv; 3],
    pub right: Right,
}
pub struct Claims {
    pub block: BlockClaim,
    pub glue: GlueClaim,
    pub st: Dv,
}

/// What happens to the weights of pads: all are scaled, or pad p gets a weight.
enum Op {
    Scale(Fv),
    Add(usize, Fv),
}
/// The running claim t, and the pads in it. Variant L takes the pads before step 8 from cells.
struct Run<'a> {
    c: &'a mut Cx,
    tr: Transcript,
    rd: Rd<'a>,
    t: Fv,
    zk: bool,
    ops: Vec<Op>,
    next_pad: Box<dyn FnMut() -> usize>,
}
impl Run<'_> {
    fn elems(&mut self, n: usize) -> (Vec<Fv>, Fv) {
        let m = self.tr.elems(self.c, &mut self.rd, n);
        (m, self.tr.challenge())
    }
    fn pad(&mut self, w: impl FnOnce(&mut Cx) -> Fv) {
        if self.zk {
            let (p, w) = ((self.next_pad)(), w(self.c));
            self.ops.push(Op::Add(p, w));
        }
    }
    fn scale(&mut self, r: &Fv) {
        if self.zk {
            self.ops.push(Op::Scale(r.clone()));
        }
    }
    /// a round as in step 2, for the coordinate r of the old point
    fn eq_round(&mut self, r: &Fv) -> Fv {
        let (m, x) = self.elems(2);
        let (w1, w2) = (r.add(&x), self.c.mul_add(&x, &x, r));
        self.t = self.c.dot([(&w1, &m[0]), (&w2, &m[1])], &self.t);
        self.pad(|_| w1);
        self.pad(|_| w2);
        x
    }
    /// a plain round, with the message (h0, h2)
    fn plain_round(&mut self) -> Fv {
        let (m, r) = self.elems(2);
        let u = self.c.mul_add(&r, &m[1], &self.t.add(&m[1]));
        self.t = self.c.mul_add(&r, &u, &m[0]);
        r
    }
    fn padded_round(&mut self) -> Fv {
        let r = self.plain_round();
        self.scale(&r);
        self.pad(|c| c.cf(F::ONE));
        self.pad(|c| c.mul_add(&r, &r, &r));
        r
    }
    /// a cubic round, with the message (h0, h2, h3)
    fn cubic_round(&mut self) -> Fv {
        let (m, r) = self.elems(3);
        let w2 = self.c.mul_add(&r, &r, &r);
        let w3 = self.c.mul_add(&w2, &r, &w2);
        self.t = self.c.dot([(&r, &self.t), (&w2, &m[1]), (&w3, &m[2])], &m[0]);
        self.scale(&r);
        self.pad(|c| c.cf(F::ONE));
        self.pad(|_| w2);
        self.pad(|_| w3);
        r
    }
    /// step 3: the cross terms of the pads of products
    fn cross_terms(&mut self) -> Fv {
        if !self.zk {
            return Fv::default();
        }
        let (m, l) = self.elems(2);
        let u = self.c.mul_add(&l, &m[1], &m[0]);
        self.t = self.c.mul_add(&l, &u, &self.t);
        self.pad(|_| l.clone());
        self.pad(|c| c.mul(&l, &l));
        l
    }
    /// steps 3 and 4; returns the powers of alpha
    fn products(&mut self, lanes: usize, mu: &[Fv]) -> Vec<Fv> {
        let l = self.cross_terms();
        let (ev, alpha) = self.elems(4 + 2 * lanes);
        let ap = powers(self.c, &alpha, 5 + 3 * lanes);
        for q in 0..lanes + 2 {
            let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) };
            let u = if q == 0 { ev[1].add(&ap[ca]) } else { self.c.mul_add(&mu[q], &ev[2 * q + 1], &ap[ca]) };
            self.t = self.c.dot([(&ev[2 * q], &u), (&ev[2 * q + 1], &ap[cb])], &self.t);
            self.pad(|c| c.mul(&l, &ap[ca]));
            self.pad(|c| c.mul(&l, &ap[cb]));
        }
        ap
    }
}
fn horner(c: &mut Cx, v: &[Fv], g: &Fv) -> Fv {
    v[..v.len() - 1].iter().rev().fold(v.last().unwrap().clone(), |a, x| c.mul_add(&a, g, x))
}
fn lift(v: &[Kv]) -> Vec<Fv> {
    v.iter().map(|k| k.f().clone()).collect()
}
fn hint(c: &mut Cx, v: F) -> [Kv; 3] {
    v.0.map(|w| c.word(w))
}
pub fn star_row(sh: &Shape) -> usize {
    (J_IO >> sh.lo()) + 1
}
/// The positions of the pads in G: the baseline's order, or the columns P of variant L.
pub fn pads_in_g(sh: &Shape) -> Box<dyn FnMut() -> usize> {
    if sh.opt.layered {
        return counter(if sh.zk { sh.first_pad_column() } else { 0 });
    }
    let mut p = PadPos(P_STAR);
    Box::new(move || p.next())
}
pub fn counter(mut n: usize) -> Box<dyn FnMut() -> usize> {
    Box::new(move || {
        n += 1;
        n - 1
    })
}

/// What the front leaves: a claim on the bits of sum_blk eq(x, blk) z_blk, before the rounds over words.
struct Front {
    /// first challenges, for the public words; their weight; the slots' coefficients and the row point of the glue
    first: Vec<Fv>,
    public: Fv,
    coef: Vec<Fv>,
    glue_row: Vec<Fv>,
    x: Vec<Fv>,
    rows: Vec<(Row, Vec<Fv>)>,
    /// variant L, for m = 1, 2, 3: the point xi_m, its product sigma_m, and the product of the two operands sent
    layers: Vec<(Vec<Fv>, Fv, Fv)>,
    /// the skip round's z and s_6(z)
    skip: Option<(Fv, Fv)>,
}
/// Steps 1 to 4.
fn front_full(r: &mut Run, sh: &Shape) -> Front {
    let mut point: Vec<Fv> = (0..6).map(|b| r.c.cf(F::k(fixed_r(b)))).collect();
    let mut p = r.tr.challenge();
    for _ in 0..sh.ng() {
        point.push(p.clone());
        p = r.c.mul(&p, &p);
    }
    let mu = powers(r.c, &p, sh.lanes + 1);
    let (quotient, z) = r.elems(63);
    let mut zp = vec![z.clone()];
    for i in 0..6 {
        zp.push(r.c.mul(&zp[i], &zp[i]));
    }
    let s6 = zp[6].add(&zp[4]).add(&zp[2]).add(&zp[0]);
    r.c.div(&mu[0], &s6);
    let t = horner(r.c, &quotient, &z);
    r.t = r.c.mul(&t, &s6);
    let x: Vec<Fv> = point.iter().map(|b| r.eq_round(b)).collect();
    let ap = r.products(sh.lanes, &mu);
    let coef = slot_coef(r.c, sh.lanes, &ap, &mu, &x[3..6]);
    let rows = vec![(Row::Skip(x[..8].to_vec(), z.clone(), s6.clone()), vec![ap[1].clone(), ap[2].clone(), mu[0].clone()])];
    Front {
        first: x[..3].to_vec(),
        public: ap[5 + 3 * sh.lanes].clone(),
        coef,
        glue_row: x[6..].to_vec(),
        x: x[8..].to_vec(),
        rows,
        layers: vec![],
        skip: Some((z, s6)),
    }
}
/// Steps 1' and 2'.
fn front_layered(r: &mut Run, sh: &Shape) -> Front {
    let nb = sh.nb;
    let (mut point, mut p) = (vec![], r.tr.challenge());
    for _ in 0..nb + 6 {
        point.push(p.clone());
        p = r.c.mul(&p, &p);
    }
    point.extend((0..6).map(|b| r.c.cf(F::k(fixed_r(b)))));
    let mu = powers(r.c, &p, sh.lanes + 1);
    let x4: Vec<Fv> = point.iter().map(|b| r.eq_round(b)).collect();
    let ap = r.products(sh.lanes, &mu);
    let coef = slot_coef(r.c, sh.lanes, &ap, &mu, &x4[nb + 9..]);
    let (zero, one) = (Fv::default(), mu[0].clone());
    let row = |xi: &[Fv], m: usize| Row::Eq(xi.iter().chain([1, 2].map(|b| if (m - 1) & b > 0 { &one } else { &zero })).cloned().collect());
    let mut rows = vec![(row(&x4[nb..], 4), vec![ap[1].clone(), ap[2].clone(), one.clone()])];
    let (mut x, mut layers) = (x4[..nb].to_vec(), vec![]);
    for m in [3, 2, 1] {
        x = x.iter().map(|b| r.eq_round(b)).collect();
        let xi: Vec<Fv> = (0..12).map(|_| r.cubic_round()).collect();
        let l = r.cross_terms();
        let (ev, alpha) = r.elems(2);
        let square = r.c.mul(&alpha, &alpha);
        r.t = r.c.dot([(&alpha, &ev[0]), (&square, &ev[1])], &r.t);
        r.pad(|c| c.mul(&l, &alpha));
        r.pad(|c| c.mul(&l, &square));
        rows.insert(0, (row(&xi, m), vec![alpha, square, zero.clone()]));
        let (sigma, product) = (prod(r.c, &xi), r.c.mul(&ev[0], &ev[1]));
        layers.insert(0, (xi, sigma, product));
    }
    Front {
        first: x4[..3].to_vec(),
        public: ap[5 + 3 * sh.lanes].clone(),
        coef,
        glue_row: x4[..nb + 3].to_vec(),
        x,
        rows,
        layers,
        skip: None,
    }
}
/// The hint v1 and the claim that it makes. scale is the product of the challenges of the rounds over words.
fn block_claim(c: &mut Cx, sh: &Shape, f: &Front, committed: Column, scale: &Fv) -> BlockClaim {
    let (zero, one) = (Fv::default(), c.cf(F::ONE));
    let mut columns = vec![committed];
    let mut terms = vec![(0, 0, one.clone())];
    for (i, (xi, _, _)) in f.layers.iter().enumerate() {
        let part = [1, 2].map(|b| if (i + 1) & b > 0 { one.clone() } else { zero.clone() });
        columns.push(Column { high: High::Eq([&xi[6..], &part].concat()), word: [&xi[..6], &[zero.clone()]].concat() });
    }
    // layer m reads part p < m with the product of sigma_q over q < m other than p, times, for p > 0, the operands' product and scale
    if let [l1, l2, l3] = &f.layers[..] {
        let k: Vec<Fv> = f.layers.iter().map(|l| c.mul(&l.2, scale)).collect();
        let s12 = c.mul(&l1.1, &l2.1);
        let (k1, k2) = (c.mul(&k[0], &l2.1), c.mul(&k[1], &l1.1));
        terms.extend([(1, 0, l1.1.clone()), (1, 1, k[0].clone()), (2, 0, s12.clone()), (2, 1, k1.clone()), (2, 2, k2.clone())]);
        terms.extend([(3, 0, c.mul(&s12, &l3.1)), (3, 1, c.mul(&k1, &l3.1)), (3, 2, c.mul(&k2, &l3.1)), (3, 3, c.mul(&k[2], &s12))]);
    }
    let (mut right, mut v) = (vec![], F::ZERO);
    if c.mode != Mode::Setup {
        let tables: Vec<(Vec<F>, Vec<F>)> = columns.iter().map(|x| (x.high.table(), eq_table(&vals(&x.word), F::ONE))).collect();
        for (i, (row, coef)) in f.rows.iter().enumerate() {
            let scaled: Vec<(usize, Vec<F>)> =
                terms.iter().filter(|t| t.0 == i).map(|t| (t.1, tables[t.1].0.iter().map(|e| *e * t.2.v).collect())).collect();
            let m = block::right(sh.kind(), &scaled.iter().map(|(j, high)| (&high[..], &tables[*j].1[..])).collect::<Vec<_>>());
            let n: Vec<F> =
                (0..block::ROWS).map(|r| (0..3).filter(|k| !m[*k][r].is_zero()).fold(F::ZERO, |s, k| s + coef[k].v * m[k][r])).collect();
            v += dot(&row.table(F::ONE), &n);
            right.push(n);
        }
    }
    BlockClaim { rows: f.rows.clone(), columns, terms, v: hint(c, v), right }
}

/// Opens leaf j of a level at the index bits b. Returns what the leaf holds and the top digest, which is the next chain value if the level is chained.
fn open(c: &mut Cx, rd: &mut Rd, f: Format, j: usize, b: &[Kv], level: &Kv, key: &[Kv], chain: &Dv) -> (Vec<Kv>, Dv) {
    let d = f.d;
    let index = |c: &Cx, base: u64, s: usize| {
        let mut t = c.ck(base | (j as u64) << (d - s)).xor(level);
        for i in s..d {
            t.acc_bit(&b[i], 1 << (i - s));
        }
        t
    };
    let (mut data, mut cur, leaf): (Vec<Kv>, Dv, Kv) = (vec![], Default::default(), index(c, 0, 0));
    for s in 0..f.chain_calls() {
        let input = std::array::from_fn(|i| {
            if i < 4 && s > 0 {
                In::Wire(&cur[i])
            } else if 8 * s + i < f.chain_words() {
                In::New(rd.w())
            } else {
                In::Zero
            }
        });
        let (iv, o) = c.h(&leaf.xor(&c.ck(f.tweak(T_LEAF, s, 0))), &input);
        data.extend_from_slice(&iv[if s == 0 { 0 } else { 4 }..]);
        cur = o;
    }
    data.truncate(f.chain_words());
    if f.sealed {
        let salt: [u64; 8] = std::array::from_fn(|_| rd.w());
        let mask = crate::commit::seal_mask(&key.iter().map(|k| k.v()).collect::<Vec<_>>(), &salt);
        let input = std::array::from_fn(|i| In::New(if i < 4 { cur[i].v() ^ mask[i] } else { salt[i - 4] }));
        let (iv, o) = c.h(&leaf.xor(&c.ck(f.tweak(T_LEAF, f.chain_calls(), 0))), &input);
        // T_a s = key slot + d + b: three words in one gate, and the fourth in another
        let sum: Vec<Kv> = (0..4).map(|i| iv[i].xor(&cur[i]).xor(&key[11 + i])).collect();
        let (three, s): (Vec<Fv>, Vec<Fv>) = ((0..SALT).map(|k| Fv::pack(&key[k..])).collect(), lift(&iv[4..]));
        c.dot_eq(&three.iter().zip(&s).collect::<Vec<_>>(), &Fv::pack(&sum));
        c.dot_eq(&key[3..11].iter().map(|k| k.f()).zip(&s).collect::<Vec<_>>(), sum[3].f());
        cur = o;
    }
    let (mut o, mut s) = (0, 0);
    while d - o >= 3 && !f.bin {
        let p = c.mulk(&b[o + 2], &b[o + 1]);
        let e2 = b[o + 2].xor(&p);
        let q = c.mulk(&b[o], &e2);
        let (e1, f1) = (b[o].xor(&q), b[o + 1].xor(&p).xor(&q));
        o += 3;
        let t = index(c, f.tweak(T_NODE, 4 * s, 0), o);
        let mut lower = t.clone();
        lower.acc_bit(&f1, 1 << 40);
        lower.acc_bit(&p, 2 << 40);
        let s0 = rd.d();
        let s1 = if p.v() == 1 { [0; 4] } else { rd.d() };
        let (iv, u) = c.node_iv(&lower, &cur, &e1, &e2, [&s0, &s1]);
        c.enforce(p.f(), &Fv::pack(&iv[8..]), &Fv::default());
        c.enforce(p.f(), iv[11].f(), &Fv::default());
        let (s0, s1) = (rd.d(), rd.d());
        cur = c.node(&t.xor(&c.ck(3 << 40)), &u, &f1, &p, [&s0, &s1]);
        s += 1;
    }
    while o < d - f.chained as usize {
        o += 1;
        let (t, s0) = (index(c, f.tweak(T_NODE, 4 * s, 0), o), rd.d());
        cur = c.node2(&t, &cur, &b[o - 1], &s0);
        s += 1;
    }
    if f.chained {
        let (t, lf, side, s0) = (c.ck(f.tweak(T_ROOT, 1, j as u64)).xor(level), c.ck(LF), &b[d - 1], rd.d());
        let mut select = c.ck(12);
        select.acc_bit(side, 60);
        let slot = |i: usize| {
            if i < 4 {
                In::Wire(&chain[i])
            } else {
                In::New(if i as u64 / 4 == 1 + side.v() { cur[i % 4].v() } else { s0[i % 4] })
            }
        };
        cur = c.compress(&t, &lf, &std::array::from_fn(slot), Some((&cur, select))).1;
    }
    (data, cur)
}
/// Query bits and the batching challenge, after a nonce was absorbed.
pub fn query_bits(c: &mut Cx, tr: &mut Transcript, l: &Level) -> (Vec<Kv>, Fv) {
    let n = (l.g as usize + l.t * l.d).div_ceil(64);
    let w = tr.squeeze(c, n + 3);
    ((0..n).flat_map(|i| c.bits(&w[i], if i == 0 { l.g } else { 0 }, 64)).collect(), Fv::pack(&w[n..n + 3]))
}
/// The matrix that gives coordinates in the basis 1, z, z^2 over K (zero rows if z is in K).
pub fn basis_change(z: F) -> [[u64; 3]; 3] {
    let (a, b) = (z.0, (z * z).0);
    let d = kinv(kmul(a[1], b[2]) ^ kmul(a[2], b[1]));
    let (r1, r2) = ([0, kmul(b[2], d), kmul(b[1], d)], [0, kmul(a[2], d), kmul(a[1], d)]);
    [[1, kmul(a[0], r1[1]) ^ kmul(b[0], r2[1]), kmul(a[0], r1[2]) ^ kmul(b[0], r2[2])], r1, r2]
}
pub fn coordinates(m: &[[u64; 3]; 3], v: F) -> [u64; 3] {
    m.map(|r| kmul(r[0], v.0[0]) ^ kmul(r[1], v.0[1]) ^ kmul(r[2], v.0[2]))
}
/// tables of the products of s_b^(p_b), three variables to a table
fn tensors<T: Clone>(c: &mut Cx, s: &[T], one: T, mul: fn(&mut Cx, &T, &T) -> T) -> Vec<Vec<T>> {
    let table = |c: &mut Cx, g: &[T]| {
        let mut t = vec![one.clone()];
        for x in g {
            for i in 0..t.len() {
                t.push(if i == 0 { x.clone() } else { mul(c, &t[i], x) });
            }
        }
        t
    };
    s.chunks(3).map(|g| table(c, g)).collect()
}
/// the value of a polynomial in the basis X_p, from the tables of its point
fn evaluate(c: &mut Cx, v: &[Fv], tables: &[Vec<Fv>]) -> Fv {
    let mut v = v.to_vec();
    for t in tables {
        v = v.chunks(t.len()).map(|g| c.dot(g[1..].iter().zip(&t[1..]), &g[0])).collect();
    }
    assert!(v.len() == 1);
    v.pop().unwrap()
}
/// s, s^2 + s, ...: the values of s_0, s_1, ... at a point
fn subspace_values(c: &mut Cx, s: Fv, n: usize) -> Vec<Fv> {
    let mut v = vec![s];
    for b in 1..n {
        v.push(c.mul_add(&v[b - 1], &v[b - 1], &v[b - 1]));
    }
    v
}

/// What the openings leave for the last check.
#[derive(Default)]
struct Opened {
    /// challenges over the positions of level 0
    point: Vec<Fv>,
    /// the last vector, f or h, and the challenges over its entries
    last: Vec<Fv>,
    tail: Vec<Fv>,
    /// per unpinned level: the values s_b at its points, the powers of gamma, and where its challenges start
    queries: Vec<(Vec<Vec<Fv>>, Vec<Fv>, usize)>,
    seeds: Vec<Kv>,
    g: Vec<Kv>,
    g2: Vec<Kv>,
    /// pinned level: challenges over i, the opened rows with the s_b(x), and the powers of gamma
    over_rows: Vec<Fv>,
    opened: Vec<(Vec<Kv>, Vec<Kv>)>,
    gamma: Vec<Fv>,
}
/// Steps 10 and 11, or P0 to P2 at the last level. comb folds a leaf of level 0.
fn openings(r: &mut Run, sh: &Shape, mut root: Vec<Kv>, key: &[Kv], mut comb: Vec<Fv>, mut o: Opened) -> Opened {
    let (one, zero, level) = (r.c.cf(F::ONE), Fv::default(), r.tr.level().clone());
    for (l, lv) in sh.lv.iter().enumerate() {
        let (m, pin) = (sh.m(l), sh.pinned(l));
        let (mut values, mut points, mut next_root, mut zeta, mut u) = (vec![], vec![], vec![], vec![], vec![]);
        let n = if l < sh.last() {
            next_root = r.tr.fresh(r.c, &r.rd.n(4));
            if let Some(p) = sh.pinned(l + 1) {
                o.seeds = r.tr.squeeze(r.c, 2 * p.rho);
                sh.len_g()
            } else {
                points.push(subspace_values(r.c, r.tr.challenge(), m));
                3
            }
        } else if let Some(p) = pin {
            for _ in 0..p.mm {
                let x = r.plain_round();
                u.push(r.c.not(&x));
                o.point.push(x);
            }
            let z;
            (o.last, z) = r.elems(sh.nfin >> p.mm);
            let top = r.tr.st[2].clone();
            let inverse = r.c.word(kinv(top.v()));
            r.c.enforce(top.f(), inverse.f(), &one);
            zeta = subspace_values(r.c, z, 2.max(sh.mp() - p.mm));
            sh.len_g2()
        } else {
            3 * sh.nfin
        };
        let (w, nonce) = (r.rd.n(n), r.rd.w());
        let w = r.tr.with_nonce(r.c, &w, nonce);
        if let Some(p) = pin {
            let tables = tensors(r.c, &zeta, one.clone(), Cx::mul);
            let top: Vec<Fv> = w.iter().skip((1 << p.mm) - 1).step_by(1 << p.mm).map(|k| k.f().clone()).collect();
            let (a, b, s) = (evaluate(r.c, &top, &tables), evaluate(r.c, &o.last, &tables), prod(r.c, &u));
            r.c.enforce(&a, &s, &b);
            u = u.iter().map(|x| r.c.div(&one, x)).collect();
            zeta[1] = zeta[1].add(&zeta[0]); // zeta^2
            o.g2 = w;
        } else if sh.pinned(l + 1).is_some() {
            o.g = w;
        } else if l < sh.last() {
            values = vec![Fv::pack(&w)];
        } else {
            o.last = w.chunks(3).map(Fv::pack).collect();
        }
        let (bits, gamma) = query_bits(r.c, &mut r.tr, lv);
        let f = Format::of(sh, l, 0);
        let (mut roots, mut chain): (Vec<Kv>, Dv) = Default::default();
        let change = zeta.first().map_or([[0; 3]; 3], |z| basis_change(z.v));
        for j in 0..lv.t {
            let (c, b) = (&mut *r.c, &bits[j * lv.d..(j + 1) * lv.d]);
            let (mut data, top) = open(c, &mut r.rd, f, j, b, &level, key, &chain);
            if f.chained {
                chain = top
            } else {
                roots.extend(top)
            }
            let u0 = if l == 0 && sh.has_u0() { data.pop().unwrap() } else { Kv::default() };
            let over_k = if l == 0 { data.len() - 3 * sh.zk as usize } else { 0 };
            let entries: Vec<Fv> = lift(&data[..over_k]).into_iter().chain(data[over_k..].chunks(3).map(Fv::pack)).collect();
            let v = c.dot(comb.iter().zip(&entries), &zero);
            let s_at = |s: usize| {
                let mut k = c.ck(omega((j as u64) << lv.d >> s));
                for i in s..lv.d {
                    k.acc_bit(&b[i], cantor()[i - s]);
                }
                k
            };
            let s: Vec<Kv> = (0..if pin.is_some() { sh.mp() } else { m }).map(s_at).collect();
            let Some(p) = pin else {
                values.push(v);
                points.push(lift(&s));
                continue;
            };
            // e = pi_x(V[x] u(x)), from the coordinates of V[x] u(x)
            let factors: Vec<Fv> = u.iter().zip(&s).map(|(a, b)| a.add(b.f())).collect();
            let ux = prod(c, &factors);
            let e = coordinates(&change, ux.v * v.v).map(|x| c.word(x));
            c.dot_eq(&[(&ux, &v), (e[1].f(), &zeta[0]), (e[2].f(), &zeta[1])], e[0].f());
            let y = c.mulk(&s[p.mm], &e[2]).xor(&e[1]);
            let y = c.mulk(&s[p.mm], &y).xor(&e[0]);
            values.push(Fv::pack(&[u0, y, Kv::default()]));
            o.opened.push((data, s));
        }
        if !f.chained {
            let mut cur = roots[..4].to_vec();
            for (i, two) in roots[4..].chunks(8).enumerate() {
                cur.extend_from_slice(two);
                let t = r.c.ck(f.tweak(T_ROOT, 0, i as u64)).xor(&level);
                cur = r.c.h(&t, &std::array::from_fn(|i| cur.get(i).map_or(In::Zero, In::Wire))).1.to_vec();
            }
            chain = std::array::from_fn(|i| cur[i].clone());
        }
        for i in 0..4 {
            r.c.eqk(&chain[i], &root[i]);
        }
        root = next_root;
        let gamma = powers(r.c, &gamma, values.len());
        r.t = r.c.dot(values.iter().zip(&gamma[1..]), &r.t);
        if let Some(p) = pin {
            o.gamma = gamma;
            o.over_rows = (0..lg(sh.pw())).map(|_| r.plain_round()).collect();
            o.tail = (p.mm..sh.mp()).map(|_| r.plain_round()).collect();
            o.point.extend_from_slice(&o.tail[..m - p.mm]);
            break;
        }
        o.queries.push((points, gamma, o.point.len()));
        let x: Vec<Fv> = (0..if l < sh.last() { sh.lv[l + 1].k } else { m }).map(|_| r.plain_round()).collect();
        o.point.extend_from_slice(&x);
        if l < sh.last() {
            comb = eq_tab(r.c, &x, 1 << x.len())
        } else {
            o.tail = x
        }
    }
    o
}
/// The last check. weight is the front's weight at the point of the openings.
fn last_check(c: &mut Cx, sh: &Shape, o: &Opened, mut weight: Fv, t: &Fv) {
    let zero = Fv::default();
    // 1 + r + r s = r (s + (1 + r) / r)
    let ratios = |c: &mut Cx, r: &[Fv]| -> Vec<Fv> { r.iter().map(|x| c.div(&c.not(x), x)).collect() };
    let ratio = if o.queries.is_empty() { vec![] } else { ratios(c, &o.point) };
    let mut acc = Fv::default();
    for (l, (points, gamma, start)) in o.queries.iter().enumerate() {
        let e: Vec<Fv> =
            points.iter().map(|s| prod(c, &s.iter().zip(&ratio[*start..]).map(|(a, b)| a.add(b)).collect::<Vec<_>>())).collect();
        acc = c.dot(e.iter().zip(&gamma[1..]), &acc);
        for x in &o.point[*start..o.queries.get(l + 1).map_or(o.point.len(), |q| q.2)] {
            acc = c.mul(&acc, x);
        }
    }
    weight.acc(&acc);
    let last = mle(c, &o.last, &o.tail);
    let Some(p) = sh.pin else { return c.enforce(&last, &weight, t) };
    if sh.mp() > sh.m(sh.last()) {
        weight = c.mul_add(&weight, o.tail.last().unwrap(), &weight);
    }
    // equation (2) at the end point
    let (ki, ka, mu, n) = (ratios(c, &o.over_rows), ratios(c, &o.tail), 1 << p.mm, sh.len_g().max(sh.len_g2()));
    let (ei, ea) = (eq_tab(c, &o.over_rows, sh.pw()), eq_tab(c, &o.tail, n.div_ceil(mu)));
    let multiplier = |c: &mut Cx, s: &[Kv]| {
        let (mut u, mut a) = (s[0].f().clone(), s[1].clone());
        for (b, k) in ki.iter().enumerate() {
            if b > 0 {
                a = c.mulk(&a, &a);
            }
            u = c.mul(&u, &k.add(a.f()));
        }
        u
    };
    let cj: Vec<Fv> = o.seeds.chunks(2).take(p.rho).map(|s| multiplier(c, s)).collect();
    let at = |v: &[Kv], i: usize| v.get(i).cloned().unwrap_or_default();
    let both: Vec<Fv> = (0..n).map(|i| Fv::pack(&[at(&o.g, i), at(&o.g2, i), Kv::default()])).collect();
    let [cj, both] = [cj, both].map(|v| (0..mu.min(v.len())).map(|i| c.dot(v[i..].iter().step_by(mu).zip(&ea), &zero)).collect::<Vec<_>>());
    let mut terms = vec![];
    for ((rows, s), g) in o.opened.iter().zip(&o.gamma[1..]) {
        let one = c.ck(1);
        let tables: Vec<Vec<Fv>> = tensors(c, &s[..p.mm], one, Cx::mulk).iter().map(|x| lift(x)).collect();
        let (u, a, b) = (c.dot(lift(rows).iter().zip(&ei), &zero), evaluate(c, &cj, &tables), evaluate(c, &both, &tables));
        let high: Vec<Fv> = s[p.mm..].iter().zip(&ka).map(|(a, b)| b.add(a.f())).chain([g.clone()]).collect();
        terms.push((c.mul_add(&u, &a, &b), prod(c, &high)));
    }
    let (e, pa, pi) = (c.dot(terms.iter().map(|x| (&x.0, &x.1)), &zero), prod(c, &o.tail), prod(c, &o.over_rows));
    let u = c.dot([(&e, &pa), (&last, &weight)], &zero);
    c.enforce(&u, &pi, t);
}

/// The weight of the pads in cells at the point (word, block).
fn cell_weight(c: &mut Cx, sh: &Shape, ops: &[Op], point: &[Fv]) -> Fv {
    let zero = Fv::default();
    let (word, blk) = (eq_tab(c, &point[..7], 64), &point[7..7 + sh.zone_bits()]);
    let eb = eq_tab(c, blk, sh.zb());
    let triple = |t: usize| (0..3).fold(Fv::default(), |s, i| s.add(&eb[sh.first_cell() + 3 * t + i].scale([F::ONE, F::Y, F::Y2][i])));
    // done holds the finished triples, and open the terms of the current one
    let (mut done, mut open, mut current): (Option<Fv>, Vec<(Fv, Fv)>, usize) = (None, vec![], 0);
    let sum = |c: &mut Cx, open: &[(Fv, Fv)]| c.dot(open.iter().map(|x| (&x.0, &x.1)), &zero);
    for o in ops.iter().chain([&Op::Add(usize::MAX, zero.clone())]) {
        match o {
            Op::Scale(r) => {
                done = done.map(|d| c.mul(&d, r));
                open = vec![(sum(c, &open), r.clone())];
            }
            Op::Add(p, w) => {
                if p / 64 != current {
                    let u = sum(c, &open);
                    done = Some(c.mul_add(&u, &triple(current), &done.unwrap_or_default()));
                    (open, current) = (vec![], p / 64);
                }
                open.push((w.clone(), word[p % 64].clone()));
            }
        }
    }
    done.unwrap()
}

pub fn verify_in(c: &mut Cx, ci: &Circuit, key: Dv, x: &[Kv; 7], proof: &[u64]) -> Claims {
    let sh = &ci.sh;
    let (wb, k0, lo, zk, layered) = (sh.wb(), sh.k0(), sh.lo(), sh.zk, sh.opt.layered);
    c.ok &= x[5].v() < 16;
    let tr = Transcript::new(key, T_TR, sh.sid(), &x[5], sh.opt.whole_output);
    let next_pad = if layered { counter(0) } else { pads_in_g(sh) };
    let r = &mut Run { c, tr, rd: Rd { p: proof, i: 0 }, t: Fv::default(), zk, ops: vec![], next_pad };
    let public: Vec<Kv> = [r.c.ck(1)].iter().chain(x).cloned().collect();
    r.tr.wired(r.c, &public);
    let mut root = r.tr.fresh(r.c, &r.rd.n(4 + sh.key_words()));
    let leaf_key = root.split_off(4);
    let mut opened = Opened::default();
    if let Some(p) = sh.pinned(0) {
        opened.seeds = r.tr.squeeze(r.c, 2 * p.rho);
        opened.g = r.tr.fresh(r.c, &r.rd.n(sh.len_g()));
    }
    let front = if layered { front_layered(r, sh) } else { front_full(r, sh) };
    // the equation on the public words joins the claim at step 4, so the layers scale it
    let mut glue_scale = prod(r.c, &front.layers.iter().map(|l| l.1.clone()).collect::<Vec<_>>());
    let xp = fold(r.c, &lift(&public), &front.first);
    let xp = if layered { r.c.mul(&xp, &glue_scale) } else { xp };
    r.t = r.c.mul_add(&xp, &front.public, &r.t);

    // steps 5 to 7
    let slices = sh.opt.no_bit_rounds;
    let words: Vec<Fv> = (0..if slices { wb } else { 14 }).map(|_| r.padded_round()).collect();
    let scale = prod(r.c, &words);
    glue_scale = if layered { r.c.mul(&glue_scale, &scale) } else { scale.clone() };
    let mut claim =
        (!slices).then(|| block_claim(r.c, sh, &front, Column { high: High::Eq(words[8..].to_vec()), word: words[..8].to_vec() }, &scale));
    let (mut l2, mut star) = (Fv::default(), Fv::default());
    if zk {
        let m;
        (m, l2) = r.elems(1);
        star = claim.as_ref().map_or(l2.clone(), |k| r.c.mul(&Fv::pack(&k.v), &l2));
        r.t = r.c.mul_add(&star, &m[0], &r.t);
        r.pad(|_| star.clone());
    }
    let (s, sigma) = r.elems(64);
    let sigma = [sigma, Fv::pack(&r.tr.more(r.c, false))];
    if let Some(k) = &claim {
        let e = mle(r.c, &s, &words[8..]);
        r.t = r.c.mul_add(&Fv::pack(&k.v), &e, &r.t);
    } else {
        claim = Some(block_claim(r.c, sh, &front, Column { high: High::Slices(s.clone()), word: words.clone() }, &scale));
        r.t.acc(&Fv::pack(&claim.as_ref().unwrap().v));
    }
    let mut a = Fv::default();
    for j in (0..64).rev() {
        let mut y = Fv::default();
        for i in 0..64 {
            y.acc(&s[i].scalek(moore()[j][i]));
        }
        a = r.c.dot([(&sigma[j / 32], &y), (&a, &a)], &Fv::default());
    }
    r.t.acc(&a);

    // steps 8 and 9
    let cell_ops = if layered { std::mem::take(&mut r.ops) } else { vec![] };
    if layered {
        r.next_pad = pads_in_g(sh);
    }
    let over_rows: Vec<Fv> = (0..k0).map(|_| r.padded_round()).collect();
    let rows = sh.rows();
    let all = eq_tab(r.c, &over_rows, rows.last().unwrap() + 1);
    let mut comb: Vec<Fv> = rows.iter().map(|i| all[*i].clone()).collect();
    let mut l3 = Fv::default();
    if zk {
        let m;
        (m, l3) = r.elems(2);
        let u = r.c.mul_add(&l3, &m[1], &r.t);
        r.t = r.c.mul_add(&l3, &u, &m[0]);
        // a coset-coded leaf is (s, u + T s), and the fold of T is taken once
        let with_g = [&comb[..], &[l3.clone(), l3.scale(F::Y), l3.scale(F::Y2)]].concat();
        let n = if sh.opt.sealed { 0 } else { SALT };
        let coset: Vec<Fv> = (0..n).map(|k| r.c.dot(with_g.iter().zip(leaf_key[k..].iter().map(|x| x.f())), &Fv::default())).collect();
        comb = [&coset[..], &comb, &[l3.clone()]].concat();
    }
    let o = openings(r, sh, root, &leaf_key, comb, opened);
    r.c.ok &= r.rd.i == proof.len();
    assert!(!zk || layered || (r.next_pad)() + 1 >= sh.lv[0].t);

    // the weight of the front at the end point
    let c = &mut *r.c;
    let point: Vec<Fv> = o.point[..lo].iter().chain(&over_rows).chain(&o.point[lo..]).cloned().collect();
    let table = |p: &[Fv]| eq_table(&vals(p), F::ONE);
    let right = if c.mode == Mode::Setup { Right::default() } else { ci.right(&table(&point[..wb]), &table(&point[wb..])) };
    let v2 = if c.mode == Mode::Setup { F::ZERO } else { right.dot(&vals(&front.coef), &table(&front.glue_row)) };
    let v2 = hint(c, v2);
    let (u, w) = (eq_pt(c, &front.first, &point[..3]), eq_at(c, &point[3..], sh.one() >> 3));
    let u = c.mul(&u, &w);
    let u = c.mul_add(&u, &front.public, &Fv::pack(&v2));
    let mut weight = c.mul(&u, &glue_scale);
    // the ring switch, off the zone and on the mask
    let mut power: Vec<Fv> = words[..wb].iter().chain(&front.x).cloned().collect();
    let (nv, n1, n2) = (power.len(), wb + sh.mask_bits(), wb + sh.zone_bits());
    let (mut in_zone, mut in_mask) = (Fv::default(), Fv::default());
    if zk {
        let k = eq_at(c, &power[n2..], 0);
        power.extend([k, l2]);
        in_zone = eq_at(c, &point[n2..], 0);
        let u = eq_at(c, &point[n1..n2], sh.mask().1 >> sh.mask().0);
        in_mask = c.mul(&u, &in_zone);
    }
    power.extend([sigma[1].clone(), sigma[0].clone()]);
    let flipped: Vec<Fv> = point.iter().map(|x| c.not(x)).collect();
    for j in 0..64 {
        if j == 32 {
            power.pop();
        }
        for x in power.iter_mut().filter(|_| j > 0) {
            *x = c.mul(x, x);
        }
        let f: Vec<Fv> = (0..nv).map(|b| power[b].add(&flipped[b])).collect();
        let mut u = prod(c, &f[if zk { n2 } else { 0 }..]);
        if zk {
            u = c.mul_add(&power[nv], &in_zone, &u);
            u = f[n1..n2].iter().fold(u, |u, x| c.mul(&u, x));
            u = c.mul_add(&power[nv + 1], &in_mask, &u);
            u = f[..n1].iter().fold(u, |u, x| c.mul(&u, x));
        }
        weight = c.mul_add(&u, power.last().unwrap(), &weight);
    }
    if zk {
        let e = eq_tab(c, &o.point[..sh.zone_positions()], if layered { sh.star_column() } else { 256 });
        let u = if layered {
            cell_weight(c, sh, &cell_ops, &point)
        } else {
            let u = c.mul(&star, &all[star_row(sh)]);
            c.mul(&u, &e[P_STAR])
        };
        weight = c.mul_add(&u, &in_zone, &weight);
        let mut open = vec![];
        if let Some((z, s6)) = &front.skip {
            open.push((horner(c, &e[P_SKIP..P_SKIP + 63], z), s6.clone()));
        }
        for op in &r.ops {
            match op {
                Op::Add(p, w) => open.push((w.clone(), e[*p].clone())),
                Op::Scale(x) => open = vec![(c.dot(open.iter().map(|x| (&x.0, &x.1)), &Fv::default()), x.clone())],
            }
        }
        let b = c.dot(open.iter().map(|x| (&x.0, &x.1)), &Fv::default());
        let u = c.mul(&b, &in_zone);
        weight = c.mul_add(&weight, &l3, &u);
    }
    last_check(c, sh, &o, weight, &r.t);
    let column = Column { high: High::Eq(point[wb..].to_vec()), word: point[..wb].to_vec() };
    Claims { block: claim.unwrap(), glue: GlueClaim { coef: front.coef, row: front.glue_row, column, v: v2, right }, st: r.tr.st.clone() }
}
pub fn verify_under(ci: &Circuit, key: &Dg, x: &[u64; 8], proof: &[u64]) -> (bool, Count) {
    let mut c = Cx::native();
    let (key, xs) = (c.cd(key), std::array::from_fn(|i| c.ck(x[i + 1])));
    verify_in(&mut c, ci, key, &xs, proof);
    (c.ok && x[0] == 1, c.n)
}
pub fn verify(ci: &Circuit, x: &[u64; 8], proof: &[u64]) -> (bool, Count) {
    verify_under(ci, &ci.vk, x, proof)
}
impl Shape {
    fn mask_bits(&self) -> usize {
        if self.zk {
            self.mask().0
        } else {
            0
        }
    }
}
