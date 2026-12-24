//! The algebraic rounds of Section B: Frobenius rounds, folds, tails and the change of field, and the front end that they
//! make for a layered relation.
use crate::{
    bits::{pack, slice, BitReader},
    field::{El, Gf, LinMap},
    relation::*,
    stream::Stream,
};
use rayon::prelude::*;

impl Affine {
    /// adds f(i, element i) for the n elements of 'bits' bits that start at bit 'off' of message 'at'; f is linear over F_2
    pub fn absorb(&mut self, at: usize, msg: &Option<Vec<u8>>, off: usize, n: usize, bits: u32, f: impl Fn(usize, El) -> El) {
        match msg {
            Some(m) => {
                let mut r = BitReader { bytes: m, at: off };
                for i in 0..n {
                    self.konst ^= f(i, r.get(bits).unwrap());
                }
            }
            None => {
                if self.hidden.len() <= at {
                    self.hidden.resize(at + 1, vec![]);
                }
                let (h, end) = (&mut self.hidden[at], off + n * bits as usize);
                if h.len() < end {
                    h.resize(end, 0);
                }
                for i in 0..n {
                    for b in 0..bits {
                        h[off + i * bits as usize + b as usize] ^= f(i, 1 << b);
                    }
                }
            }
        }
    }
    pub fn map(&mut self, m: &LinMap) {
        self.konst = m.ap(self.konst);
        for h in &mut self.hidden {
            m.ap_slice(h);
        }
    }
}

/// the lengths T after each round, from T = s; a single 2 repeats, and 1 stands for no round
pub fn frob_plan(s: usize, arities: &[usize]) -> Vec<(usize, usize)> {
    let (mut t, mut o, list) = (s, vec![], arities.iter().filter(|a| **a > 1).collect::<Vec<_>>());
    while t > 1 {
        let n = t.div_ceil(if arities == [2] { 2 } else { *list[o.len()] });
        o.push((t, n));
        t = n;
    }
    o
}
/// (arity, new length) of each fold; a single arity of 2 repeats while the length is above 'tail', and 1 stands for no fold
pub fn fold_plan(mut n: usize, arities: &[usize], tail: usize) -> Vec<(usize, usize)> {
    let mut o = vec![];
    if arities == [2] {
        while n > tail {
            n = n.div_ceil(2);
            o.push((2, n));
        }
    } else {
        for a in arities {
            if n > 1 && *a > 1 {
                n = n.div_ceil(*a);
                o.push((*a, n));
            }
        }
    }
    o
}

/// The state of Lemma 2. Every map phi_t is a combination of the Fr^-t0, and each t0 occurs in one map, cur[t0], with coefficient co[t0].
pub struct Frobenius<'a> {
    f: &'a Gf,
    table: &'a [Vec<El>],
    cur: Vec<usize>,
    co: Vec<El>,
    z: Vec<El>,
}
/// table[j][t] = Fr^-t (basis[j])
pub fn inverse_powers(f: &Gf, basis: &[El]) -> Vec<Vec<El>> {
    basis
        .iter()
        .map(|y| {
            let mut p = powers2(f, *y);
            p[1..].reverse();
            p
        })
        .collect()
}
fn powers2(f: &Gf, mut y: El) -> Vec<El> {
    (0..f.s)
        .map(|_| {
            let x = y;
            y = f.mul(y, y);
            x
        })
        .collect()
}
impl<'a> Frobenius<'a> {
    /// moments are the prover's H_j; the verifier passes none
    pub fn new(f: &'a Gf, table: &'a [Vec<El>], moments: &[El]) -> Self {
        let s = f.s as usize;
        let mut z = vec![0; s];
        for (h, t) in moments.iter().zip(table) {
            f.mul_add(&mut z, t, *h);
        }
        Frobenius { f, table, cur: (0..s).collect(), co: vec![1; s], z }
    }
    /// the honest e_1, .., e_{a-1}
    pub fn message(&self, (t, n): (usize, usize)) -> Vec<El> {
        let mut z = vec![0; t.div_ceil(n) * n];
        for i in 0..self.cur.len() {
            z[self.cur[i]] ^= self.f.mul(self.co[i], self.z[i]);
        }
        z.chunks(n).skip(1).map(|c| c.iter().rev().fold(0, |s, x| self.f.mul(s, s) ^ x)).collect()
    }
    pub fn step(&mut self, n: usize, theta: &[El]) {
        let p: Vec<_> = inverse_powers(self.f, theta);
        for (c, x) in self.cur.iter_mut().zip(&mut self.co) {
            if *c >= n {
                *x = self.f.mul(*x, p[*c / n - 1][*c % n]);
                *c %= n;
            }
        }
    }
    /// the verifier's update of the value
    pub fn absorb(f: &Gf, v: &mut Affine, at: usize, msg: &Option<Vec<u8>>, n: usize, theta: &[El]) {
        let maps: Vec<LinMap> = theta
            .iter()
            .enumerate()
            .map(|(j, th)| {
                let x = f.frob(2, ((j + 1) * n) as u32);
                let (mut p, mut q) = (1, *th);
                LinMap::new(
                    &(0..f.s)
                        .map(|_| {
                            let y = p ^ q;
                            p = f.mul(p, x);
                            q = f.mul(q, 2);
                            y
                        })
                        .collect::<Vec<_>>(),
                )
            })
            .collect();
        v.absorb(at, msg, 0, theta.len(), f.s, |j, e| maps[j].ap(e));
    }
    /// images of the basis under phi_0
    pub fn images(&self) -> Vec<El> {
        self.table.iter().map(|t| self.f.dot(&self.co, t)).collect()
    }
}

/// H_j = sum_u y[u] * (transposed block u)_j; the blocks of 'size' values are transposed by f
fn moments(f: &Gf, a: &[El], y: &[El], width: usize) -> Vec<El> {
    let size = f.s as usize;
    let mut h = a
        .par_chunks(size * 64)
        .zip(y.par_chunks(64))
        .map(|(a, y)| unsafe {
            let (mut w, mut o) = ([Gf::zero4(); 32], [0; 128]);
            for (c, y) in a.chunks(size).zip(y) {
                f.transpose_dual(c, &mut o);
                let y = f.up4(Gf::splat(*y));
                for i in 0..32 {
                    Gf::mac4(&mut w[i], y, std::ptr::read_unaligned(o.as_ptr().add(4 * i) as *const _));
                }
            }
            w.iter().flat_map(|x| std::mem::transmute::<_, [El; 4]>(f.red4(*x))).collect::<Vec<El>>()
        })
        .reduce(
            || vec![0; 128],
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x ^= y;
                }
                a
            },
        );
    h.truncate(width);
    f.scale(&mut h, f.cdual());
    h
}
fn packed_sums(f: &Gf, a: &[El], img: &[El]) -> Vec<El> {
    let mut img = img.to_vec();
    f.scale(&mut img, f.cdual());
    a.par_chunks(f.s as usize)
        .with_min_len(64)
        .map_init(
            || [0; 128],
            |o, c| {
                f.transpose_dual(c, o);
                f.dot(&img, &o[..])
            },
        )
        .collect()
}

/// coefficients held in full
pub struct Dense {
    a: Vec<El>,
    theta: Vec<El>,
    elements: usize,
}
impl Linear for Dense {
    fn width(&self) -> usize {
        self.theta.len()
    }
    fn theta(&self) -> &[El] {
        &self.theta
    }
    fn moments(&self, k: &Gf, omega: &[El]) -> Vec<El> {
        moments(k, &self.a, omega, self.width())
    }
    fn pack(&self, k: &Gf, img: &[El]) -> Vec<El> {
        let mut b = packed_sums(k, &self.a, img);
        b.resize(self.elements, 0);
        b
    }
}

/// arities of the rounds; folds[i] is for depth J - i, and a single list serves every depth
#[derive(Clone, Debug)]
pub struct Plan {
    pub frob: Vec<usize>,
    pub folds: Vec<Vec<usize>>,
    pub tail: usize,
}

/// The challenge tau, followed by steps 3 and 4 of Section C. 'batch' is Lemma 1 for the statement at hand.
pub struct LayeredFront<'a, R: Layered> {
    pub rel: &'a R,
    pub e: &'a Gf,
    pub plan: Plan,
    pub equations: usize,
    pub batch: Box<dyn Fn(Stream) -> (Vec<El>, El) + Sync + 'a>,
    pub describe: Vec<u8>,
}
impl<R: Layered> LayeredFront<'_, R> {
    fn folds(&self, d: usize) -> (usize, Vec<(usize, usize)>) {
        let n = self.rel.operands(d).div_ceil(self.e.s as usize);
        let f = &self.plan.folds;
        (n, fold_plan(n, &f[if f.len() == 1 { 0 } else { self.rel.depth() - d }], self.plan.tail))
    }
    /// weights on the entries before the folds, from those after
    fn unfold(&self, n: usize, plan: &[(usize, usize)], ch: &[El], mut w: Vec<El>) -> Vec<El> {
        for (i, ((a, m), c)) in plan.iter().zip(ch).enumerate().rev() {
            w.resize(a * m, 0);
            for j in 1..*a {
                let (p, q) = w.split_at_mut(j * m);
                self.e.mul_add(&mut q[..*m], &p[(j - 1) * m..], *c);
            }
            w.truncate(if i == 0 { n } else { plan[i - 1].1 });
        }
        w
    }
    fn theta(&self, k: &Gf, ch: Option<Stream>) -> Vec<El> {
        match ch {
            Some(mut c) => c.els(k, self.e.s as usize),
            None => (0..k.s).map(|i| 1 << i).collect(),
        }
    }
}
fn challenge(e: &Gf, c: &mut Stream) -> El {
    match c.raw.take() {
        Some(r) => BitReader::new(&r).get((8 * r.len() as u32).min(e.s)).unwrap(),
        None => c.el(e),
    }
}
impl<R: Layered> Front for LayeredFront<'_, R> {
    type Wires = R::Wires;
    fn first(&self) -> (f64, f64) {
        (-(self.e.s as f64), self.equations as f64)
    }
    fn rounds(&self, k: &Gf) -> Vec<Round> {
        let s = self.e.s as usize;
        let r = |n: usize, tail, deg: usize, fam: usize, raw: bool| Round {
            bits: n * s,
            tail,
            err: (deg as f64).log2() - s as f64,
            family: (fam * s) as f64,
            raw_degree: raw.then_some(deg),
        };
        let mut o = vec![];
        for d in (1..=self.rel.depth()).rev() {
            for (t, n) in frob_plan(s, &self.plan.frob) {
                let a = t.div_ceil(n);
                o.push(r(a - 1, false, 1, a, a == 2));
            }
            let (mut n, f) = self.folds(d);
            for (a, m) in f {
                o.push(r(2 * a - 2, false, 2 * a - 2, 2 * a - 1, true));
                n = m;
            }
            o.push(r(n, true, 1, n + 1, false));
        }
        if k.s != self.e.s {
            o.push(Round { bits: 0, tail: true, err: -(k.s as f64), family: s as f64, raw_degree: None });
        }
        o
    }
    fn elements(&self, k: &Gf) -> usize {
        self.rel.witness_bits().div_ceil(k.s as usize)
    }
    fn packed(&self, k: &Gf, w: &R::Wires) -> Vec<El> {
        let w = self.rel.witness(w);
        (0..self.elements(k)).into_par_iter().map(|u| slice(w, u * k.s as usize, k.s)).collect()
    }
    fn describe(&self) -> Vec<u8> {
        self.describe.clone()
    }
    fn prove<'b>(&'b self, k: &Gf, w: &R::Wires, first: Stream, send: &mut dyn FnMut(Vec<u8>) -> Stream) -> Box<dyn Linear + 'b> {
        let (e, s) = (self.e, self.e.s as usize);
        let table = inverse_powers(e, &(0..s).map(|i| 1 << i).collect::<Vec<_>>());
        let (mut a, mut v) = (self.batch)(first);
        for d in (1..=self.rel.depth()).rev() {
            let (n, plan) = self.folds(d);
            let (bits, g) = (self.rel.left(w, d), self.rel.right(w, d, &a));
            let mut y: Vec<El> = (0..n).into_par_iter().map(|u| slice(&bits, u * s, e.s)).collect();
            let mut fr = Frobenius::new(e, &table, &moments(e, &g, &y, s));
            for p in frob_plan(s, &self.plan.frob) {
                let m = fr.message(p);
                let mut c = send(pack(&m, e.s));
                let th = if m.len() == 1 { vec![challenge(e, &mut c)] } else { c.els(e, m.len()) };
                fr.step(p.1, &th);
            }
            let img = fr.images();
            let mut u = packed_sums(e, &g, &img);
            drop(g);
            let (mut ch, mut inv) = (vec![], vec![]);
            for &(ar, m) in &plan {
                y.resize(ar * m, 0);
                u.resize(ar * m, 0);
                let dots: Vec<El> = (0..ar * ar)
                    .into_par_iter()
                    .map(|i| if i / ar == i % ar { 0 } else { e.dot(&y[i / ar * m..][..m], &u[i % ar * m..][..m]) })
                    .collect();
                let mut c = vec![0; 2 * ar - 1];
                for (i, x) in dots.iter().enumerate() {
                    c[i / ar + ar - 1 - i % ar] ^= x;
                }
                c.remove(ar - 1);
                let th = challenge(e, &mut send(pack(&c, e.s)));
                let ti = e.inv(th);
                for (x, t) in [(&mut y, th), (&mut u, ti)] {
                    for j in (1..ar).rev() {
                        let (p, q) = x.split_at_mut(j * m);
                        e.mul_add(&mut p[(j - 1) * m..], &q[..m], t);
                    }
                    x.truncate(m);
                }
                ch.push(th);
                inv.push(ti);
            }
            let th = send(pack(&y, e.s)).els(e, y.len());
            let (wu, wy) = (self.unfold(n, &plan, &inv, y), self.unfold(n, &plan, &ch, th));
            a = self.rel.pull(e, d, a, &LinMap::new(&img), &wu, &wy, &mut v);
        }
        let theta = self.theta(k, (k.s != e.s).then(|| send(vec![])));
        Box::new(Dense { a, theta, elements: self.elements(k) })
    }
    fn verify<'b>(&'b self, k: &Gf, first: Stream, msgs: &[Option<Vec<u8>>], chals: Vec<Stream>) -> Option<(Box<dyn Linear + 'b>, Affine)> {
        let (e, s) = (self.e, self.e.s as usize);
        let table = inverse_powers(e, &(0..s).map(|i| 1 << i).collect::<Vec<_>>());
        let (mut a, v) = (self.batch)(first);
        let (mut v, mut it) = (Affine { konst: v, hidden: vec![] }, chals.into_iter().enumerate());
        for d in (1..=self.rel.depth()).rev() {
            let (n, plan) = self.folds(d);
            let mut fr = Frobenius::new(e, &table, &[]);
            for (t, m) in frob_plan(s, &self.plan.frob) {
                let ((i, mut c), ar) = (it.next()?, t.div_ceil(m));
                let th = if ar == 2 { vec![challenge(e, &mut c)] } else { c.els(e, ar - 1) };
                Frobenius::absorb(e, &mut v, i, &msgs[i], m, &th);
                fr.step(m, &th);
            }
            let (mut ch, mut inv) = (vec![], vec![]);
            for &(ar, _) in &plan {
                let (i, mut c) = it.next()?;
                let th = challenge(e, &mut c);
                if th == 0 {
                    return None;
                }
                let ti = e.inv(th);
                // the claim is divided by theta^(a-1), so c_j has the weight theta^(j-a+1)
                let mut w = vec![ti; ar - 1];
                for j in (0..ar - 2).rev() {
                    w[j] = e.mul(w[j + 1], ti);
                }
                let mut p = 1;
                w.extend((1..ar).map(|_| {
                    p = e.mul(p, th);
                    p
                }));
                v.absorb(i, &msgs[i], 0, 2 * ar - 2, e.s, |j, x| e.mul(x, w[j]));
                ch.push(th);
                inv.push(ti);
            }
            let ((i, mut c), m) = (it.next()?, plan.last().map_or(n, |p| p.1));
            let y = BitReader::new(msgs[i].as_ref()?).els(m, e.s)?;
            let th = c.els(e, m);
            v.konst ^= e.dot(&th, &y);
            let (wu, wy) = (self.unfold(n, &plan, &inv, y), self.unfold(n, &plan, &ch, th));
            a = self.rel.pull(e, d, a, &LinMap::new(&fr.images()), &wu, &wy, &mut v.konst);
        }
        let theta = self.theta(k, it.next().map(|x| x.1));
        if k.s != e.s {
            v.map(&LinMap::new(&theta));
        }
        Some((Box::new(Dense { a, theta, elements: self.elements(k) }), v))
    }
}
