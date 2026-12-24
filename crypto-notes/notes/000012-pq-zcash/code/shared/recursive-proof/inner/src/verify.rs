//! The verifier. It follows the Lean text (LedgerRules/HiddenChildVerifier.lean, ServiceChild/ChildVerifier.lean) call for call,
//! and records the words that the text's variables stand for, so that an outer circuit can be filled from them.
use crate::format::*;
use crate::table::Statement;
use prover::field::{cantor, dot, eq_table, kfrob, kmul, omega, F};
use prover::hash::{compress64, RC, RHO};

const LF: u64 = 64 | 27 << 32;
/// Control bits of a block: a call, the upper half shown, and the selectors of a node's three slots.
const CALL: u64 = 1 << 56;
const UPPER: u64 = 1 << 63;
const SLOT: [u64; 3] = [0x06 << 56, 0x18 << 56, 0x60 << 56];
const STEP: u64 = 1;
const SQUEEZE: u64 = 2;
const COLUMN: u64 = 4;
const NODE: u64 = 5;

/// A name of the text: an adder used for its AND, or one word.
#[derive(Clone, Debug)]
pub enum Name {
    And(u64, u64),
    Word(u64),
}

/// The values of the text's columns 256 block + word.
#[derive(Clone, Default)]
pub struct Columns {
    /// The statement and the mask, at words 193.. of block 0.
    pub statement: Vec<u64>,
    /// Words 166..188 of the calls 1, 2, ...
    pub calls: Vec<[u64; 22]>,
    /// Words 193.. of the hints 1, 2, ...
    pub hints: Vec<Vec<u64>>,
    /// The blocks 2^20, 2^20 + 1, ...
    pub names: Vec<Name>,
}
impl Columns {
    pub fn get(&self, c: usize) -> u64 {
        let (b, j) = (c >> 8, c & 255);
        if b >= 1 << 20 {
            return match (&self.names[b - (1 << 20)], j) {
                (Name::And(x, _), 188) => *x,
                (Name::And(_, y), 189) => *y,
                (Name::And(x, y), 190) => x.wrapping_add(*y) ^ x ^ y,
                (Name::And(x, y), 191) => x.overflowing_add(*y).1 as u64,
                (Name::And(x, y), 192) => x & y,
                (Name::Word(x), 193) => *x,
                _ => 0,
            };
        }
        match (b, j) {
            (0, 168) => 1,
            (0, 193..) => self.statement.get(j - 193).copied().unwrap_or(0),
            (_, 193..) => self.hints.get(b - 1).and_then(|h| h.get(j - 193)).copied().unwrap_or(0),
            (1.., 166..=187) => self.calls.get(b - 1).map_or(0, |x| x[j - 166]),
            _ => 0,
        }
    }
}

struct Run<'a> {
    f: &'a Format,
    proof: &'a [u64],
    at: usize,
    ok: bool,
    /// The chaining value, the steps so far, and the last step's input and ground word.
    cv: [u64; 4],
    steps: u64,
    last: ([u64; 4], [u64; 8]),
    ground: u64,
    c: Columns,
}

fn sum(v: impl IntoIterator<Item = F>) -> F {
    v.into_iter().fold(F::ZERO, |a, b| a + b)
}
/// The products of all subsets of r, the first n of them.
fn monomials(r: &[F], n: usize) -> Vec<F> {
    let mut o = vec![F::ONE];
    for x in r {
        let more: Vec<F> = o.iter().map(|y| *y * *x).collect();
        o.extend(more);
    }
    o.truncate(n);
    o
}
/// sum_i X^(k i) v_i
fn pack(k: usize, v: &[F]) -> F {
    sum(v.iter().enumerate().map(|(i, a)| a.mulk(1 << (k * i))))
}
/// x^(2^32) on each coordinate
fn bar(x: F) -> F {
    F(x.0.map(|a| kfrob(a, 32)))
}
/// p * prod_b (sigma_b(z) + r_b)
fn basis_product(mut p: F, mut z: F, r: &[F]) -> F {
    for y in r {
        p *= z + *y;
        z += z.sq();
    }
    p
}
fn cap(d: usize) -> usize {
    (d % 3).min(1)
}

/// What a layer leaves to the next: the factors of the table of weights on its input.
#[derive(Clone)]
struct Layer {
    c: F,
    ey: Vec<F>,
    zl: Vec<F>,
    zh: Vec<F>,
}
impl Layer {
    /// (1/c) <U, lanes x qh x ql>, for al(x, y) = lane(x, y) + col(x - 1) and col(x) = sum_y lane(x, y).
    fn table(&self, al: &[F], col: &[F], ql: &[F], qh: &[F]) -> F {
        let l: Vec<[F; 2]> = (0..8).map(|o| [dot(&ql[..8 - o], &self.zl[o..]), dot(&ql[8 - o..], &self.zl[..o])]).collect();
        let h: Vec<F> = (0..8).map(|o| sum((0..8).map(|i| qh[i] * self.zh[(i + o) % 8]))).collect();
        let cr = |o: usize| l[o % 8][0] * h[o / 8] + l[o % 8][1] * h[(o / 8 + 1) % 8];
        (0..5).rev().fold(F::ZERO, |g, y| {
            self.c * g
                + sum((0..5).map(|x| {
                    let o = RHO[x + 5 * y] as usize;
                    self.ey[(2 * x + 3 * y) % 5] * (al[x + 5 * y] * cr(o) + col[(x + 1) % 5] * cr((o + 1) % 64))
                }))
        })
    }
}

impl<'a> Run<'a> {
    fn read(&mut self) -> u64 {
        self.at += 1;
        self.proof.get(self.at - 1).copied().unwrap_or(0)
    }
    fn call(&mut self, tag: u64, control: u64, cv: [u64; 4], m: [u64; 8], cur: [u64; 4]) -> [[u64; 4]; 2] {
        let o = compress64(&cv, &m, tag, LF);
        let mut w = [0; 22];
        (w[0], w[1]) = (tag, LF | CALL | control);
        w[2..10].copy_from_slice(&m);
        w[10..14].copy_from_slice(&cv);
        w[14..18].copy_from_slice(if control & UPPER != 0 { &o[1] } else { &cur });
        w[18..].copy_from_slice(&o[0]);
        self.c.calls.push(w);
        o
    }
    fn hint(&mut self, w: &[u64]) {
        self.c.hints.push(w.to_vec());
    }
    fn and(&mut self, x: u64, y: u64, z: u64) {
        self.c.names.push(Name::And(x, y));
        self.ok &= x & y == z;
    }
    /// Hashes a message, eight words a step, and returns the challenge.
    fn absorb(&mut self, w: &[u64]) -> F {
        let mut coin = F::ZERO;
        for (i, x) in w.chunks(8).enumerate() {
            let m = std::array::from_fn(|j| x.get(j).copied().unwrap_or(0));
            let hi = if 8 * i + 8 >= w.len() { UPPER } else { 0 };
            let o = self.call(self.f.call_tag(STEP, 0, 0, self.steps), hi, self.cv, m, [0; 4]);
            (self.last, self.cv, self.ground, coin) = ((self.cv, m), o[0], o[1][3], F::at(&o[1]));
            self.steps += 1;
        }
        coin
    }
    fn words(&mut self, n: usize) -> (Vec<u64>, F) {
        let w: Vec<u64> = (0..n).map(|_| self.read()).collect();
        let c = self.absorb(&w);
        (w, c)
    }
    /// n elements, and a nonce if g bits are ground
    fn elements(&mut self, n: usize, g: usize) -> (Vec<F>, F) {
        let (w, c) = self.words(3 * n + g.min(1));
        if g > 0 {
            self.and(self.ground, (1 << g) - 1, 0);
        }
        (w.chunks_exact(3).map(F::at).collect(), c)
    }
    fn inverse(&mut self, a: F) -> F {
        let h = a.inv();
        self.hint(&h.0);
        self.ok &= !a.is_zero();
        h
    }
    /// n cross rounds; the challenges, last first
    fn cross(&mut self, n: usize, c: &mut F, g: usize) -> Vec<F> {
        let mut o = vec![];
        for _ in 0..n {
            let (e, r) = self.elements(2, g);
            *c = r * (r * e[1] + *c) + e[0];
            o.insert(0, r);
        }
        o
    }
    fn tops(&mut self, l: usize) -> (Vec<u64>, F) {
        let x = self.f.levels[l];
        self.words(4 * x.t << cap(x.d))
    }

    /// Twelve rounds of Keccak, from the outputs back to the inputs.
    fn layers(&mut self, mut r: Vec<F>, wl: &[F; 4], v: &mut F) -> (Vec<F>, Layer) {
        let ia = |b: bool| if b { F([1, 0, 1]) } else { F([0, 1, 1]) }; // 1/Y, 1/(1 + Y)
        let l3 = [
            [F([1, 0, 0]), F([0, 0, 1]), F([1, 0, 1])],
            [F::ZERO, F([1, 1, 1]), F([0, 1, 1])],
            [F::ZERO, F([1, 1, 0]), F([1, 1, 0])],
        ];
        let scale = |a: &[F]| -> Vec<F> { (0..8).map(|i| a[i] * ia(i & 1 != 0) * ia(i & 2 != 0) * ia(i & 4 != 0)).collect() };
        let mut above: Option<Layer> = None;
        for k in RC[12..].iter().rev() {
            for x in r.iter_mut() {
                let (h, c) = self.elements(2, 0);
                *v += c * (c * h[1] + h[0]) + *x * (h[0] + h[1]);
                *x = c;
            }
            let mut z = vec![];
            for _ in 0..7 {
                let (h, c) = self.elements(3, 0);
                *v += c * (c * (c * h[2] + h[1]) + h[0]) + (h[0] + h[1] + h[2]).muly();
                z.push(c);
            }
            let (h, x) = self.elements(6, 0);
            *v += h.iter().rev().fold(F::ZERO, |s, a| (s + *a) * x)
                + sum(h.clone())
                + h.iter().rev().fold(F::ZERO, |s, a| (s + *a).muly());
            let (zl, zh) = (eq_table(&z[3..6], F::ONE), eq_table(&[z[2], z[1], z[0]], F::ONE));
            let ey: Vec<F> = (0..5)
                .map(|y| {
                    let e = l3[y % 3][0] + l3[y % 3][1] * x + l3[y % 3][2] * x.sq();
                    e * if y < 3 { z[6] + F::ONE } else { z[6] }
                })
                .collect();
            let p: Vec<F> = (0..5).map(|y| ey[y] * ia(y >= 3)).collect();
            let (a, c) = self.elements(5, 0);
            *v += a.iter().rev().fold(F::ZERO, |s, y| (s + *y) * c);
            let rc = sum((0..8).filter(|j| k >> j & 1 == 1).map(|j| zl[j])) * zh[0]
                + sum((1..8).filter(|j| k >> (8 * j + 7) & 1 == 1).map(|j| zh[j])) * zl[7];
            let mut t: Vec<F> = (0..5).map(|x| a[(x + 1) % 5] * a[(x + 2) % 5] + a[x] + a[(x + 2) % 5]).collect();
            t[0] += rc * ey[0];
            let (ql, qh) = (scale(&zl), scale(&zh));
            match &above {
                None => {
                    self.hint(&[0; 3]);
                    self.hint(&[0; 57]);
                    *v += dot(wl, &t[..4]) * p[0] * pack(1, &ql) * pack(8, &qh);
                }
                Some(o) => {
                    for y in [&[o.c][..], &o.ey, &o.zl[1..], &o.zh[1..]].concat() {
                        self.hint(&y.0);
                    }
                    let ps = sum(p.clone());
                    let col: Vec<F> = t.iter().map(|y| *y * ps).collect();
                    let al: Vec<F> = (0..25).map(|l| t[l % 5] * p[l / 5] + col[(l + 4) % 5]).collect();
                    *v += o.c * o.table(&al, &col, &ql, &qh);
                }
            }
            above = Some(Layer { c, ey, zl, zh });
        }
        (r, above.unwrap())
    }

    /// Up the tree from the digest x of the column with index bits `index`, in the stratum whose tags start at `base`.
    fn path(&mut self, l: u64, base: u64, mut x: [u64; 4], index: u64, d: usize) -> [u64; 4] {
        let node = |s: &mut Self, b: u64, slot: usize, arity: usize, i: u64, x: [u64; 4]| {
            let mut q = [[0; 4]; 3];
            for (n, y) in q.iter_mut().enumerate().take(arity) {
                *y = if n == slot { x } else { std::array::from_fn(|_| s.read()) };
            }
            let m = std::array::from_fn(|j| q[1 + j / 4][j % 4]);
            s.call(s.f.call_tag(NODE, l, b, base | i), SLOT[slot], q[0], m, x)[0]
        };
        let (mut h, mut b) = (d, 0);
        while h >= 3 {
            h -= 3;
            let (k, u) = ((index >> h & 7) as usize, index & ((1 << h) - 1));
            self.hint(&[k as u64 >> 2, k as u64 >> 1 & 1, k as u64 & 1]);
            let (lower, upper, at) = if k % 4 == 3 { (k / 4, 2, 5) } else { (k % 4, k / 4, k as u64 / 4) };
            x = node(self, b, lower, 3, u | at << h, x);
            x = node(self, b + 1, upper, 3, u, x);
            b += 2;
        }
        if h == 2 {
            self.hint(&[index >> 1 & 1]);
            x = node(self, b, (index >> 1 & 1) as usize, 2, index & 1, x);
        }
        if h > 0 {
            self.hint(&[index & 1]);
        }
        x
    }

    /// Opens level l. Adds the folded columns to c, and returns each point with its weight.
    #[allow(clippy::too_many_arguments)]
    fn query(&mut self, l: usize, gam: F, mask: u64, top: &[u64], cr: &[F], r0: &[F], c: &mut F) -> Vec<(F, u64)> {
        let (f, Level { t: n, d, g, .. }) = (self.f, self.f.levels[l]);
        let (per, jm, w) = (64 / d, f.lr - 4, f.width(l));
        let mut cw = vec![];
        for j in 0..n.div_ceil(per).div_ceil(8) {
            let tag = f.call_tag(SQUEEZE, 0, j as u64, self.steps - 1);
            cw.extend(self.call(tag, UPPER, self.last.0, self.last.1, [0; 4]).concat());
        }
        (0..4).for_each(|k| self.hint(&[omega(k << d), k << d]));
        let keep = mask ^ ((1 << d) - (1 << jm));
        let (mut points, mut cols, mut kept, mut off, mut weight) = (vec![], vec![], vec![], vec![], gam);
        for j in 0..n {
            let x = cw[j / per] >> (j % per * d) & ((1 << d) - 1);
            let (xm, base) = (x & keep, (j as u64) << d);
            let u: Vec<u64> = (0..w).map(|_| self.read()).collect();
            let mut y: [u64; 4] = u[..4].try_into().unwrap();
            for a in 0..1 + (w - 5) / 8 {
                let m = std::array::from_fn(|i| u.get(4 + 8 * a + i).copied().unwrap_or(0));
                y = self.call(f.call_tag(COLUMN, l as u64, a as u64, base | xm), 0, y, m, [0; 4])[0];
            }
            let y = self.path(l as u64, base, y, xm, d);
            let xo = (x ^ xm) & ((1 << jm) - 1);
            for h in (0..jm).step_by(3) {
                self.hint(&(h..jm.min(h + 3)).map(|i| xo >> i & 1).collect::<Vec<_>>());
            }
            self.c.names.push(Name::Word(xo));
            let root = if cap(d) == 0 { j } else { 2 * j + (xm & 1) as usize };
            self.ok &= y == top[4 * root..4 * root + 4];
            weight *= gam;
            points.push((weight, omega(base | xm | xo)));
            cols.push(u);
            kept.push(xm);
            off.push(xo);
        }
        for (a, (y, o)) in kept.chunks(per).zip(off.chunks(per)).enumerate() {
            let spread = |v: &mut dyn Iterator<Item = u64>| v.enumerate().fold(0, |s, (i, x)| s ^ kmul(x, 1 << (d * i)));
            let (s, e) = (spread(&mut y.iter().copied()), y.len() * d);
            self.and(cw[a], spread(&mut y.iter().map(|_| keep)), s);
            let s = s ^ spread(&mut o.iter().copied());
            if e == 64 {
                self.ok &= s == cw[a];
            } else {
                self.and(cw[a], (1 << e) - 1, s);
            }
        }
        self.and(self.ground, (1 << g) - 1, 0);
        let words = |cr: &[F], u: &[u64]| sum(cr.iter().zip(u).map(|(a, x)| a.mulk(*x)));
        if l == 0 {
            // a word holds two values of the subfield, which the conjugate sum separates
            let cb = monomials(&r0[1..].iter().map(|x| bar(*x)).collect::<Vec<_>>(), w);
            let p = sum(points.iter().zip(&cols).map(|(g, u)| g.0 * words(cr, u)));
            let gb = bar(gam);
            let q = cols.iter().rev().fold(F::ZERO, |s, u| (s + words(&cb, u)) * gb) * gb;
            *c += p + (r0[0] + F::k(cantor()[32])) * (p + bar(q));
        } else {
            *c += sum(points.iter().zip(&cols).map(|(g, u)| g.0 * sum(cr.iter().zip(u.chunks(3)).map(|(a, x)| *a * F::at(x)))));
        }
        points
    }

    /// The table's extension has the value v at pt.
    fn open(&mut self, mut top: Vec<u64>, pt: &[F], v: F, mask: u64) {
        let (f, nb) = (self.f, 7);
        let last = f.levels.len() - 1;
        let mut x: Vec<F> = pt[10 + nb..10 + nb + f.lr].iter().rev().copied().collect();
        x.extend(&pt[5 + nb..10 + nb]);
        x.extend(&pt[5..5 + nb]);
        let mut u: Vec<F> = x.iter().map(|x| *x * (*x + F::ONE).inv()).collect();
        for (a, b) in u.iter().zip(&x) {
            self.hint(&a.0);
            self.ok &= *b != F::ONE;
        }
        let (s, sg) = self.elements(32, f.grind.0);
        self.ok &= x.iter().fold(dot(&eq_table(&pt[..5], F::ONE), &s), |a, x| a * (*x + F::ONE)) == v;
        let cf = |z: usize, j: usize| (0..5).filter(|b| z >> b & 1 == 1).fold(1, |a, b| kmul(a, kfrob(cantor()[1 << b], 64 - j)));
        let md: Vec<F> = (0..32).map(|i| sum((0..8).map(|z| s[i / 8 * 8 + z].mulk(cf(z, i % 8))))).collect();
        let mut c = (0..32).rev().fold(F::ZERO, |c, j| c.sq() + sum((0..4).map(|z| md[8 * z + j % 8].mulk(cf(8 * z, j)))) * sg);
        let r0 = self.cross(nb, &mut c, f.grind.1);
        let (mut r, mut cr, mut points, mut outside) = (r0.clone(), monomials(&r0[1..], f.rows(0)), vec![], vec![]);
        for l in 1..=last {
            let (t, zt) = self.tops(l);
            let (w, gam) = self.words(4);
            c += gam * F::at(&w);
            outside.push((gam, zt));
            points.push(self.query(l - 1, gam, mask, &top, &cr, &r0, &mut c));
            top = t;
            let y = self.cross(f.levels[l].fold, &mut c, f.grind.1);
            cr = monomials(&y, f.rows(l));
            r = [y, r].concat();
        }
        let (w, gam) = self.words(3 * f.k(last) + 1);
        points.push(self.query(last, gam, mask, &top, &cr, &r0, &mut c));
        let rt = self.cross(f.m(last), &mut c, 0);
        let folded = dot(&w.chunks_exact(3).map(F::at).collect::<Vec<_>>(), &monomials(&rt, f.k(last)));
        let r = [rt, r].concat();
        let (mut a, mut sg) = (F::ZERO, sg);
        for _ in 0..32 {
            a += u.iter().zip(&r).fold(sg, |p, (x, y)| p * (*x + *y));
            u.iter_mut().for_each(|x| *x = x.sq());
            sg = sg.sq();
        }
        for (l, (g, z)) in outside.iter().enumerate() {
            a += basis_product(*g, *z, &r[..f.m(l)]);
        }
        for (l, q) in points.iter().enumerate() {
            a += sum(q.iter().map(|(g, z)| basis_product(*g, F::k(*z), &r[..f.m(l)])));
        }
        self.ok &= folded * a == c;
    }

    fn verify(&mut self, statement: &Statement) {
        let f = self.f;
        let (lr, o, pi) = (f.lr, f.o(), f.pi());
        let mask = self.read();
        let mut sw = statement.words();
        sw.push(mask);
        self.c.statement = sw.clone();
        self.absorb(&sw);
        self.and(mask, 0u64.wrapping_sub(1 << (lr - 4)), 0);
        let (top, p) = self.tops(0);
        let squares = |x: F, n: usize| -> Vec<F> { (0..n).map(|i| x.frob(i)).collect() };
        let r = squares(p, o + pi + 2);
        let ir = squares(self.inverse(p), o);
        let iq = squares(self.inverse(p + F::ONE), o);
        let th = [F::ONE, r[o + pi], r[o + pi + 1]];
        // step 1: all constraints, weighed by powers of p
        let on = (0..PORTS).fold(0, |s, j| s ^ kmul(sw[11 + 6 * j], 1 << j));
        let mut v = (0..pi).fold(F::k(on), |v, b| v * (r[o + b] + F::k(1 ^ 47 >> b & 1)));
        let fixed = (0..6).map(|b| F::k(1 << (1 << b)) * F::k(1 << (1 << b) ^ 1).inv());
        let mut x = vec![];
        for a in r[..o].iter().copied().chain(fixed).chain(r[o..o + pi].iter().copied()) {
            let (h, y) = self.elements(2, 0);
            v += (y + a) * h[0] + (y.sq() + a) * h[1];
            x.push(y);
        }
        let (xz, y) = (&x[o..o + 6], &x[o + 6..]);
        let (m, c1) = self.elements(2, 0);
        let ct = [c1, c1.sq(), F::ONE];
        let wp = eq_table(y, F::ONE);
        let weight = |e: &Term| (0..e.comp % 3).fold(th[e.comp / 3], |a, _| a.muly()).mulk(e.co) * wp[e.place()];
        let public = sum(f.terms.iter().map(|e| match e.src {
            Source::One => weight(e),
            Source::Statement(i) => weight(e).mulk(sw[i]),
            Source::Word(_) => F::ZERO,
        }));
        v += m[0] * (m[1] + c1) + ct[1] * (m[1] + public);
        // factors for terms of the next line and for sums over all lines
        let (mut next, mut all, mut pre) = (F::ZERO, F::ONE, F::ONE);
        for b in 0..o {
            let (u, w) = (x[b] * ir[b], (x[b] + F::ONE) * iq[b]);
            next += pre * (u + x[b]);
            pre *= w + x[b] + F::ONE;
            all *= u + w;
        }
        let rf = [F::ONE, next, all];
        // step 2: Keccak
        let w0 = ct[1] * sum(wp[..80].iter().copied());
        let start = [&y[..2], &x[..4], &x[6..o], &y[2..4], &x[4..6]].concat();
        let (ri, lf) = self.layers(start, &[w0, w0.muly(), w0.muly().muly(), w0 * th[1]], &mut v);
        // step 3: the weights on a line's bits, at the point pt
        let mut pt = vec![];
        for _ in 0..15 {
            let (h, y) = self.elements(2, 0);
            v = y * (y * h[1] + v + h[1]) + h[0];
            pt.insert(0, y);
        }
        let (ez, ew) = (eq_table(&pt[..6], F::ONE), eq_table(&pt[6..], F::ONE));
        let el = eq_table(&[ri[0], ri[1], ri[lr + 2], ri[lr + 3]], F::ONE);
        let lw: Vec<F> =
            (0..25).map(|l| if l < 21 { sum((0..15).map(|a| el[a] * ew[lane_source(a, l)])) } else { F::ZERO }).collect();
        let cl: Vec<F> = (0..5).map(|x| sum((0..5).map(|y| lw[x + 5 * y]))).collect();
        let al: Vec<F> = (0..25).map(|l| lw[l] + cl[(l + 4) % 5]).collect();
        let mut om = lf.c * lf.table(&al, &cl, &eq_table(&pt[..3], F::ONE), &eq_table(&pt[3..6], F::ONE));
        let byte: Vec<F> = (0..8).map(|b| sum((8 * b..8 * b + 8).map(|z| ez[z].mulk(1 << z)))).collect();
        for e in &f.terms {
            if let Source::Word(w) = e.src {
                let view = if e.bit { ez[e.j] } else { sum((0..8).filter(|b| e.j >> b & 1 == 1).map(|b| byte[b])) };
                om += ct[e.table] * weight(e) * rf[e.row] * ew[w] * view;
            }
        }
        om += bit_weights(f, &wp, &eq_table(xz, F::ONE), &ct, &ez, &ew);
        let w = F([self.read(), self.read(), self.read()]);
        self.hint(&w.0);
        self.ok &= om * w == v;
        self.open(top, &[&pt[..10], &ri[lr + 4..lr + 6], &pt[10..], &ri[2..2 + lr]].concat(), w, mask);
        self.ok &= self.at == self.proof.len();
    }
}

/// The part of the weights that comes from adders and borrows. wp and e weigh positions and bits of the constraints,
/// ew and ez words and bits of the line, and ct the tables A, B, C.
fn bit_weights(f: &Format, wp: &[F], e: &[F], ct: &[F; 3], ez: &[F], ew: &[F]) -> F {
    let mut v: Vec<[F; 32]> = (0..f.halves()).map(|h| std::array::from_fn(|z| ew[G + h / 2] * ez[32 * (h % 2) + z])).collect();
    // a sum s of x and y, with k = s + x + y: A = (k + x) << 1, B = (k + y) << 1, C = k + (k << 1)
    let up: Vec<F> = (0..64).map(|z| if z % 32 < 31 { e[z + 1] } else { F::ZERO }).collect();
    let on_k: Vec<F> = (0..64).map(|z| e[z] + up[z] * (F::ONE + ct[0] + ct[1])).collect();
    let (mut total, zero) = (F::ZERO, [F::ZERO; 32]);
    for g in &f.gates {
        match *g {
            Gate::Rot { x, y, r } => v.push(std::array::from_fn(|z| v[x][(z + r as usize) % 32] + v[y][(z + r as usize) % 32])),
            Gate::Add { i, x, y } => {
                let (s, x, y, o) = (&v[sum_half(i)], x.map_or(&zero, |x| &v[x]), y.map_or(&zero, |y| &v[y]), 32 * (i % 2));
                let k: [F; 32] = std::array::from_fn(|z| s[z] + x[z] + y[z]);
                total += wp[sum_place(i)]
                    * (dot(&on_k[o..o + 32], &k) + ct[0] * dot(&up[o..o + 32], x) + ct[1] * dot(&up[o..o + 32], y));
            }
        }
    }
    // a borrow word d of x - y, with k = d << 1 along the quad: A = x + k, B = y + k, C = y + d
    let (plain, shifted) = (dot(e, ez), dot(&e[1..], &ez[..63]));
    for i in 0..8 {
        let (x, y, d) = (ew[if i < 4 { ZL + i } else { G + i - 4 }], ew[if i < 4 { G + i } else { ZH + i - 4 }], ew[BORROWS + i]);
        let k = d * shifted + if i % 4 > 0 { ew[BORROWS + i - 1] * e[0] * ez[63] } else { F::ZERO };
        total += wp[248 + i] * (ct[0] * (x * plain + k) + ct[1] * (y * plain + k) + (y + d) * plain);
    }
    total
}

fn run(f: &Format, statement: &Statement, proof: &[u64]) -> (bool, Columns) {
    let mut r = Run { f, proof, at: 0, ok: true, cv: f.fd, steps: 0, last: Default::default(), ground: 0, c: Default::default() };
    r.verify(statement);
    (r.ok, r.c)
}
/// Whether the proof is accepted. The caller tests that each port's `on` is a bit, and what hist and the ports must be.
pub fn verify(f: &Format, statement: &Statement, proof: &[u64]) -> bool {
    run(f, statement, proof).0
}
/// The words that an outer circuit needs to verify the proof, whether or not it is accepted.
pub fn columns(f: &Format, statement: &Statement, proof: &[u64]) -> Columns {
    run(f, statement, proof).1
}
