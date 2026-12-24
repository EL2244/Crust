//! Accumulation (Theorem B9 and Lemma ACC2): the hints of all slots of a lane are reduced to one evaluation of each table
//! and one claim that the glue stage takes over.
use crate::oracle::*;
use crate::program::*;
use crate::tower::*;
use base::need;
use prover::{
    circuit::*,
    fast::{accumulate, Pv},
    field::*,
    second,
    verify::dot,
};
use rayon::prelude::*;

/// The table M of a lane: the matrices of one call under id 0 and the circuit's under id 1,
/// or the table of the registry if the wallet proofs carry an accumulator.
pub struct Matrices {
    pub wallet: Wallet,
    pub table: Vec<Option<Circuit>>,
    pub id: usize,
    pub ng: usize,
    pub ib: usize,
    pub nb: usize,
}
impl Matrices {
    pub fn new(r: &step::Registry, id: usize, rank: u64) -> Matrices {
        let ci = r.c[id].clone().unwrap();
        match r.format[id] {
            Some(d) => {
                let wallet = Wallet { rank, acc: d.len(), circuit: ci };
                Matrices { wallet, table: r.c[..1 << d.ib].to_vec(), id, ng: d.ng, ib: d.ib, nb: d.nb }
            }
            None => Matrices::alone(ci, rank),
        }
    }
    pub fn alone(ci: Circuit, rank: u64) -> Matrices {
        let wallet = Wallet { rank, acc: 0, circuit: ci.clone() };
        Matrices { wallet, id: 1, ng: ci.sh.ng().max(14), ib: 1, nb: ci.sh.nb, table: vec![None, Some(ci)] }
    }
    pub fn circuit(&self) -> &Circuit {
        &self.wallet.circuit
    }
    /// rows, blocks, words, selector
    pub fn vars(&self) -> usize {
        self.ng + self.nb + 8 + 5 + self.ib
    }
    /// The evaluators against sums over entries, at a point.
    pub fn agree(&self, p: &[F]) -> bool {
        let d = step::Format { ng: self.ng, ib: self.ib, nb: self.nb, n2: 0 };
        self.tables(p).val() == step::fold::evaluate(&self.table, d, &p[..self.vars()])
            && self.circuit().reg.as_ref().is_none_or(|q| {
                second::value(q, &p[..second::vars(q)]) == second::value_from_text(q, &p[..second::vars(q)])
            })
    }
    pub fn tables(&self, a: &[F]) -> Pv {
        let o = self.ng + self.nb;
        Pv::at(&a[..self.ng], &a[o..o + 8], &a[self.ng..o]).all(&self.table, &a[o + 8..self.vars()])
    }
}

/// What step 3 starts from: the point r', the claim, lambda, and the coefficient of each export in g_0 + g_1 Y + g_2 Y^2.
pub struct Added {
    pub point: Vec<F>,
    pub claim: T,
    pub lambda: T,
    pub exports: Vec<F>,
}
impl Added {
    /// psi(Y^n)
    pub fn psi(&self) -> [T; 5] {
        hankel([T::ONE, self.lambda, self.lambda * self.lambda])
    }
}

fn coins(t: &mut impl Channel, n: usize) -> Vec<F> {
    t.draw(None, 2 * n).chunks(2).map(|c| F([c[0].0 as u64, (c[0].0 >> 64) as u64, c[1].0 as u64])).collect()
}
fn send(t: &mut impl Channel, v: &mut [F]) {
    let mut w: Vec<u64> = v.iter().flat_map(|x| x.0).collect();
    t.words(&mut w);
    for (x, c) in v.iter_mut().zip(w.chunks(3)) {
        *x = F([c[0], c[1], c[2]]);
    }
}
fn read(t: &mut Reader, n: usize) -> Vec<F> {
    let mut v = vec![F::ZERO; n];
    send(t, &mut v);
    v
}
fn sum_rounds(t: &mut Reader, n: usize, v: &mut F) -> Vec<F> {
    (0..n)
        .map(|_| {
            let m = read(t, 2);
            let x = coins(t, 1)[0];
            *v = m[0] + x * (*v + m[1] + x * m[1]);
            x
        })
        .collect()
}

/// The claim after an eq round at r with message h_1, h_2, ..
fn next(v: F, r: F, h: &[F], z: F) -> F {
    v + r * h.iter().fold(F::ZERO, |s, x| s + *x) + h.iter().rev().fold(F::ZERO, |s, x| (s + *x) * z)
}

/// A sum of products of factors; a factor is a combination of exports.
#[derive(Default)]
pub struct Bracket {
    pub factors: Vec<Vec<(usize, F)>>,
    pub terms: Vec<(F, Vec<usize>)>,
}
impl Bracket {
    fn factor(&mut self, f: Vec<(usize, F)>) -> usize {
        self.factors.push(f);
        self.factors.len() - 1
    }
    fn table(&mut self, first: usize, e: &[F]) -> usize {
        self.factor(e.iter().enumerate().map(|(i, x)| (first + i, *x)).collect())
    }
    /// eq(arguments, a), with the arguments padded by zeros: the factors, and the public part
    fn eq(&mut self, p: &Point, a: &[F], k: &mut F) -> Vec<usize> {
        let mut i = 0;
        let f = p
            .iter()
            .map(|(first, n)| {
                let mut c = vec![F::ONE];
                for x in &a[i..i + n] {
                    c = c.iter().map(|y| *y * (F::ONE + *x)).chain(c.iter().copied()).collect();
                }
                i += n;
                self.table(*first, &c)
            })
            .collect();
        for x in &a[i..] {
            *k = *k * (F::ONE + *x);
        }
        f
    }
    pub fn degree(&self) -> usize {
        self.terms.iter().map(|t| t.1.len()).max().unwrap()
    }
    fn value(&self, f: &[F]) -> F {
        self.terms.iter().fold(F::ZERO, |s, t| s + t.1.iter().fold(t.0, |p, i| p * f[*i]))
    }
}
/// second: the point b and the value T' of the region's table
pub fn bracket(r: &Reads, m: &Matrices, a: &[F], t: F, eta: F, kappa: F, second: Option<(&[F], F)>) -> Bracket {
    let (rows, rest) = a.split_at(m.ng);
    let (blocks, rest) = rest.split_at(m.nb);
    let (words, sel) = rest.split_at(8);
    let (mut b, one, e32) = (Bracket::default(), F::ONE, eq_table(&sel[..5], F::ONE));
    let pad = |x: &[F]| x.iter().fold(one, |s, y| s * (one + *y));
    let mut k = t * pad(&sel[5..]) * pad(&rows[14..]) * pad(&blocks[6..]);
    let mut f = [b.eq(&r.xw, &rows[..8], &mut k), b.eq(&r.rl, words, &mut k)].concat();
    f.extend([
        b.table(r.lag, &eq_table(&rows[8..14], one)),
        b.table(r.s, &eq_table(&blocks[..6], one)),
        b.factor(vec![(r.alpha, e32[0]), (r.alpha + 1, e32[1]), (r.one, e32[2])]),
    ]);
    b.terms.push((k, f));
    let mut k = t * eta * eq_table(&sel[5..], one)[m.id];
    let mut f = [b.eq(&r.xg, rows, &mut k), b.eq(&r.block, blocks, &mut k), b.eq(&r.word, words, &mut k)].concat();
    f.push(b.table(r.coef, &e32));
    b.terms.push((k, f));
    let v = b.table(r.v, &[one, eta, eta * eta][..2 + r.carried.is_some() as usize]);
    b.terms.push((kappa, vec![v]));
    if let Some(p) = &r.carried {
        let mut k = t * eta * eta;
        let f = b.eq(p, a, &mut k);
        b.terms.push((k, f));
    }
    if let (Some((p, t2)), Some([x, y, lane, row]), Some(q)) = (second, &r.region, &m.circuit().reg) {
        let (lanes, rest) = p.split_at(12);
        let (rows, rest) = rest.split_at(second::nr(q));
        let (blocks, rest) = rest.split_at(q.s);
        let (mut k, e4) = (kappa * kappa * t2, eq_table(&rest[8..], one));
        let mut both = b.eq(y, &[&rest[..8], blocks].concat(), &mut k);
        both.push(b.table(r.s, &eq_table(&lanes[6..], one)));
        let (mut k3, mut k4) = (k, k * eta * e4[3]);
        let mut f = [b.eq(x, rows, &mut k3), both.clone()].concat();
        f.extend([
            b.table(r.lag, &eq_table(&lanes[..6], one)),
            b.factor(vec![(r.alpha, e4[0]), (r.alpha + 1, e4[1]), (r.one, e4[2])]),
        ]);
        b.terms.push((k3, f));
        let f = [b.eq(lane, &lanes[..6], &mut k4), b.eq(row, rows, &mut k4), both].concat();
        b.terms.push((k4, f));
        let v = b.table(r.v + 2, &[one, eta]);
        b.terms.push((kappa * kappa * kappa, vec![v]));
    }
    assert!(b.degree() <= 13 && b.factors.len() <= 48);
    b
}
fn finish(t: &mut impl Channel, p: &Program, b: &Bracket, point: Vec<F>, f: &[F]) -> (Added, Vec<F>) {
    let beta = coins(t, 1)[0];
    let bp: Vec<F> = std::iter::successors(Some(F::ONE), |x| Some(*x * beta)).take(f.len()).collect();
    let lambda = T::of(t.coin(1));
    let mut exports = vec![F::ZERO; p.exports.len()];
    for (g, w) in b.factors.iter().zip(&bp) {
        for (i, c) in g {
            exports[*i] += *w * *c;
        }
    }
    let s = dot(&bp, f).0;
    (Added { point, claim: T(s[0], 0) + lambda.scale(s[1]) + (lambda * lambda).scale(s[2]), lambda, exports }, bp)
}

pub fn check(t: &mut Reader, p: &Program, m: &Matrices, bits: usize) -> Option<Added> {
    let c = coins(t, bits + 1);
    let (r0, eta) = (&c[..bits], c[bits]);
    let v = read(t, 1)[0];
    let mut w = v;
    let a = sum_rounds(t, m.vars(), &mut w);
    let second = m.circuit().reg.as_ref().map(|q| {
        let v = read(t, 1)[0];
        let mut w = v;
        let b = sum_rounds(t, second::vars(q), &mut w);
        (b, read(t, 1)[0], v, w)
    });
    let value = read(t, 1)[0];
    let kappa = coins(t, 1)[0];
    let br = bracket(&p.reads, m, &a, value, eta, kappa, second.as_ref().map(|s| (&s.0[..], s.1)));
    let mut claim = w + kappa * v;
    if let Some(s) = &second {
        claim += kappa * kappa * (s.3 + kappa * s.2);
    }
    let mut point = vec![];
    for r in r0 {
        let h = read(t, br.degree());
        let z = coins(t, 1)[0];
        claim = next(claim, *r, &h, z);
        point.push(z);
    }
    let f = read(t, br.factors.len());
    let mut ok = need("seal.acc.slots", br.value(&f) == claim) && need("seal.acc.matrix", m.tables(&a).val() == value);
    if let Some(s) = &second {
        ok = ok && need("seal.acc.region", second::value(m.circuit().reg.as_ref().unwrap(), &s.0) == s.1);
    }
    ok.then(|| finish(t, p, &br, point, &f).0)
}

/// Where a cheating sealer hides a false hint: in T, in T', or in the values of the factors.
#[derive(Clone, Copy, Default, PartialEq)]
pub enum Lie {
    #[default]
    None,
    Matrix,
    Region,
    Factor,
}

/// slots: the padded list. Returns also g(i) for each slot.
pub fn prove(
    t: &mut impl Channel,
    p: &Program,
    m: &Matrices,
    bits: usize,
    slots: &[&Slot],
    lie: Lie,
) -> (Added, Vec<F>) {
    let c = coins(t, bits + 1);
    let (r0, eta, at) = (&c[..bits], c[bits], p.reads.v);
    let e = eq_table(r0, F::ONE);
    let hints = |j: usize| {
        slots.iter().zip(&e).fold(F::ZERO, |s, (x, e)| {
            s + *e
                * (x.exports[at + j]
                    + eta * x.exports[at + j + 1]
                    + if m.wallet.acc > 0 { eta * eta * x.exports[at + 2] } else { F::ZERO })
        })
    };
    let (mut w, mut w2) = (hints(0), F::ZERO);
    send(t, &mut [w]);
    // a slot that is repeated enters once, with the sum of its weights
    let mut weight: Vec<(&Slot, F)> = vec![];
    let mut seen = std::collections::HashMap::new();
    for (x, e) in slots.iter().zip(&e) {
        let i = *seen.entry(*x as *const Slot as usize).or_insert_with(|| {
            weight.push((*x, F::ZERO));
            weight.len() - 1
        });
        weight[i].1 += *e;
    }
    fn round(t: &mut impl Channel, p: &mut Vec<F>, w: &mut F, mut h: [F; 2]) -> F {
        send(t, &mut h);
        let x = coins(t, 1)[0];
        p.push(x);
        *w = h[0] + x * (*w + h[1] + x * h[1]);
        x
    }
    let mut a = vec![];
    let (cl, mu): (Vec<&Pv>, Vec<F>) =
        weight.iter().flat_map(|(x, e)| x.tables.iter().zip([*e, *e * eta, *e * eta * eta])).unzip();
    let mut value = accumulate(&m.table, (m.ng, m.ib, m.nb), &cl, &mu, |h| round(t, &mut a, &mut w, h));
    let factors = |br: &Bracket| -> Vec<Vec<F>> {
        slots
            .par_iter()
            .map(|x| br.factors.iter().map(|g| g.iter().fold(F::ZERO, |s, (i, c)| s + *c * x.exports[*i])).collect())
            .collect()
    };
    let total = |br: &Bracket| factors(br).iter().zip(&e).fold(F::ZERO, |s, (f, e)| s + *e * br.value(f));
    if lie == Lie::Matrix {
        value = w * total(&bracket(&p.reads, m, &a, F::ONE, eta, F::ZERO, None)).inv();
    }
    let reads = &p.reads;
    let second = m.circuit().reg.as_ref().map(|q| {
        w2 = hints(2);
        send(t, &mut [w2]);
        let shared = second::Shared::default();
        let mut p = second::Prover::new(q, &shared, weight.iter().flat_map(|x| x.0.second.clone()).collect(), &mu);
        let mut b = vec![];
        for _ in 0..second::vars(q) {
            let x = round(t, &mut b, &mut w2, p.msg());
            p.bind(x);
        }
        let mut v = p.value();
        if lie == Lie::Region {
            v = w2
                * (total(&bracket(&reads, m, &a, F::ZERO, eta, F::ONE, Some((&b, F::ONE)))) + hints(0) + hints(2))
                    .inv();
        }
        send(t, &mut [v]);
        (b, v)
    });
    send(t, &mut [value]);
    let kappa = coins(t, 1)[0];
    let br = bracket(&p.reads, m, &a, value, eta, kappa, second.as_ref().map(|s| (&s.0[..], s.1)));
    let (nf, deg) = (br.factors.len(), br.degree());
    let first = factors(&br);
    let mut claim =
        w + kappa * hints(0) + if second.is_some() { kappa * kappa * (w2 + kappa * hints(2)) } else { F::ZERO };
    let (mut f, mut point) = (first.clone(), vec![]);
    for i in 0..bits {
        if f.len() % 2 == 1 {
            f.push(vec![F::ZERO; nf]);
        }
        let e = eq_table(&r0[i + 1..], F::ONE);
        let mut h = f
            .par_chunks(2)
            .zip(&e)
            .map(|(q, e)| {
                let mut h = vec![F::ZERO; deg + 1];
                for (k, fs) in &br.terms {
                    let mut c = vec![*k * *e];
                    for j in fs {
                        let (u, d) = (q[0][*j], q[0][*j] + q[1][*j]);
                        c.push(F::ZERO);
                        for n in (0..c.len()).rev() {
                            c[n] = c[n] * u + if n > 0 { c[n - 1] * d } else { F::ZERO };
                        }
                    }
                    for (h, c) in h.iter_mut().zip(c) {
                        *h += c;
                    }
                }
                h
            })
            .reduce(|| vec![F::ZERO; deg + 1], |a, b| a.iter().zip(&b).map(|(x, y)| *x + *y).collect());
        send(t, &mut h[1..]);
        let z = coins(t, 1)[0];
        claim = next(claim, r0[i], &h[1..], z);
        f = f.par_chunks(2).map(|q| q[0].iter().zip(&q[1]).map(|(x, y)| *x + z * (*x + *y)).collect()).collect();
        point.push(z);
    }
    if lie == Lie::Factor {
        let (d, i) = ((claim + br.value(&f[0])) * kappa.inv(), br.terms[2].1[0]);
        f[0][i] += d;
    }
    send(t, &mut f[0]);
    let (added, bp) = finish(t, p, &br, point, &f[0]);
    (added, first.iter().map(|x| dot(&bp, x)).collect())
}
