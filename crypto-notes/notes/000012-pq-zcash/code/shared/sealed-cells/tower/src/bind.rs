//! An experiment on Bind. One slot holds a value proof whose hint v1 is false. The elements that define the claims of an authority proof
//! are taken as free words, as a faulty verifier of that proof might leave them, and one of them is chosen to cancel the false claim.
use crate::{Kind, Layout};
use base::{hk_in, A::N};
use prover::{circuit::*, fast::Pv, field::*, hash::T_ACC, region::Region, verify::*};
use rayon::prelude::*;
use step::{fold::{self, Claim, Row, Second, Sel}, Object, Registry};

/// The words that a slot gives the fold, and the elements of its claims in the order in which Bind hashes them.
/// With a region, v holds four hints, and the elements xq, p and rs follow those of the two matrix claims.
#[derive(Clone)]
struct Slot { id: usize, rank: u64, statement: [u64; 4], state: [u64; 4], v: Vec<F>, e: Vec<F>, nb: usize, acc: Vec<u64> }
fn slot(r: &Registry, o: &Object) -> Slot {
    let (mut c, st) = (Cx::native(), r.statement(o));
    let (key, x) = (c.cd(&r.reg), [st[0], st[1], st[2], st[3], o.id as u64, o.rank, 0].map(|w| c.ck(w)));
    let k = verify_in(&mut c, r.c[o.id].as_ref().unwrap(), key, &x, &o.proof);
    assert!(c.ok);
    let mut e: Vec<F> = k.alpha.iter().chain([&k.z, &k.s6]).chain(&k.xw).chain(&k.rl).chain(&k.s).chain(&k.coef).chain(&k.xg).chain(&k.rw).map(|x| x.v).collect();
    let mut v = vec![Fv::pack(&k.v1).v, Fv::pack(&k.v2).v];
    if let Some(q) = &k.reg {
        let x = q.product.as_ref().unwrap();
        e.extend(x.row[4..8].iter().chain(&x.lane).chain(&x.row[8..]).chain(&x.row[..4]).chain(&q.y[8..]).map(|x| x.v));
        v.extend([Fv::pack(&q.v3).v, Fv::pack(&x.v4).v]);
    }
    Slot { id: o.id, rank: o.rank, statement: st, state: base::val(&k.st), v, e, nb: r.entry(o.id).shape.nb, acc: o.acc.clone() }
}
impl Slot {
    /// alpha, (z, s6), xw, rl, s, coef, xg, rw
    fn parts(&self) -> [&[F]; 8] { let mut e = &self.e[..]; [2, 2, 8, 8, 64, 32, self.nb + 2, self.nb + 8].map(|n| { let (a, b) = e.split_at(n); e = b; a }) }
    fn tables(&self, r: &Registry) -> [Pv; 2] {
        let [al, z, xw, rl, s, coef, xg, rw] = self.parts();
        let quotients = (0..64).map(|i| z[1] * (z[0] + F::k(omega(i))).inv()).collect();
        [Pv::new(eq_table(xw, F::ONE), quotients, rl, &[]).raw(s.to_vec()).block(0, [al[0], al[1], F::ONE]),
            Pv::at(xg, &rw[..8], &rw[8..]).glue(0, r.c[self.id].as_ref().unwrap(), coef).id(self.id)]
    }
    /// The points x, y, lane and row of the region's claims.
    fn points(&self, q: &Region) -> [Vec<F>; 4] {
        let ([_, _, xw, rl, _, _, xg, _], more) = (self.parts(), &self.e[126 + 2 * self.nb..]);
        let (xq, rest) = more.split_at(more.len() - 4 - q.s);
        [[xw, &xg[2..2 + q.s]].concat(), [rl, &rest[4..]].concat(), xq[4..10].to_vec(), [&rest[..4], &xq[..4], &xq[10..]].concat()]
    }
    /// The true values of the claims.
    fn values(&self, r: &Registry) -> Vec<F> {
        let mut v: Vec<F> = self.tables(r).iter().map(Pv::val).collect();
        if let Some(q) = &r.entry(self.id).region {
            let ([al, z, _, _, s, ..], [x, y, lane, row]) = (self.parts(), self.points(q));
            v.extend([region_value(q, [al[0], al[1]], z[0], &x, &y, s).0, product_value(q.x.as_ref().unwrap(), &lane, &row, &y, s)]);
        }
        v
    }
    fn claims(&self, c: &Cx, r: &Registry, ib: usize, out: &mut Vec<Claim>, second: &mut Vec<Second>) {
        let f = |x: &[F]| x.iter().map(|v| c.cf(*v)).collect::<Vec<Fv>>();
        if let Some(d) = r.format[self.id] {
            let (p, o) = (f(&fold::elems(&self.acc)), d.ng + d.nb + 8);
            out.push(Claim { row: Row::Eq(p[..d.ng].to_vec()), sel: Sel::Eq(p[o..d.rounds()].to_vec()), blk: p[d.ng..o - 8].to_vec(), word: p[o - 8..o].to_vec(), v: p[d.rounds()].clone(), tables: None, copy: 0 });
        }
        let ([al, z, xw, rl, s, coef, xg, rw], [m1, m2]) = (self.parts(), self.tables(r));
        if let Some(q) = &r.entry(self.id).region {
            let ([x, y, lane, row], words) = (self.points(q), |v: F| v.0.map(|w| c.ck(w)));
            let (_, a, g) = region_value(q, [al[0], al[1]], z[0], &x, &y, s);
            let product = Some(ProductClaim { lane: f(&lane), row: f(&row), v4: words(self.v[3]), g: None });
            second.push(Second::Region { k: RegionClaims { x: f(&x), y: f(&y), v3: words(self.v[2]), a, g, product }, alpha: [c.cf(al[0]), c.cf(al[1])], z: c.cf(z[0]), s: f(s), skip: out.len() });
        }
        let id = (0..ib).map(|b| c.cf(F::k((self.id >> b & 1) as u64))).collect();
        out.push(Claim { row: Row::Skip(f(xw), c.cf(z[0]), c.cf(z[1])), sel: Sel::Tab(f(&[al[0], al[1], F::ONE]), vec![]), blk: f(s), word: f(rl), v: c.cf(self.v[0]), tables: Some((0, m1)), copy: 0 });
        out.push(Claim { row: Row::Eq(f(xg)), sel: Sel::Tab(f(coef), id), blk: f(&rw[8..]), word: f(&rw[..8]), v: c.cf(self.v[1]), tables: Some((self.id, m2)), copy: 0 });
    }
}
/// The fold's transcript of a dr step up to its batching challenge.
/// The pair of slots is repeated n times.
fn transcript(c: &mut Cx, r: &Registry, l: &Layout, p: &Slot, a: &Slot, bind: bool, n: usize) -> Tr {
    let (key, rank) = (c.cd(&r.reg), c.ck(l.inner.0));
    let mut tr = Tr::derive(c, r.p.kdf, key, T_ACC, l.id(Kind::Dr) as u64, &rank);
    let digest = hk_in(c, "fb", &[N(&a.statement), N(&a.e.iter().flat_map(|x| x.0).collect::<Vec<_>>())]).1;
    let head = |s: &Slot| [&s.state[..], &[s.id as u64 + 256 * s.rank], &s.v[0].0].concat();
    let heads = [head(p), if bind { base::val(&digest).to_vec() } else { vec![] }, head(a)].concat();
    let region: Vec<u64> = a.v[2..].iter().flat_map(|x| x.0).collect();
    tr.fresh(c, &[heads.repeat(n), [p.v[1].0, a.v[1].0].concat().repeat(n), region.repeat(n)].concat()); tr
}
/// The accumulator, if the fold's last test passes.
fn folded(r: &Registry, l: &Layout, p: &Slot, a: &Slot, bind: bool, n: usize) -> Option<Vec<u64>> {
    let (mut c, d, mut cl, mut sec) = (Cx::native(), r.format[l.id(Kind::Dr)].unwrap(), vec![], vec![]);
    let mut tr = transcript(&mut c, r, l, p, a, bind, n);
    for _ in 0..n { p.claims(&c, r, d.ib, &mut cl, &mut sec); a.claims(&c, r, d.ib, &mut cl, &mut sec); }
    let acc = fold::fold(&mut c, Some(&r.c), d, &mut tr, &mut cl, &mut sec, &[], F::ZERO, false);
    c.ok.then(|| acc.iter().map(|x| x.v()).collect())
}
fn accepted(r: &Registry, l: &Layout, p: &Slot, a: &Slot, bind: bool) -> bool {
    folded(r, l, p, a, bind, 1).is_some_and(|acc| fold::decide(&r.c, r.format[l.id(Kind::Dr)].unwrap(), &acc))
}
/// For each element in which the claims are affine: whether the cancellation passes the fold and the decision, without Bind and with it,
/// or None if no claim depends on the element. That leaves out z, and with a region s6, which the region's prover derives from z.
pub fn experiment(r: &Registry, l: &Layout, value: &Object, authority: &Object) -> Vec<(usize, Option<[bool; 2]>)> {
    let (mut p, a) = (slot(r, value), slot(r, authority));
    assert!(a.values(r) == a.v && accepted(r, l, &p, &a, true) && accepted(r, l, &p, &a, false));
    // the fold here is that of the circuit
    let step = r.step(l.id(Kind::Dr), l.inner.0, &[value, authority, value, authority], &crate::apps::Choices::default(), &Default::default());
    assert!(folded(r, l, &p, &a, true, 2) == Some(step.unwrap().acc));
    p.v[0] += F::ONE;
    assert!(!accepted(r, l, &p, &a, true) && !accepted(r, l, &p, &a, false));
    let at = |i: usize, x: F| { let mut b = a.clone(); b.e[i] = x; b };
    (0..a.e.len()).into_par_iter().filter(|i| *i != 2 && (*i != 3 || a.v.len() == 2)).map(|i| {
        let (v0, v1) = (at(i, F::ZERO).values(r), at(i, F::ONE).values(r));
        (i, (v0 != v1).then(|| [false, true].map(|bind| {
            // claims are numbered: P's two, the accumulator of the authority proof if it has one, and its own
            let mu = transcript(&mut Cx::native(), r, l, &p, &a, bind, 1).chal().v;
            let first = (0..2 + !a.acc.is_empty() as usize).fold(F::ONE, |w, _| w * mu);
            let error = |v: &[F]| v.iter().zip(&a.v).rev().fold(F::ZERO, |s, (x, y)| s * mu + *x + *y) * first;
            accepted(r, l, &p, &at(i, (F::ONE + error(&v0)) * (error(&v0) + error(&v1)).inv()), bind)
        })))
    }).collect()
}
