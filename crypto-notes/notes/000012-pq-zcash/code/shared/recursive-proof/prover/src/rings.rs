//! The tables of regions, beside the master table: their value at a claim, and the prover's part in a fold with several tables.
//! A table's index bits are, in this order: row lane 6, column lane 6, the rest of the row nr, block s, word 8, matrix 2
//! (standard-parts design, F.3). In a fold it is read on the first coordinates of the point, as constant in the others.
use crate::field::*;
use crate::lane::{Columns, Phi, Rows};
use crate::node::{Claim, Dims, Oracle};
use crate::product::{gate_weights, Known, LanePhi};
use crate::prove::{fold1, sum_msg};
use crate::region::Region;
use crate::shape::Ring;
use crate::verify::RingClaim;
use std::rc::Rc;

/// The claim that evaluates the table of g at a point.
pub fn at_point(g: &Ring, p: &[F]) -> RingClaim {
    let (eq, b) = (|p: &[F]| eq_table(p, F::ONE), 12 + g.nr());
    let (lanes, cols) = ([eq(&p[..6]), eq(&p[6..12])], [&p[b + g.s..b + g.s + 8], &p[b..b + g.s]].concat());
    RingClaim { table: g.table, lanes, rows: p[12..b].to_vec(), cols, coef: eq(&p[b + g.s + 8..g.bits()]).try_into().unwrap() }
}
fn bit_part(c: &RingClaim) -> Option<[F; 3]> {
    Some([c.coef[0], c.coef[1], c.coef[2]]).filter(|x| *x != [F::ZERO; 3])
}
/// The true value of a claim on the table of q.
pub fn value(q: &Region, c: &RingClaim) -> F {
    value_with(q, c, &mut Known::default())
}
fn value_with(q: &Region, c: &RingClaim, known: &mut Known) -> F {
    let [lr, lc] = &c.lanes;
    let y = q.pl.columns(&c.cols);
    let bits = bit_part(c).map_or(F::ZERO, |k| q.pl.eval(k, &c.rows, &y, &q.pl.phi(lr, lc)));
    bits + q.x.as_ref().filter(|_| !c.coef[3].is_zero()).map_or(F::ZERO, |x| c.coef[3] * x.eval(&c.rows, &y.all, lr, lc, known))
}
type Pair = (Vec<F>, Vec<F>);
/// The sumcheck on one table, round by round.
pub struct Folding<'a> {
    q: &'a Region,
    g: Ring,
    claims: Vec<RingClaim>,
    p: Vec<F>,
    /// for each claim: the weights of the nodes, and of the places
    aux: Vec<(Vec<F>, Columns)>,
    /// the values of the lane's leaves, and the point on its groups, until the rounds on slot and gate are over
    leaves: Vec<(usize, Vec<F>)>,
    ps: Vec<Pair>,
    rows: Vec<Rows<'a>>,
    /// the matrices under the weights of the lanes
    phi: Option<(Rc<Phi>, Option<LanePhi>)>,
    /// the weight of each claim on the coordinates so far
    w: Vec<F>,
    /// the four matrices at the point so far, on the coordinates that remain
    m: Vec<Vec<F>>,
}
fn scaled(v: &[F], s: F) -> Vec<F> {
    v.iter().map(|x| *x * s).collect()
}
/// The sum of c_i v_i over tables in groups of eight.
fn combine(c: &[F; 4], v: &[Vec<F8>], i: usize) -> F8 {
    let mut s = W8::zero();
    (0..4).filter(|k| !c[*k].is_zero()).for_each(|k| s.fma(F8::all(&c[k]), v[k][i]));
    s.red()
}
impl<'a> Folding<'a> {
    pub fn new(q: &'a Region, g: Ring, claims: &[(RingClaim, F)]) -> Folding<'a> {
        let (mut aux, mut ps, mut cl) = (vec![], Vec::<Pair>::new(), vec![]);
        // equal claims are taken together
        let mut all: Vec<(RingClaim, F)> = vec![];
        for (c, mu) in claims.iter().filter(|c| c.0.table == g.table) {
            match all.iter_mut().find(|x| x.0 == *c) {
                Some(x) => x.1 += *mu,
                None => all.push((c.clone(), *mu)),
            }
        }
        for (mut c, mu) in all {
            c.rows.resize(g.nr(), F::ZERO);
            let (mut t, mut a, cw) = (vec![F::ZERO; 4096], vec![], q.pl.columns(&c.cols));
            if let Some(k) = bit_part(&c) {
                a = q.pl.back(k, &c.rows);
                t = q.pl.lanes(k, &a, &c.rows, &cw);
            }
            ps.push((c.lanes[1].iter().flat_map(|e| scaled(&c.lanes[0], *e * mu)).collect(), t));
            aux.push((a, cw));
            cl.push(c);
        }
        let some: Vec<usize> = (0..cl.len()).filter(|i| q.x.is_some() && !cl[*i].coef[3].is_zero()).collect();
        for c in some.chunks(8) {
            let t =
                q.x.as_ref()
                    .unwrap()
                    .lanes(&c.iter().map(|i| (cl[*i].coef[3], &cl[*i].rows[..], &aux[*i].1.all[..])).collect::<Vec<_>>());
            c.iter().zip(t).for_each(|(i, t)| ps[*i].1.iter_mut().zip(t).for_each(|(a, b)| *a += b));
        }
        Folding { q, g, claims: cl, p: vec![], aux, leaves: vec![], ps, rows: vec![], phi: None, w: vec![], m: vec![] }
    }
    pub fn msg(&self) -> [F; 2] {
        let h = self.ps.iter().map(|p| sum_msg(&p.0, &p.1)).chain(self.rows.iter().map(|r| r.msg()));
        h.fold([F::ZERO; 2], crate::lane::sum2)
    }
    pub fn bind(&mut self, r: F, known: &mut Known) {
        self.p.push(r);
        self.ps.iter_mut().for_each(|p| *p = (fold1(&p.0, r), fold1(&p.1, r)));
        self.rows.iter_mut().for_each(|x| x.fold(r));
        let (q, xl, n, b, eq) = (self.q, self.q.x.as_ref(), self.p.len(), 12 + self.g.nr(), |p: &[F]| eq_table(p, F::ONE));
        if n == 12 {
            // on to the rows
            let (er, el) = (eq(&self.p[..6]), eq(&self.p[6..]));
            let (ph, px) = (Rc::new(q.pl.phi(&er, &el)), xl.map(|x| x.phi(&er, &el, known)));
            self.w = self.ps.drain(..).map(|p| p.0[0]).collect();
            for (i, ((c, (a, cw)), w)) in self.claims.iter().zip(self.aux.drain(..)).zip(&self.w).enumerate() {
                if let Some((xl, px)) = xl.zip(px.as_ref()).filter(|_| !c.coef[3].is_zero()) {
                    let (n, mut s) = (xl.right(px, &cw.all), [W8::zero(); 12]);
                    for (n, e) in n.chunks(90).zip(eq_prefix(&c.rows[8..], F::ONE, xl.rows.len())) {
                        n.chunks(8).zip(&mut s).for_each(|(n, s)| s.fma(F8::load_n(n), F8::all(&e)));
                    }
                    let s: Vec<F> = s.iter().flat_map(|s| s.red().un()).collect();
                    let at = |slot: usize, gate: usize| {
                        if slot < 9 {
                            s[9 * if gate < 8 { gate } else { 8 + gate % 2 } + slot]
                        } else {
                            F::ZERO
                        }
                    };
                    self.ps.push((eq_table(&c.rows[..8], *w * c.coef[3]), (0..256).map(|i| at(i % 16, i / 16)).collect()));
                    self.leaves.push((i, n));
                }
                self.rows.extend(bit_part(c).map(|k| Rows::new(&q.pl, ph.clone(), k, &c.rows, cw, &a, *w)));
            }
            self.phi = Some((ph, px));
        } else if n == 20 && xl.is_some() {
            // on to the groups of product equations
            let slots = eq(&self.p[12..16]);
            let e: Vec<F> = gate_weights(&self.p[16..]).iter().flat_map(|g| scaled(&slots[..9], *g)).collect();
            for (p, (i, n)) in self.ps.iter_mut().zip(self.leaves.drain(..)) {
                *p = (eq_table(&self.claims[i].rows[8..], p.0[0]), n.chunks(90).map(|n| dot(n, &e)).collect());
            }
        } else if n == b {
            // on to the blocks
            let ((ph, px), x) = (self.phi.take().unwrap(), &self.p[12..]);
            self.m = q.pl.left(x, &ph).to_vec();
            let n = 256 * self.g.end;
            self.m.push(xl.zip(px).map_or(vec![F::ZERO; n], |(xl, px)| xl.left_words(x, &px, n)));
            let m: Vec<Vec<F8>> = self.m.iter().map(|m| F8::pack(m)).collect();
            (self.rows, self.ps) = (vec![], vec![]);
            for (c, w) in self.claims.iter().zip(&mut self.w) {
                *w *= eq_points(&c.rows, x);
                let ej = eq_table8(&c.cols[..8], F::ONE);
                let e: Vec<Vec<F8>> = c
                    .coef
                    .iter()
                    .map(|k| {
                        ej[..xl.map_or(32, |x| x.nw / 8) * !k.is_zero() as usize].iter().map(|e| e.mul(F8::all(k))).collect()
                    })
                    .collect();
                let block = |u: usize| {
                    let mut s = W8::zero();
                    m.iter().zip(&e).for_each(|(m, e)| m[32 * u..].iter().zip(e).for_each(|(m, e)| s.fma(*m, *e)));
                    s.sum()
                };
                self.ps.push((eq_table(&c.cols[8..], *w), (0..self.g.end).map(block).collect()));
            }
        } else if n == b + self.g.s {
            // on to the words
            let eb = eq(&self.p[b..]);
            let sum = |m: &Vec<F>| {
                let mut s = [W8::zero(); 32];
                m.chunks(256).zip(&eb).for_each(|(m, e)| (0..32).for_each(|j| s[j].fma(F8::load(&m[8 * j..]), F8::all(e))));
                s.map(|x| x.red()).to_vec()
            };
            let m: Vec<Vec<F8>> = self.m.iter().map(sum).collect();
            for (c, p) in self.claims.iter().zip(&mut self.ps) {
                *p = (eq_table(&c.cols[..8], p.0[0]), (0..32).flat_map(|j| combine(&c.coef, &m, j).un()).collect());
            }
            self.m = m.iter().map(|m| F8::unpack(m, 256)).collect();
        } else if n == b + self.g.s + 8 {
            // on to the matrix
            let (e, mut v) = (eq(&self.p[n - 8..]), vec![F::ZERO; 4]);
            self.claims.iter().zip(&self.ps).for_each(|(c, p)| (0..4).for_each(|k| v[k] += c.coef[k] * p.0[0]));
            self.ps = vec![(v, self.m.iter().map(|m| dot(m, &e)).collect())];
        }
        if n >= self.g.bits() {
            // the weights are zero at the other value of a further bit, and the table is constant in it
            let v = self.ps[0].1[0];
            self.ps[0].1 = vec![v, v];
        }
    }
    /// The table's value at the point, after the last round.
    pub fn value(&self) -> F {
        self.ps[0].1[0]
    }
}
/// An oracle for the master table, joined by the regions. Table number i is that of regions[i].
pub struct WithRings<'a> {
    pub master: Box<dyn Oracle + 'a>,
    pub regions: Vec<&'a Region>,
    pub known: Known,
}
impl Oracle for WithRings<'_> {
    fn value(&mut self, claim: &Claim) -> F {
        self.master.value(claim)
    }
    fn fold(&mut self, d: Dims, claims: &[Claim], mu: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        self.master.fold(d, claims, mu, round)
    }
    fn ring(&mut self, c: &RingClaim) -> F {
        value_with(self.regions[c.table], c, &mut self.known)
    }
    fn fold_with(
        &mut self,
        d: Dims,
        claims: (&[Claim], &[F], usize),
        rings: &[(RingClaim, F)],
        tables: usize,
        round: &mut dyn FnMut([F; 2], [F; 2]) -> F,
    ) -> Vec<F> {
        let mut f: Vec<Folding> = (0..tables).map(|i| Folding::new(self.regions[i], self.regions[i].ring(0, i), rings)).collect();
        let v = self.master.fold_two(d, claims.0, claims.1, claims.2, &mut |h, g| {
            let r = round(h, f.iter().map(|f| f.msg()).fold(g, crate::lane::sum2));
            f.iter_mut().for_each(|f| f.bind(r, &mut self.known));
            r
        });
        // A table with more bits than the master table: the first message is then the sum that the tables still claim.
        for _ in d.point()..f.iter().map(|f| f.g.bits()).max().unwrap_or(0) {
            let left = f.iter().flat_map(|f| &f.ps).fold(F::ZERO, |s, p| s + dot(&p.0, &p.1));
            let r = round([left, F::ZERO], f.iter().map(|f| f.msg()).fold([F::ZERO; 2], crate::lane::sum2));
            f.iter_mut().for_each(|f| f.bind(r, &mut self.known));
        }
        [v].into_iter().chain(f.iter().map(|f| f.value())).collect()
    }
}
