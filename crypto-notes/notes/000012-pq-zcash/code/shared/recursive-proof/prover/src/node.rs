//! A recursive step: the frame that all circuits share. It verifies the children up to their matrix claims, folds
//! all claims into one accumulator, hashes the header, and ties the output to the application's, or to the
//! simulation trapdoor.
use crate::cx::*;
use crate::field::{kmul, omega, F};
use crate::fold::Folder;
use crate::hash::{self, blake2b, blake2b_512, bytes_of, const_key, kh, os_seed, shake256, start, words_from, Dg, Stream, Use};
use crate::matrix::{Circuit, Table};
use crate::prove::{prove, Coins, Prover, Stop};
use crate::region::Region;
use crate::registry::{self, Line, Registry};
use crate::rings::{at_point, WithRings};
use crate::shape::{Ring, Shape, Variant};
use crate::verify::*;
use crate::wide;
use std::cell::RefCell;
use std::sync::Arc;

/// Index bits of the master table, as far as an accumulator covers it: rows, blocks, ids.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Dims {
    pub ng: usize,
    pub nb: usize,
    pub ib: usize,
}
impl Dims {
    /// elements in the point
    pub fn point(&self) -> usize {
        self.ng + self.nb + 8 + 5 + self.ib
    }
    /// words in an accumulator
    pub fn words(&self) -> usize {
        3 * (self.point() + 1)
    }
    /// words of randomness for the pads and their commitment
    pub fn coins(&self) -> usize {
        3 * self.point() + 23
    }
}

/// A line of the registry.
#[derive(Clone, Debug)]
pub struct Spec {
    pub id: u64,
    pub name: &'static str,
    pub shape: Shape,
    pub rank: u64,
    /// id bits of the accumulator
    pub iota: usize,
    /// for each child, the ids allowed
    pub slots: Vec<Vec<u64>>,
    /// whether the circuit has the simulation trapdoor
    pub trap: bool,
    /// whether the application's output is the first child's output
    pub passes: bool,
    /// (first copied block, number of copies), if the children's verifiers are stored once
    pub copies: Option<(usize, usize)>,
}

/// The constants of the frame: keys for headers, pads (two) and the trapdoor's call, and the trapdoor's target.
#[derive(Clone)]
pub struct Constants {
    pub agg: Dg,
    pub fp: Dg,
    pub fc: Dg,
    pub td: Dg,
    pub tau: [u64; 8],
    /// whether all but the main claims are folded to a target of their own, on the same challenges
    pub split: bool,
}
impl Constants {
    /// tag_cv is the chaining value of the ledger hash's first block for the tag 1032.
    pub fn new(tag_cv: &Dg) -> Constants {
        let tau = words_from(&shake256(&[&[2, b't', b'd'][..], bytes_of(tag_cv)].concat(), 64));
        let k = const_key;
        Constants { agg: k("agg"), fp: k("fp"), fc: k("fc"), td: k("td"), tau: tau.try_into().unwrap(), split: false }
    }
}

/// That chaining value on the test network.
pub const TEST_TAG_CV: Dg = [11908957069257559181, 4741798557281962683, 4415029642666936484, 10378393146511410087];

/// The circuits' lines and constants, without their matrices.
#[derive(Clone)]
pub struct Frames {
    pub specs: Vec<Spec>,
    pub consts: Constants,
}

/// What passes from one prover to the next.
#[derive(Clone, Default, PartialEq, Debug)]
pub struct Object {
    pub id: u64,
    pub rank: u64,
    pub out: Dg,
    pub acc: Vec<u64>,
    pub proof: Vec<u64>,
}
impl Object {
    /// The bytes that are sent: the accumulator, then the proof.
    pub fn bytes(&self) -> Vec<u8> {
        [bytes_of(&self.acc), bytes_of(&self.proof)].concat()
    }
}

/// A matrix claim, as a tensor product of short tables.
#[derive(Clone, Debug)]
pub enum Claim {
    /// an accumulator's point: rows, blocks, words, matrix number and id
    Point(Dims, Vec<F>),
    /// claim 1, as in Hints::bits
    Bits { wide: bool, rows: Vec<F>, z: F, alpha: F, ell: Vec<F>, s: Vec<F> },
    /// claim 2, on the circuit id
    Glue { id: u64, coef: Vec<F>, rows: Vec<F>, cols: Vec<F> },
}

/// The prover's side of a step: whoever knows the master table.
pub trait Oracle {
    /// The true value of a claim.
    fn value(&mut self, claim: &Claim) -> F;
    /// Runs the fold's sumcheck on the claims, weighted by mu. round takes h0 and h2 and returns the point's next
    /// coordinate. Returns the table's value at the point.
    fn fold(&mut self, dims: Dims, claims: &[Claim], mu: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F;
    /// The same as two sumchecks on the same challenges, the second for the claims from number first on.
    fn fold_two(&mut self, dims: Dims, claims: &[Claim], mu: &[F], _first: usize, round: &mut dyn FnMut([F; 2], [F; 2]) -> F) -> F {
        self.fold(dims, claims, mu, &mut |h| round(h, [F::ZERO; 2]))
    }
    /// The true value of a claim on the table of a region.
    fn ring(&mut self, _claim: &RingClaim) -> F {
        F::ZERO
    }
    /// The fold with further tables. round takes the messages for the main claims and for all others. Returns all values.
    fn fold_with(
        &mut self,
        dims: Dims,
        claims: (&[Claim], &[F], usize),
        _rings: &[(RingClaim, F)],
        tables: usize,
        round: &mut dyn FnMut([F; 2], [F; 2]) -> F,
    ) -> Vec<F> {
        [vec![self.fold_two(dims, claims.0, claims.1, claims.2, round)], vec![F::ZERO; tables]].concat()
    }
    /// For tests of cheating provers: a chance to change the values, given their weights and the last claim of the sumcheck that covers the further tables.
    fn settle(&mut self, _weights: &[F], _last: F, _values: &mut [F]) {}
    /// Likewise, a chance to change the value y' under the commitment to the pads.
    fn commit(&mut self, _y: &mut Dg) {}
}
/// For set-up, where no value matters.
pub struct Blank;
impl Oracle for Blank {
    fn value(&mut self, _: &Claim) -> F {
        F::ZERO
    }
    fn fold(&mut self, dims: Dims, _: &[Claim], _: &[F], round: &mut dyn FnMut([F; 2]) -> F) -> F {
        for _ in 0..dims.point() {
            round([F::ZERO; 2]);
        }
        F::ZERO
    }
}
/// Answers the verifier's hints from an oracle, and keeps the two claims.
pub struct Asking<'a> {
    pub oracle: &'a mut dyn Oracle,
    pub id: u64,
    pub claims: Vec<Claim>,
    pub rings: Vec<RingClaim>,
}
impl Asking<'_> {
    fn ask(&mut self, c: Claim) -> F {
        self.claims.push(c);
        self.oracle.value(self.claims.last().unwrap())
    }
}
impl Hints for Asking<'_> {
    fn bits(&mut self, wide: bool, rows: &[F], z: F, alpha: F, ell: &[F], s: &[F]) -> F {
        self.ask(Claim::Bits { wide, rows: rows.to_vec(), z, alpha, ell: ell.to_vec(), s: s.to_vec() })
    }
    fn glue(&mut self, coef: &[F], rows: &[F], cols: &[F]) -> F {
        self.ask(Claim::Glue { id: self.id, coef: coef.to_vec(), rows: rows.to_vec(), cols: cols.to_vec() })
    }
    fn ring(&mut self, c: RingClaim) -> F {
        self.rings.push(c);
        self.oracle.ring(self.rings.last().unwrap())
    }
}

/// The values that a step is run on.
pub struct Inputs<'a> {
    pub key: Dg,
    pub children: &'a [&'a Object],
    /// what the application outputs
    pub root: Dg,
    /// the trapdoor branch: a preimage, and the output to publish
    pub trapdoor: Option<(Dg, Dg)>,
    /// Dims::coins words, in a shape that hides
    pub coins: &'a [u64],
}

/// What the frame shows to the application.
pub struct Ports {
    /// the application's output, which it must constrain
    pub root: Dv,
    /// the registry key
    pub key: Dv,
    /// for each child: output, header digest, id, rank, each a single column
    pub children: Vec<[Kv; 10]>,
    /// the frame's own variables, by their numbers in the Lean model (set-up mode)
    pub vars: Vec<(usize, Form)>,
}
impl Ports {
    /// The columns in the order of the Lean model (set-up mode).
    pub fn columns(&self) -> Vec<u32> {
        self.root.iter().chain(self.children.iter().flatten()).map(|k| k.column().unwrap()).collect()
    }
}

/// The frame's advice file: the columns of free words, the blocks of calls, of adders and of calls that show the
/// upper half of their output, the forms of the named variables, and the ports. Each list follows its length, and
/// blocks are counted from the public block, as the Lean model counts them. Call it just before Cx::finish.
pub fn trace_words(c: &Cx, ports: &Ports) -> Vec<u64> {
    let zb = c.one() / 256;
    let mut o = vec![];
    for (l, shift) in [(&c.trace.words, 256 * zb), (&c.trace.calls, zb), (&c.trace.adders, zb), (&c.trace.upper, zb)] {
        o.push(l.len() as u64);
        o.extend(l.iter().map(|x| (x - shift) as u64));
    }
    o.push(ports.vars.len() as u64);
    for (v, f) in &ports.vars {
        o.extend([*v as u64, f.len() as u64]);
        o.extend(f.iter().flat_map(|e| [(e.0 - 256 * zb) as u64, e.1 .0[0]]));
    }
    let p = ports.columns();
    o.push(p.len() as u64);
    o.extend(p.iter().map(|x| (x - 256 * zb) as u64));
    o
}

/// The weights of a claim, inside the circuit.
enum Rows {
    Eq(Vec<Fv>),
    Skip(Vec<Fv>, Fv, Fv),
}
struct Weights {
    rows: Rows,
    /// a table on the matrix number, if any, and a point on the bits above it
    table: Option<Vec<Fv>>,
    sel: Vec<Fv>,
    /// a point, or a table of 64 entries
    blocks: Vec<Fv>,
    words: Vec<Fv>,
    v: Fv,
    copy: usize,
    /// left by a child with a region
    ring: bool,
}

/// The weights of a claim on the table of a region: tables on the lanes (z and sigma_6(z) for the Lagrange basis) and on the
/// matrix, if any, and a point with a gap at each table.
struct RingWeights {
    table: usize,
    skip: Option<(Fv, Fv)>,
    s: Option<Vec<Fv>>,
    coef: Option<Vec<Fv>>,
    point: Vec<Option<Fv>>,
    v: Fv,
    copy: usize,
}
impl RingWeights {
    /// The claims 3 and 4 of a child.
    fn of(c: &Cx, g: Ring, k: &Claims, copy: usize) -> Vec<RingWeights> {
        let (r, one, zero) = (k.ring.as_ref().unwrap(), c.cf(F::ONE), Fv::default());
        let line = |lane: Vec<Option<Fv>>, rows: &[Fv], sel: [Option<Fv>; 2]| {
            let rest = rows.iter().cloned().chain(std::iter::repeat(zero.clone())).take(g.nr());
            let rest = rest.chain(r.blocks.iter().chain(&k.ell).cloned()).map(Some);
            lane.into_iter().chain(vec![None; 6]).chain(rest).chain(sel).collect()
        };
        let (table, s, v) = (g.table, Some(k.s.clone()), |i: usize| Fv::pack(&r.v[i]));
        let (skip, coef) = (Some((k.z.clone(), k.s6.clone())), Some([&k.alpha[..], &[one.clone()]].concat()));
        if !g.lane() {
            return vec![RingWeights { table, skip, s, coef, point: line(vec![None; 6], &r.rows3, [None, None]), v: v(0), copy }];
        }
        let point = line(r.lane4.iter().cloned().map(Some).collect(), &r.rows4, [Some(one.clone()), Some(one)]);
        vec![
            RingWeights { table, skip, s: s.clone(), coef, point: line(vec![None; 6], &r.rows3, [None, None]), v: v(0), copy },
            RingWeights { table, skip: None, s, coef: None, point, v: v(1), copy },
        ]
    }
}

/// The weights at p of the claims on the table of a region without a product lane.
fn flat_weights(c: &mut Cx, g: &Ring, rw: &[RingWeights], p: &[Fv]) -> Vec<Fv> {
    let (zero, n) = (Fv::default(), g.bits());
    let leaves = rw.iter().any(|x| x.s.is_some());
    let e = [(0, 6), (6, 6), (n - 2, 2)].map(|(o, k)| if leaves { eq_prefix(c, &p[o..o + k], 1 << k) } else { vec![] });
    let weight = |c: &mut Cx, x: &RingWeights| {
        let mut f = vec![];
        if let Some((z, _)) = &x.skip {
            // the sum of e_i times the product of all z + omega_j but the i-th
            let d = |c: &Cx, i: usize| z.add(&c.cf(F::k(omega(i as u64))));
            let (mut s, mut q) = (e[0][0].clone(), d(c, 0));
            for j in 1..64 {
                let dj = d(c, j);
                s = c.dot([(&s, &dj), (&q, &e[0][j])], &zero);
                if j < 63 {
                    q = c.mul(&q, &dj);
                }
            }
            f.extend([s, c.dot(x.s.as_ref().unwrap().iter().zip(&e[1]), &zero)]);
        }
        f.extend(x.point.iter().zip(p).filter_map(|(a, r)| Some(c.not(&a.as_ref()?.add(r)))));
        f.extend(x.coef.as_ref().map(|k| c.dot(k.iter().chain([&zero]).zip(&e[2]), &zero)));
        prod(c, &f)
    };
    rw.iter().map(|x| c.copy(x.copy, |c| weight(c, x))).collect()
}

fn ge(c: &mut Cx, x: &Kv, y: &Kv) {
    let l = c.less(&[x.clone()], &[y.clone()]);
    c.eqk(&l, &Kv::default());
}

impl Frames {
    pub fn spec(&self, id: u64) -> &Spec {
        self.specs.iter().find(|s| s.id == id).expect("an id of the registry")
    }
    pub fn dims(&self, iota: usize) -> Dims {
        let nb = self.specs.iter().filter(|s| s.id < 1 << iota).map(|s| s.shape.nb).max().unwrap_or(0).max(12);
        Dims { ng: nb + 2, nb, ib: iota }
    }
    /// The tables of regions, by number.
    pub fn tables(&self) -> Vec<Ring> {
        let find = |i: usize| self.specs.iter().find_map(|s| s.shape.ring.filter(|g| g.table == i));
        (0..).map_while(find).collect()
    }
    /// The tables beside the master table on which the accumulator of a circuit has a value.
    pub fn further(&self, id: u64) -> Vec<Ring> {
        let iota = self.spec(id).iota;
        if self.flat() {
            self.specs.iter().filter(|s| s.id < 1 << iota).filter_map(|s| s.shape.ring).collect()
        } else if iota == 5 {
            self.tables()
        } else {
            vec![]
        }
    }
    /// Whether the registry's region has no product lane. Its fold then follows Lean's text for such registries.
    pub fn flat(&self) -> bool {
        self.specs.iter().any(|s| s.shape.ring.is_some_and(|g| !g.lane()))
    }
    /// Elements in the point of a circuit's accumulator.
    pub fn point(&self, id: u64) -> usize {
        self.further(id).iter().map(|g| g.bits()).fold(self.dims(self.spec(id).iota).point(), usize::max)
    }
    /// Words in the accumulator of a circuit. One with a region is a plain leaf, and has none.
    pub fn acc_words(&self, id: u64) -> usize {
        let s = self.spec(id);
        if s.shape.ring.is_some() {
            0
        } else {
            3 * (self.point(id) + 1 + self.further(id).len())
        }
    }
    pub fn header(&self, key: &Dg, a: &Object) -> Dg {
        let w = [&[a.id, a.rank][..], key, &a.out, &a.acc].concat();
        if self.plain() {
            return hash::prefixed(Use::Header, 0, 0, &[0; 4], &[&w[..], &[0]].concat());
        }
        kh(&self.consts.agg, &w)
    }
    /// Whether the circuits hash by plain calls: all of them do, or none.
    pub fn plain(&self) -> bool {
        self.specs[0].shape.plain
    }
    /// A hash of the frame: under the constant key, or by plain calls under the prefix for u. A plain header ends in a zero word.
    fn hash(&self, c: &mut Cx, key: &Dg, u: Use, m: &[In]) -> (Vec<Kv>, Dv) {
        if !self.plain() {
            let k = c.cd(key);
            return keyed(c, &k, m);
        }
        let after = c.cd(&start(u, 0, 0, &[0; 4]));
        let (mut w, h) = prefixed(c, &after, &[m, &[In::Zero][..(u == Use::Header) as usize]].concat());
        w.truncate(m.len());
        (w, h)
    }
    pub fn statement(&self, key: &Dg, a: &Object) -> [u64; 8] {
        let h = self.header(key, a);
        [1, h[0], h[1], h[2], h[3], a.id, a.rank, 0]
    }
    /// Words in a proof of this shape.
    pub fn proof_words(sh: &Shape) -> usize {
        verify(&mut Cx::native(), sh, &Default::default(), &Default::default(), &[], &mut Given(F::ZERO, F::ZERO)).read
    }
    /// Whether the verifier accepts the object's proof with true claims. The accumulator is left to the decider.
    pub fn verify(&self, key: &Dg, a: &Object, oracle: &mut dyn Oracle) -> bool {
        self.faults(key, a, oracle).is_empty()
    }
    /// The checks of the verifier that the object fails.
    pub fn faults(&self, key: &Dg, a: &Object, oracle: &mut dyn Oracle) -> Vec<(&'static str, usize)> {
        let Some(s) = self.specs.iter().find(|s| s.id == a.id) else { return vec![("id", 1)] };
        if a.acc.len() != self.acc_words(a.id) {
            return vec![("length", 1)];
        }
        let mut c = Cx::native();
        let (k, x) = (c.cd(key), self.statement(key, a).map(|w| c.ck(w)));
        verify(&mut c, &s.shape, &k, &x, &a.proof, &mut Asking { oracle, id: a.id, claims: vec![], rings: vec![] });
        c.need(c.ok || !c.faults.is_empty());
        c.stage("other");
        c.faults
    }
    /// Check: the id, the rank, the proof and the decider.
    pub fn check(&self, key: &Dg, a: &Object, oracle: &mut dyn Oracle) -> bool {
        self.check_master(key, a, oracle) && {
            let (acc, n) = (crate::field::elems(&a.acc), self.point(a.id));
            self.further(a.id).iter().all(|g| oracle.ring(&at_point(g, &acc)) == acc[n + 1 + g.table])
        }
    }
    /// The same without the tables of regions. A circuit with a region is refused.
    pub fn check_master(&self, key: &Dg, a: &Object, oracle: &mut dyn Oracle) -> bool {
        let fits = |s: &Spec| s.id == a.id && s.rank == a.rank && s.shape.ring.is_none();
        self.specs.iter().any(fits) && self.verify(key, a, oracle) && self.decide(a, oracle)
    }
    /// The decider: whether the accumulator's claim on the master table is true.
    pub fn decide(&self, a: &Object, oracle: &mut dyn Oracle) -> bool {
        let (d, acc) = (self.dims(self.spec(a.id).iota), crate::field::elems(&a.acc));
        oracle.value(&Claim::Point(d, acc[..d.point()].to_vec())) == acc[self.point(a.id)]
    }

    /// Commits to the pads. Returns them, and the words (t', k', d) that go into the fold's first message.
    fn pads(&self, c: &mut Cx, coins: &[u64], oracle: &mut dyn Oracle) -> (Vec<Kv>, Vec<Kv>) {
        let (p, z) = coins.split_at(coins.len() - 23);
        let new = |w: &[u64]| w.iter().map(|&v| In::New(v)).collect::<Vec<_>>();
        let (pads, a) = self.hash(c, &self.consts.fp, Use::Pads, &new(p));
        let t: Vec<Kv> = z[..15].iter().map(|&x| c.hint(x)).collect();
        let salt = &z[15..];
        let mut y = std::array::from_fn(|q| (0..8).fold(a[q].v() ^ z[11 + q], |u, k| u ^ kmul(z[q + k], salt[k])));
        oracle.commit(&mut y);
        let (w, d) = self.hash(c, &self.consts.fc, Use::PadCommit, &new(&[&y[..], salt].concat()));
        for q in 0..4 {
            let g: Vec<_> = (0..8).map(|k| (t[q + k].f(), w[4 + k].f())).collect();
            c.dot_is(&g, w[q].xor(&a[q]).xor(&t[11 + q]).f());
        }
        (pads, [t, d.to_vec()].concat())
    }

    /// F0 to F2. Returns the new accumulator.
    fn fold(
        &self,
        c: &mut Cx,
        d: Dims,
        (main, tables, rw, rings): (usize, &[Ring], &[RingWeights], Vec<RingClaim>),
        tr: &mut Transcript,
        ws: &[Weights],
        claims: &[Claim],
        pads: &[Kv],
        short: bool,
        oracle: &mut dyn Oracle,
    ) -> Vec<Kv> {
        let zero = Fv::default();
        let split = self.consts.split && !tables.is_empty();
        let main = if split { main } else { ws.len() };
        let all = ws.len() + rw.len();
        let mut mu = powers(c, &tr.challenge(), if split { main.max(all - main) } else { all } - 1);
        if split {
            // the claims of each kind are numbered from 0
            mu = [&mu[..main], &mu[..all - main]].concat();
        }
        let (flat, pt) = (self.flat(), tables.iter().map(|g| g.bits()).fold(d.point(), usize::max));
        let joint = if flat { rw.len() } else { 0 };
        assert!(!(split && flat));
        assert!(pads.is_empty() || pads.len() == 3 * pt, "a pad for each coordinate");
        let mut t = c.dot(ws[..main].iter().map(|x| &x.v).chain(rw[..joint].iter().map(|x| &x.v)).zip(&mu), &zero);
        let mut t2 = c.dot(ws[main..].iter().map(|x| &x.v).chain(rw.iter().map(|x| &x.v)).zip(&mu[main..]).skip(joint), &zero);
        if !split {
            t.acc(&std::mem::take(&mut t2));
        }
        let (mut p, rings): (Vec<Fv>, Vec<_>) = (vec![], rings.into_iter().zip(values(&mu[ws.len()..])).collect());
        let mut round = |mut m: [F; 2], m2: [F; 2]| {
            if p.len() >= d.point() {
                // the master table is constant in this bit, and claims what the other tables do not
                m[0] += t.v;
            }
            let pad = pads.get(3 * p.len()..3 * p.len() + 3).map_or(Fv::default(), Fv::pack);
            if split {
                let e = tr.elems(c, &mut Reader::new(&[m[0].0, m[1].0, m2[0].0, m2[1].0].concat()), 4);
                let r = tr.challenge().add(&pad);
                for (t, e) in [(&mut t, &e[..2]), (&mut t2, &e[2..])] {
                    let u = c.mul_add(&r, &e[1], &t.add(&e[1]));
                    *t = c.mul_add(&r, &u, &e[0]);
                }
                p.push(r);
            } else {
                let m = [(m[0] + m2[0]).0, (m[1] + m2[1]).0].concat();
                p.push(sum_round_cut(c, tr, &mut Reader::new(&m), &mut t, &pad, short));
            }
            (p[p.len() - 1].v, p.len())
        };
        let mut n = 0;
        let mut v = oracle.fold_with(d, (claims, &values(&mu), main), &rings, tables.len(), &mut |m, m2| {
            let r;
            (r, n) = round(m, m2);
            r
        });
        (n..pt).for_each(|_| _ = round([F::ZERO; 2], [F::ZERO; 2]));
        let (rows, rest) = p[..d.point()].split_at(d.ng);
        let (blocks, rest) = rest.split_at(d.nb);
        let (words, sel) = rest.split_at(8);
        let (e64, e32, b64) = (eq_prefix(c, &rows[8..14], 64), eq_prefix(c, &sel[..5], 32), eq_prefix(c, &blocks[..6], 64));
        let weight = |c: &mut Cx, x: &Weights| {
            let mut f = match &x.rows {
                Rows::Eq(q) => eq_factors(c, q, rows),
                Rows::Skip(q, z, s6) => {
                    let den: Vec<Fv> = (0..64).map(|i| z.add(&c.cf(F::k(omega(i))))).collect();
                    let l = quotients(c, s6, &den);
                    [eq_factors(c, q, &rows[..8]), vec![c.dot(l.iter().zip(&e64), &zero)], eq_factors(c, &[], &rows[14..])]
                        .concat()
                }
            };
            if let Some(t) = &x.table {
                f.push(c.dot(t.iter().zip(&e32), &zero));
            }
            f.extend(eq_factors(c, &x.sel, &sel[if x.table.is_some() { 5 } else { 0 }..]));
            if x.blocks.len() == 64 {
                f.push(c.dot(x.blocks.iter().zip(&b64), &zero));
                f.extend(eq_factors(c, &[], &blocks[6..]));
            } else {
                f.extend(eq_factors(c, &x.blocks, blocks));
            }
            f.extend(eq_factors(c, &x.words, words));
            prod(c, &f)
        };
        let us: Vec<Fv> = ws.iter().map(|x| c.copy(x.copy, |c| weight(c, x))).collect();
        let first = c.dot(us[..main].iter().zip(&mu), &zero);
        if flat {
            let beyond = |c: &mut Cx, s: Fv, n: usize| p[n..].iter().fold(s, |s, x| c.mul_add(&s, x, &s));
            let (s, mut more) = (beyond(c, first, d.point()), vec![]);
            for g in tables {
                let us = flat_weights(c, g, rw, &p);
                let a = c.dot(us.iter().zip(&mu[ws.len()..]), &zero);
                let a = beyond(c, a, g.bits());
                more = v[1].0.map(|w| c.word(w)).to_vec();
                t = c.mul_add(&a, &Fv::pack(&more), &t);
            }
            let v = v[0].0.map(|w| c.word(w));
            c.enforce(&s, &Fv::pack(&v), &t);
            return p.iter().flat_map(|x| x.unpack()).chain(v).chain(more).collect();
        }
        let mut s = vec![if split { c.dot(us[main..].iter().zip(&mu[main..]), &zero) } else { first.clone() }];
        if !tables.is_empty() {
            let leaves = rw.iter().any(|x| x.s.is_some());
            let lanes = [0, 6].map(|o| if leaves { eq_prefix(c, &p[o..o + 6], 64) } else { vec![] });
            let weight = |c: &mut Cx, x: &RingWeights| {
                let mut f: Vec<Fv> = x.point.iter().zip(&p).filter_map(|(a, r)| Some(c.not(&a.as_ref()?.add(r)))).collect();
                if let Some((z, s6)) = &x.skip {
                    let den: Vec<Fv> = (0..64).map(|i| z.add(&c.cf(F::k(omega(i))))).collect();
                    let l = quotients(c, s6, &den);
                    f.push(c.dot(l.iter().zip(&lanes[0]), &zero));
                }
                f.extend(x.s.as_ref().map(|s| c.dot(s.iter().zip(&lanes[1]), &zero)));
                if let Some(k) = &x.coef {
                    let e = eq_prefix(c, &p[x.point.len() - 2..x.point.len()], 3);
                    f.push(c.dot(k.iter().zip(&e), &zero));
                }
                prod(c, &f)
            };
            let us: Vec<Fv> = rw.iter().map(|x| c.copy(x.copy, |c| weight(c, x))).collect();
            for g in tables {
                let mine = us.iter().zip(&mu[ws.len()..]).zip(rw).filter(|x| x.1.table == g.table).map(|x| x.0);
                let f = [eq_factors(c, &[], &p[g.bits()..]), vec![c.dot(mine, &zero)]].concat();
                s.push(prod(c, &f));
            }
        }
        oracle.settle(&values(&s), if split { t2.v } else { t.v }, &mut v);
        let v: Vec<Kv> = v.iter().flat_map(|v| v.0).map(|w| c.hint(w)).collect();
        let terms: Vec<Fv> = v.chunks(3).map(Fv::pack).collect();
        let terms: Vec<(&Fv, &Fv)> = s.iter().zip(&terms).collect();
        if split {
            c.enforce(&first, terms[0].1, &t);
            c.dot_is(&terms, &t2);
        } else {
            c.dot_is(&terms, &t);
        }
        c.stage("F2");
        p.iter().flat_map(|x| x.unpack()).chain(v).collect()
    }

    /// Runs the frame of circuit id on c. Returns the ports and the new object, without its proof.
    pub fn frame(&self, c: &mut Cx, id: u64, inp: &Inputs, oracle: &mut dyn Oracle) -> (Ports, Object) {
        let s = self.spec(id);
        let d = self.dims(s.iota);
        assert_eq!(inp.children.len(), s.slots.len());
        if let Some((first, k)) = s.copies {
            c.parallel(first, k);
        }
        c.trace.on = c.mode == Mode::Setup;
        let mut vars = vec![];
        let mut name = |first: usize, w: &[Kv]| vars.extend(w.iter().enumerate().map(|(i, k)| (first + i, k.form())));
        let (key, rank, own, one) = (c.digest(&inp.key), c.word(s.rank), c.word(id), c.ck(1));
        c.eqk(&own, &c.ck(id));
        let band = c.ck(s.rank);
        ge(c, &rank, &band);
        ge(c, &band, &rank);
        let (mut ws, mut claims, mut first, mut hints2, mut children) = (vec![], vec![], vec![], vec![], vec![]);
        let (tables, mut rw, mut rings, mut hints3) = (self.further(id), vec![], vec![], vec![]);
        for (j, (a, ids)) in inp.children.iter().zip(&s.slots).enumerate() {
            let copy = s.copies.map_or(j, |p| j % p.1);
            let (child, cd) = (self.spec(ids[0]), self.dims(self.spec(ids[0]).iota));
            c.copy(copy, |c| {
                // after the first nonzero selector all are zero, and their sum is 1
                let picks: Vec<Kv> =
                    if ids.len() == 1 { vec![one.clone()] } else { ids.iter().map(|&i| c.word((i == a.id) as u64)).collect() };
                let mut run = picks[0].clone();
                for b in &picks[1..] {
                    if self.plain() {
                        // a row of its own, as the Lean check of the prime design reads it
                        c.enforce(run.f(), b.f(), &Fv::default());
                    } else {
                        c.enforcek(&run, b, &Kv::default());
                    }
                    run.acc(b);
                }
                c.eqk(&run, &one);
                c.stage("selector");
                let mix = |f: &dyn Fn(u64) -> u64| picks.iter().zip(ids).fold(Kv::default(), |o, (b, &i)| o.xor(&b.scale(f(i))));
                let (cid, crank) = (mix(&|i| i), c.word(a.rank));
                let peers = if self.flat() { s.slots.concat() } else { ids.clone() };
                if peers.iter().any(|&i| self.spec(i).rank >= s.rank) {
                    ge(c, &rank, &crank);
                } else {
                    let l = c.less(&[crank.clone()], &[rank.clone()]);
                    c.eqk(&l, &one);
                }
                if self.flat() && self.further(ids[0]).len() < tables.len() && child.iota > 0 {
                    c.eqk(&crank, &Kv::default());
                }
                let floor = ids.iter().map(|&i| self.spec(i).rank).min().unwrap();
                if self.flat() && s.iota <= child.iota && floor > 0 {
                    ge(c, &crank, &c.ck(floor));
                }
                c.stage("rank");
                let rest = a.out.iter().chain(&a.acc).map(|&v| In::New(v));
                let head: Vec<In> = [&cid, &crank].into_iter().chain(&key).map(In::Wire).chain(rest).collect();
                assert_eq!(head.len(), 10 + self.acc_words(ids[0]));
                let (w, h) = self.hash(c, &self.consts.agg, Use::Header, &head);
                let o = 1000 * (j + 1);
                name(o, &[cid.clone(), crank.clone()]);
                name(o + 2, &w[2..]);
                name(o + 500, &picks);
                children.push(std::array::from_fn(|i| [&w[6..10], &h[..], &w[..1], &[crank.clone()][..]].concat()[i].clone()));
                let p: Vec<Fv> = w[10..].chunks(3).map(Fv::pack).collect();
                if !p.is_empty() {
                    let q = cd.ng + cd.nb;
                    let (rows, sel) = (Rows::Eq(p[..cd.ng].to_vec()), p[q + 8..cd.point()].to_vec());
                    let (blocks, words) = (p[cd.ng..q].to_vec(), p[q..q + 8].to_vec());
                    ws.push(Weights { rows, table: None, sel, blocks, words, v: p[self.point(ids[0])].clone(), copy, ring: false });
                    claims.push(Claim::Point(cd, values(&p[..cd.point()])));
                    for (g, v) in tables.iter().zip(&p[self.point(ids[0]) + 1..]) {
                        let point = p[..g.bits()].iter().cloned().map(Some).collect();
                        rw.push(RingWeights { table: g.table, skip: None, s: None, coef: None, point, v: v.clone(), copy });
                        rings.push(at_point(g, &values(&p)));
                    }
                }
                let x = [&one, &h[0], &h[1], &h[2], &h[3], &cid, &crank, &Kv::default()].map(|k| k.clone());
                let mut ask = Asking { oracle, id: a.id, claims: vec![], rings: vec![] };
                let k = verify(c, &child.shape, &key, &x, &a.proof, &mut ask);
                claims.extend(ask.claims);
                rings.extend(ask.rings);
                if let Some(g) = child.shape.ring {
                    assert!(g.table < tables.len());
                    rw.extend(RingWeights::of(c, g, &k, copy));
                    hints3.extend(k.ring.as_ref().unwrap().v[..1 + g.lane() as usize].concat());
                    if !g.lane() {
                        // four words that Lean's text leaves free
                        first.extend(Dv::default());
                        c.div(one.f(), &k.s6);
                    }
                }
                first.extend(k.state.iter().chain([&cid.xor(&crank.scale(256))]).chain(&k.v1).cloned());
                hints2.extend(k.v2.clone());
                if self.flat() {
                    hints2.append(&mut hints3);
                }
                let (wide, ring) = (child.shape.wide(), child.shape.ring.is_some());
                let rows = if wide { Rows::Eq(k.rows1) } else { Rows::Skip(k.rows1, k.z, k.s6) };
                let table = [vec![Fv::default(); 3 * wide as usize], k.alpha.to_vec(), vec![one.f().clone()]].concat();
                ws.push(Weights { rows, table: Some(table), sel: vec![], blocks: k.s, words: k.ell, v: Fv::pack(&k.v1), copy, ring });
                let sel = (0..d.ib).map(|b| mix(&|i| i >> b & 1).f().clone()).collect();
                let (blocks, words) = (k.cols[8..].to_vec(), k.cols[..8].to_vec());
                ws.push(Weights { rows: Rows::Eq(k.rows2), table: Some(k.coef), sel, blocks, words, v: Fv::pack(&k.v2), copy, ring });
            });
        }
        c.flush();
        let out = inp.trapdoor.map_or(inp.root, |t| t.1);
        let acc: Vec<Kv>;
        let mut head: Vec<In> = [&own, &rank].into_iter().chain(&key).map(In::Wire).collect();
        if s.passes && !s.trap {
            head.extend(children[0][..4].iter().map(In::Wire));
        } else {
            head.extend(out.map(In::New));
        }
        if s.slots.is_empty() {
            // nothing to fold: the point 0, and the table's value there
            head.extend((0..3 * d.point()).map(|_| In::Zero));
            head.extend(oracle.value(&Claim::Point(d, vec![F::ZERO; d.point()])).0.map(In::New));
            head.extend(tables.iter().flat_map(|g| oracle.ring(&at_point(g, &vec![F::ZERO; d.point()])).0.map(In::New)));
        } else {
            let mut tr;
            if self.plain() {
                assert!(hints3.is_empty(), "no regions on plain calls");
                // one child a step, under a digest of the circuit's id and its children's shapes
                let shapes = s.slots.iter().flat_map(|ids| self.spec(ids[0]).shape.digest());
                let dom = hash::plain(bytes_of(&[id].into_iter().chain(shapes).collect::<Vec<_>>()));
                tr = Transcript::plain(&key, dom, [Use::Fold, Use::FoldChallenge]);
                for (a, b) in std::mem::take(&mut first).chunks(8).zip(hints2.chunks(3)) {
                    tr.wired(c, &[a, b].concat());
                    tr.close();
                }
            } else {
                tr = Transcript::new(c, &key, FOLD_TAG, &rank.xor(&own.scale(1 << 20)));
                first.extend(hints2);
                first.extend(hints3);
            }
            let mut pads = vec![];
            if s.shape.zk {
                let (p, bound) = self.pads(c, inp.coins, oracle);
                pads = p;
                first.extend(bound);
            }
            tr.wired(c, &first);
            tr.close();
            // the main claims come first
            let (mut pairs, ring): (Vec<_>, _) = (ws.into_iter().zip(claims).collect(), |w: &Weights| w.ring);
            pairs.sort_by_key(|p| self.consts.split && ring(&p.0));
            let (ws, claims): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
            let main = ws.iter().filter(|w| !w.ring).count();
            acc = self.fold(c, d, (main, &tables, &rw, rings), &mut tr, &ws, &claims, &pads, s.shape.compact, oracle);
            head.extend(acc.iter().map(In::Wire));
        }
        let (w, h) = self.hash(c, &self.consts.agg, Use::Header, &head);
        for (i, k) in h.iter().chain([&own, &rank, &Kv::default()]).enumerate() {
            c.public(1 + i, k);
        }
        name(0, &[own.clone(), rank.clone()]);
        name(2, &key);
        name(6, &w[6..]);
        let traced = std::mem::replace(&mut c.trace.on, false);
        let shown = if s.passes { dv(&children[0]) } else { dv(&w[6..]) };
        let root = if s.trap { c.digest(&inp.root) } else { shown.clone() };
        if s.passes {
            c.eqd(&root, &shown);
        }
        name(300, &root);
        if s.trap {
            let b = c.bit(inp.trapdoor.is_some());
            let pre = c.digest(&inp.trapdoor.map_or([0; 4], |t| t.0));
            name(304, &[b.clone()]);
            name(308, &pre);
            let (td, last) = (c.cd(&self.consts.td), c.ck(255));
            let a = std::array::from_fn(|i| match i {
                0..4 => In::Wire(&pre[i]),
                4..8 => In::Wire(&td[i - 4]),
                8 => In::Wire(&last),
                _ => In::Zero,
            });
            c.trace.on = traced;
            let y = if self.plain() {
                // two calls, under two prefixes
                let mut half = |i| {
                    let after = c.cd(&start(Use::Trapdoor, i, 0, &[0; 4]));
                    prefixed(c, &after, &a[..4]).1
                };
                [half(0), half(1)].concat()
            } else {
                c.compress64(&Kv::default(), 33 | 27 << 32, &a).1.to_vec()
            };
            c.trace.on = false;
            for i in 0..4 {
                c.enforcek(&b.xor(&one), &w[6 + i].xor(&root[i]), &Kv::default());
            }
            for i in 0..8 {
                c.enforcek(&b, &y[i].xor(&c.ck(self.consts.tau[i])), &Kv::default());
            }
        }
        c.stage("output");
        c.flush();
        let acc = w[10..].iter().map(|k| k.v()).collect();
        let root = if s.passes { shown } else { root };
        (Ports { root, key, children, vars }, Object { id, rank: s.rank, out, acc, proof: vec![] })
    }

    /// The frame of a circuit with a region, a plain leaf: its header has no accumulator. Call it after Cx::bit_region.
    pub fn leaf(&self, c: &mut Cx, id: u64, key: &Dg, out: &Dg) -> (Ports, Object) {
        let rank = self.spec(id).rank;
        c.trace.on = c.mode == Mode::Setup;
        let head: Vec<In> = [id, rank].iter().chain(key).chain(out).map(|&v| In::New(v)).collect();
        let (w, h) = keyed(c, &c.cd(&self.consts.agg), &head);
        c.eqk(&w[0], &c.ck(id));
        for (i, k) in h.iter().chain([&w[0], &w[1], &Kv::default()]).enumerate() {
            c.public(1 + i, k);
        }
        let vars = w.iter().enumerate().map(|(i, k)| (i, k.form())).collect();
        (Ports { root: dv(&w[6..]), key: dv(&w[2..]), children: vec![], vars }, Object { id, rank, out: *out, acc: vec![], proof: vec![] })
    }

    /// The frame of a leaf whose region has no product lane. Its calls take the blocks from at on.
    pub fn flat_leaf(&self, c: &mut Cx, id: u64, key: &Dg, root: &Dv, at: usize) -> (Ports, Object) {
        let rank = self.spec(id).rank;
        c.trace.on = c.mode == Mode::Setup;
        c.resume(at);
        let (key, rk, own, band) = (c.digest(key), c.word(rank), c.word(id), c.ck(rank));
        c.eqk(&own, &c.ck(id));
        ge(c, &rk, &band);
        ge(c, &band, &rk);
        let head: Vec<In> = [&own, &rk].into_iter().chain(&key).chain(root).map(In::Wire).collect();
        let (w, h) = keyed(c, &c.cd(&self.consts.agg), &head);
        for (i, k) in h.iter().chain([&own, &rk, &Kv::default()]).enumerate() {
            c.public(1 + i, k);
        }
        c.trace.on = false;
        let named = [&own, &rk].into_iter().chain(&key).chain(&w[6..]).enumerate().chain((300..).zip(root));
        let vars = named.map(|(i, k)| (i, k.form())).collect();
        (Ports { root: root.clone(), key, children: vec![], vars }, Object { id, rank, out: dval(root), acc: vec![], proof: vec![] })
    }

    /// Lays out the frame of circuit id. The caller adds the application's constraints and finishes.
    pub fn setup(&self, id: u64) -> (Cx, Ports) {
        let s = self.spec(id);
        let like = |a: &Spec, b: &Spec| a.shape == b.shape && a.iota == b.iota && a.iota <= s.iota && a.id < 1 << s.iota;
        assert!(s.slots.iter().all(|l| l.iter().all(|&i| like(self.spec(i), self.spec(l[0])))), "one shape and one iota in a slot");
        let blank = |ids: &Vec<u64>| Object { id: ids[0], acc: vec![0; self.acc_words(ids[0])], ..Default::default() };
        let kids: Vec<Object> = s.slots.iter().map(blank).collect();
        let (kids, coins): (Vec<&Object>, _) = (kids.iter().collect(), vec![0; self.dims(s.iota).coins()]);
        let mut c = Cx::new(Mode::Setup, &s.shape);
        let inp = Inputs { key: [0; 4], children: &kids, root: [0; 4], trapdoor: None, coins: &coins };
        let (ports, _) = self.frame(&mut c, id, &inp, &mut Blank);
        (c, ports)
    }
    /// Fills the frame's part of the witness.
    pub fn witness(&self, id: u64, inp: &Inputs, oracle: &mut dyn Oracle) -> (Cx, Ports, Object) {
        let mut c = Cx::new(Mode::Witness, &self.spec(id).shape);
        let (ports, a) = self.frame(&mut c, id, inp, oracle);
        (c, ports, a)
    }
}

/// The part of a circuit that is special to its id, with its private data.
pub trait App {
    /// The output, from the children's outputs. None if the data do not meet the relation.
    fn root(&self, children: &[Dg]) -> Option<Dg>;
    /// All the private data.
    fn view(&self) -> Vec<u64>;
    /// Fills its part of the table, after the frame.
    fn fill(&self, c: &mut Cx, ports: &Ports);
}
/// The application of the circuits that repeat their child's output.
pub struct Pass;
impl App for Pass {
    fn root(&self, children: &[Dg]) -> Option<Dg> {
        Some(children[0])
    }
    fn view(&self) -> Vec<u64> {
        vec![]
    }
    fn fill(&self, _: &mut Cx, _: &Ports) {}
}
/// An application written as gadget code: from the children's outputs and its data to its output.
pub struct Gadget<'a> {
    pub code: &'a dyn Fn(&mut Cx, &[Dv], &[u64]) -> Dv,
    pub data: &'a [u64],
}
impl App for Gadget<'_> {
    fn root(&self, children: &[Dg]) -> Option<Dg> {
        let mut c = Cx::native();
        let kids: Vec<Dv> = children.iter().map(|d| c.cd(d)).collect();
        let r = (self.code)(&mut c, &kids, self.data);
        c.ok.then(|| dval(&r))
    }
    fn view(&self) -> Vec<u64> {
        self.data.to_vec()
    }
    fn fill(&self, c: &mut Cx, ports: &Ports) {
        let kids: Vec<Dv> = ports.children.iter().map(|p| dv(p)).collect();
        let r = (self.code)(c, &kids, self.data);
        c.eqd(&r, &ports.root);
    }
}

/// The registry as a prover holds it.
pub trait Provers {
    fn key(&self) -> Dg;
    fn oracle(&self) -> Box<dyn Oracle + '_>;
    /// an oracle that is asked for values only
    fn checker(&self) -> Box<dyn Oracle + '_> {
        self.oracle()
    }
    fn prove(&self, id: u64, table: Table, coins: Option<Coins>, attempt: u64) -> Result<Vec<u64>, Stop>;
    /// Puts four words where the circuit reads nothing, so that another attempt meets other challenges. The proof may show them.
    fn salt(&self, _id: u64, _table: &mut Table, _salt: &Dg) -> bool {
        false
    }
}

/// The frames, the matrices and their provers.
pub struct System {
    pub frames: Frames,
    pub registry: Registry,
    pub key: Dg,
    /// region number i makes table number i
    pub regions: Vec<Arc<Region>>,
    pub narrow: Vec<Prover>,
    pub wide: Vec<(u64, wide::Prover)>,
    /// working memory of the wide provers, by shape
    memory: RefCell<Vec<(Shape, wide::Memory)>>,
}
impl System {
    /// circuits: one for each line of the frames, in their order
    pub fn new(frames: Frames, circuits: Vec<Circuit>) -> System {
        let line = |(s, circuit): (&Spec, _)| Line { rank: s.rank, slots: s.slots.len(), iota: s.iota, circuit };
        let key = registry::key(&frames.specs.iter().zip(&circuits).map(line).collect::<Vec<_>>());
        System::with_key(frames, circuits, key)
    }
    /// The same, for circuits some of which have regions.
    pub fn with_regions(frames: Frames, circuits: Vec<Circuit>, regions: Vec<Arc<Region>>) -> System {
        let line = |(s, circuit): (&Spec, _)| Line { rank: s.rank, slots: s.slots.len(), iota: s.iota, circuit };
        let lines: Vec<_> = frames.specs.iter().zip(&circuits).map(line).collect();
        let key = registry::key_with(&lines, &regions.iter().map(|r| r.dg).collect::<Vec<_>>());
        assert!(frames.specs.iter().filter_map(|s| s.shape.ring).all(|g| g == regions[g.table].ring(g.kc, g.table)));
        let mut s = System { regions, ..System::with_key(frames, circuits, key) };
        s.narrow.iter_mut().for_each(|p| p.region = p.circuit.sh.ring.map(|g| s.regions[g.table].clone()));
        s
    }
    /// The same, under a key that the caller computed.
    pub fn with_key(frames: Frames, circuits: Vec<Circuit>, key: Dg) -> System {
        let registry = Registry::new(&circuits.iter().collect::<Vec<_>>());
        let (w, n): (Vec<_>, Vec<_>) = circuits.into_iter().partition(|c| c.sh.wide());
        let (narrow, wide) = (n.into_iter().map(Prover::new).collect(), w.iter().map(|c| (c.id, wide::Prover::new(c))).collect());
        System { frames, registry, key, regions: vec![], narrow, wide, memory: RefCell::default() }
    }
    /// Writes the key, the compiled registry and the narrow provers' matrices to a folder.
    pub fn save(&self, dir: &str) -> std::io::Result<()> {
        std::fs::write(format!("{dir}/registry"), bytes_of(&[&self.key[..], &self.registry.to_words()].concat()))?;
        for p in &self.narrow {
            let mut w = vec![];
            p.packed.write(&mut w);
            std::fs::write(format!("{dir}/m.{}", p.circuit.id), bytes_of(&w))?;
        }
        Ok(())
    }
    /// Starts from such a folder, able to check any object and to prove the narrow circuits ids.
    pub fn load(frames: Frames, dir: &str, ids: &[u64]) -> std::io::Result<System> {
        let read = |name: String| std::fs::read(format!("{dir}/{name}")).map(|b| words_from(&b));
        let w = read("registry".into())?;
        let prover = |&id: &u64| Ok(Prover::stored(id, &frames.spec(id).shape, &read(format!("m.{id}"))?));
        let narrow = ids.iter().map(prover).collect::<std::io::Result<_>>()?;
        let (key, registry) = (w[..4].try_into().unwrap(), Registry::from_words(&w[4..]));
        Ok(System { frames, registry, key, regions: vec![], narrow, wide: vec![], memory: RefCell::default() })
    }
    pub fn step(&self, id: u64, children: &[&Object], app: &dyn App, strings: &Strings) -> Result<Object, Failure> {
        self.frames.step(self, id, children, app, strings, None)
    }
    pub fn check(&self, a: &Object) -> bool {
        self.frames.check(&self.key, a, &mut *self.checker())
    }
}
impl Provers for System {
    fn key(&self) -> Dg {
        self.key
    }
    fn oracle(&self) -> Box<dyn Oracle + '_> {
        Box::new(WithRings {
            master: Box::new(Folder::new(&self.registry)),
            regions: self.regions.iter().map(|r| &**r).collect(),
            known: Default::default(),
        })
    }
    fn salt(&self, id: u64, table: &mut Table, salt: &Dg) -> bool {
        match self.narrow.iter().find(|p| p.circuit.id == id) {
            Some(p) => p.salt(table, salt),
            None => self.wide.iter().any(|p| p.0 == id && p.1.salt(table, salt)),
        }
    }
    fn checker(&self) -> Box<dyn Oracle + '_> {
        Box::new(WithRings {
            master: Box::new(Folder::values(&self.registry)),
            regions: self.regions.iter().map(|r| &**r).collect(),
            known: Default::default(),
        })
    }
    fn prove(&self, id: u64, table: Table, coins: Option<Coins>, attempt: u64) -> Result<Vec<u64>, Stop> {
        if let Some(p) = self.narrow.iter().find(|p| p.circuit.id == id) {
            return prove(p, &self.key, table, coins, attempt);
        }
        let (sh, mut mem) = (&self.frames.spec(id).shape, self.memory.borrow_mut());
        if mem.iter().all(|m| m.0 != *sh) {
            mem.push((sh.clone(), wide::Memory::new(sh)));
        }
        let p = &self.wide.iter().find(|p| p.0 == id).expect("a circuit of the registry").1;
        p.prove(&mut mem.iter_mut().find(|m| m.0 == *sh).unwrap().1, &self.key, &table, attempt)
    }
}

/// The strings from which a step of a hiding shape expands its randomness: a digest of the host's secret and the
/// caller's, a digest of the prover's code, and two strings from the system's generator.
#[derive(Clone, Copy, Default)]
pub struct Strings {
    pub hw: Dg,
    pub code: Dg,
    pub os: [Dg; 2],
}
impl Strings {
    /// hk is a digest of a file on the host, and cw a string that the caller may add.
    pub fn new(hk: &Dg, cw: Option<&Dg>, code: Dg) -> Strings {
        let hw = match cw {
            Some(cw) => blake2b(tag("step.hw"), &blake2b(tag("step.cw"), &[*hk, *cw].concat())),
            None => blake2b(tag("step.hw"), hk),
        };
        Strings { hw, code, os: [os_seed(), os_seed()] }
    }
}
fn tag(s: &str) -> u64 {
    s.bytes().rev().fold(0, |t, b| t << 8 | b as u64)
}

/// Why a step gives no object.
#[derive(Debug, PartialEq, Clone, Copy)]
pub enum Failure {
    /// the children do not fit the slots
    Slots,
    /// the application's relation is not met
    Relation,
    /// a child is not accepted, or the table does not satisfy the circuit
    Circuit,
    /// eight attempts stopped
    Attempts,
    /// the new object does not pass Check
    Check,
}

impl Frames {
    /// One recursive step: up to eight attempts, each with new draws. Without masks the first attempt draws nothing, and the
    /// later ones are salted. A narrow object is checked before it is released.
    pub fn step(
        &self,
        reg: &dyn Provers,
        id: u64,
        children: &[&Object],
        app: &dyn App,
        strings: &Strings,
        trapdoor: Option<(Dg, Dg)>,
    ) -> Result<Object, Failure> {
        self.step_until(reg, id, children, app, strings, trapdoor, &|_| true)
    }
    /// The same, where an attempt also stops if keep refuses its object.
    pub fn step_until(
        &self,
        reg: &dyn Provers,
        id: u64,
        children: &[&Object],
        app: &dyn App,
        strings: &Strings,
        trapdoor: Option<(Dg, Dg)>,
        keep: &dyn Fn(&Object) -> bool,
    ) -> Result<Object, Failure> {
        let (s, key) = (self.spec(id), reg.key());
        let fits = |(a, ids): (&&Object, &Vec<u64>)| ids.contains(&a.id) && a.acc.len() == self.acc_words(a.id);
        if children.len() != s.slots.len() || !children.iter().zip(&s.slots).all(fits) {
            return Err(Failure::Slots);
        }
        let root = app.root(&children.iter().map(|a| a.out).collect::<Vec<_>>()).ok_or(Failure::Relation)?;
        let (mut seed, zk) = ([0; 8], s.shape.zk || s.shape.salted);
        if zk {
            let mut long = app.view();
            for a in children {
                long.extend([a.id, a.rank].iter().chain(&a.out).chain(&a.acc).chain(&a.proof));
            }
            long.push(long.len() as u64);
            let (out, line) = (trapdoor.map_or(root, |t| t.1), [id, s.rank, trapdoor.is_some() as u64, 0]);
            let m = [strings.os[0], strings.hw, key, strings.code, line, out, blake2b(tag("step.in"), &long)].concat();
            seed[..4].copy_from_slice(&blake2b(tag("step.sd"), &m));
        }
        for i in 0..8 {
            seed[4] = i;
            let draws = if zk { Stream::new(&seed, "fold", 4 + self.dims(s.iota).coins()).words() } else { vec![0; 4] };
            let inp = Inputs { key, children, root, trapdoor, coins: &draws[4..] };
            let (mut c, ports, mut a) = self.witness(id, &inp, &mut *reg.oracle());
            app.fill(&mut c, &ports);
            if !c.ok {
                return Err(Failure::Circuit);
            }
            let mut table = c.finish(id).0;
            if !zk && i > 0 {
                reg.salt(id, &mut table, &os_seed());
            }
            let coins = zk.then(|| {
                let mut m = [&blake2b(tag("step.os"), &strings.os[1]), &seed[..4], &draws[..4], &key[..]].concat();
                (s.shape.zb()..s.shape.cap()).for_each(|u| m.extend(&table.block(u)[160..s.shape.words()]));
                Coins::from_key(&s.shape, &blake2b_512(tag("step.mk"), &m))
            });
            // a masked attempt has new draws, and an unmasked one a new range of nonces
            match reg.prove(id, table, coins, if zk { 0 } else { i }) {
                Ok(p) => a.proof = p,
                Err(Stop::Invalid) => return Err(Failure::Circuit),
                Err(Stop::Unlucky) => continue,
            }
            if !keep(&a) {
                continue;
            }
            if s.shape.wide() || self.check(&key, &a, &mut *reg.checker()) {
                return Ok(a);
            }
            // a proof that the verifier refuses is a stop like the others
            if self.verify(&key, &a, &mut *reg.checker()) {
                return Err(Failure::Check);
            }
        }
        Err(Failure::Attempts)
    }
}

/// The sixteen circuits of the 81 kB variant.
pub fn sixteen() -> Vec<Spec> {
    sixteen_at(Variant::Seeded)
}
/// The sixteen circuits, in the order of the registry key.
pub fn sixteen_at(v: Variant) -> Vec<Spec> {
    let (cache, p) = (vec![1, 2, 3, 4], vec![5, 6, 7, 11, 10, 19]);
    let q = vec![5, 6, 7, 11, 10, 19, 8, 9];
    let [pool, seal, big, mid] = Shape::variant(v);
    // the width of wr, and the first copied block of mg, up, wr and wc
    let (width, first) = match v {
        Variant::Seeded => (64, [320, 330, 1024, 512]),
        Variant::Johnson => (64, [320, 330, 1024, 512]),
        Variant::CubeRoot => (32, [320, 330, 1024, 512]),
        Variant::Unique => (16, [384, 394, 1024, 512]),
    };
    let line = |id: u64, name, rank, slots: Vec<Vec<u64>>, copies| Spec {
        id,
        name,
        shape: match id {
            65 => seal.clone(),
            16 | 17 => big.clone(),
            18 => mid.clone(),
            _ => pool.clone(),
        },
        rank,
        iota: if id < 5 { 3 } else { 5 },
        slots,
        trap: id < 16 || id == 19,
        passes: matches!(id, 18 | 19 | 65),
        copies,
    };
    vec![
        line(5, "pay", 1, vec![], None),
        line(6, "mg", 2, vec![q.clone(); 2], Some((first[0], 2))),
        line(7, "mv", 2, vec![p.clone()], None),
        line(65, "seal", 3, vec![vec![11, 7]], None),
        line(8, "null", 0, vec![], None),
        line(9, "sgx", 0, vec![vec![8, 9]], None),
        line(11, "rl", 2, vec![q], None),
        line(1, "hs", 0, vec![], None),
        line(2, "up", 0, vec![cache.clone(); 2], Some((first[1], 2))),
        line(10, "val", 1, vec![cache.clone()], None),
        line(3, "hv", 0, vec![], None),
        line(4, "bd", 0, vec![cache], None),
        line(16, "wr", 2, vec![p; width], Some((first[2], width))),
        line(17, "wc", 2, vec![vec![16, 17]; 8], Some((first[3], 8))),
        line(18, "dn", 2, vec![vec![16, 17]], None),
        line(19, "imp", 2, vec![vec![18]], None),
    ]
}
