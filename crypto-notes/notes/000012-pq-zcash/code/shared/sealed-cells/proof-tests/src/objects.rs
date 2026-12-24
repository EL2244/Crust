//! Real objects of the sealed-cell registry, with the tables from which they are proved.
use authority::{chain::*, relation::*, sample::*, *};
use base::{Rng, Z};
use prover::{circuit::*, prove::*};
use std::any::Any;
use step::{Cheat, Coins, Object, Registry, System};
use tower::{plan::Goal, pool::Pool, trees::Target, Kind, Layout};
use values::{signature::Scheme, value};

pub struct Chain { pub wallet: Wallet, pub layout: Layout, pub r: Registry }
/// A step's id, rank, children and witness.
pub struct Job { pub name: &'static str, pub id: usize, pub rank: u64, pub kids: Vec<Object>, pub w: Box<dyn Any + Send + Sync> }
impl Chain {
    pub fn new(d: usize) -> Chain {
        let (wallet, layout) = (Wallet::new(d, Scheme::Ap), Layout::sealed());
        let r = layout.registry(wallet.entries(), System::Real);
        Chain { wallet, layout, r }
    }
    /// P in another shape, beside the registry with the seal in another shape.
    pub fn with(shape_p: &str, seal: &'static str) -> Chain {
        let (mut wallet, mut layout) = (Wallet::new(15, Scheme::Ap), Layout::sealed());
        layout.shapes[3] = seal;
        let r = layout.registry(wallet.entries(), System::Real);
        wallet.shape_p = shape_p.into();
        Chain { wallet, layout, r }
    }
    /// The circuit and table of job j. P is set up on its own, in the wallet's shape.
    pub fn alone(&self, j: usize) -> (Circuit, Witness) {
        let job = &self.jobs(1)[j];
        if job.id != P { return (self.circuit(job.id).clone(), self.table(job)); }
        let mut c = Cx::new(Mode::Witness, &Shape::parse(&self.wallet.shape_p));
        value::circuit(&mut c, &self.wallet.value, &self.r.reg, job.w.downcast_ref().unwrap());
        (value::setup(&self.wallet.value, &self.wallet.shape_p).0, c.finish().0)
    }
    pub fn circuit(&self, id: usize) -> &Circuit { self.r.c[id].as_ref().unwrap() }
    pub fn public(&self, o: &Object) -> [u64; 8] {
        let s = self.r.statement(o);
        [1, s[0], s[1], s[2], s[3], o.id as u64, o.rank, 0]
    }
    pub fn prove(&self, j: &Job) -> Object { self.r.step(j.id, j.rank, &j.kids.iter().collect::<Vec<_>>(), &*j.w, &Coins::default()).unwrap() }
    pub fn table(&self, j: &Job) -> Witness {
        let mut c = Cx::new(Mode::Witness, &self.r.entry(j.id).shape);
        self.r.assign(&mut c, j.id, j.rank, &j.kids.iter().collect::<Vec<_>>(), &*j.w, &Cheat::default());
        assert!(c.ok);
        c.finish().0
    }
    /// An object of each wide shape, over the wallet proofs of one payment.
    pub fn wide(&self, jobs: &[Job]) -> [Object; 2] {
        let (mut pool, p) = (Pool::new(&self.r, &self.layout), self.prove(&jobs[0]));
        let root = p.root;
        assert!(pool.receive(p) && pool.arrive(&[root], &[]));
        [pool.objects.pop().unwrap(), jobs[5].kids[0].clone()]
    }
    /// An object with any root, proved as if its narrow circuit had no glue.
    pub fn forged(&self, id: usize, root: base::Dg) -> Object {
        let e = self.r.entry(id);
        let mut o = Object { id, rank: e.band.1, root, acc: self.r.dense(id).to_vec(), proof: vec![] };
        if let Some(d) = self.r.format[id] { let v = step::fold::tables(&self.r.c, d, &o.acc).val(); o.acc[3 * d.rounds()..].copy_from_slice(&v.0); }
        let (x, mut c) = (self.public(&o), Cx::new(Mode::Witness, &e.shape));
        for i in 1..8 { let w = c.word(x[i]); c.public(i, &w); }
        o.proof = prove_dbg(&without_glue(self.circuit(id)), &self.r.reg, c.finish().0, &[1; 4], false, &mut Dbg::default()).unwrap();
        o
    }
    /// A step whose proof is valid and whose accumulator is false: its prover verified a forged child against empty matrices.
    pub fn over_forged(&mut self, j: &Job) -> Object {
        let id = j.kids[0].id;
        let empty = without_glue(self.circuit(id));
        let kept = self.r.c[id].replace(empty);
        let kid = self.forged(id, j.kids[0].root);
        let o = self.r.step_with(j.id, j.rank, &[&kid], vec![], &*j.w, &Coins::default(), &Cheat { force: true, ..Default::default() });
        self.r.c[id] = kept;
        o.unwrap()
    }
    /// One job for each narrow circuit, from a joint transaction of a 2-of-3 account and a single owner.
    pub fn jobs(&self, seed: u64) -> Vec<Job> {
        let (p, r, l, coins) = (&self.wallet.auth, &mut Rng::new(seed), &self.layout, Coins::default());
        let (a, b) = (Account::new(p, r, 2, 3), Account::new(p, r, 1, 1));
        let cells = values::sample::cells(&self.wallet.value, r, &[[a.pol(); 2], [b.pol(); 2]], 10);
        let s = subject(r, &cells);
        let masks = [masked(p, &s, &cells, &[0], 0, &[(&a, &[0, 2])]), masked(p, &s, &cells, &[1], 0, &[(&b, &[0])])];
        let prover = Prover::new(&self.r, *p);
        let job = |name, id, rank, kids: &[&Object], w: Box<dyn Any + Send + Sync>| Job { name, id, rank, kids: kids.iter().map(|k| (*k).clone()).collect(), w };
        let first = plan(p, &s, &masks[..1]);
        let mut jobs = vec![job("P", P, 0, &[], Box::new(cells[0].clone())), job("Au0", AU0, 0, &[], Box::new(first.start.unwrap()))];
        let au0 = self.prove(&jobs[1]);
        jobs.push(job("Au", AU, PARTY, &[&au0], Box::new(first.steps[0].clone())));
        let parts = [self.prove(&jobs[2]), prover.prove_part(&s, &masks[1..], &coins).unwrap()];
        let join = Join { m: values::classes(&s.m), r: s.r(), cov: [1, 2], ..Default::default() };
        jobs.push(job("J", J, 13, &[&parts[0], &parts[1]], Box::new(join)));
        let j = self.prove(&jobs[3]);
        jobs.push(job("Arr", ARR, 14, &[&j], Box::new(())));
        let au = self.r.step(AU, RELEASE, &[&self.prove(&jobs[4])], &idle(p, &s, 3, &Z), &coins).unwrap();
        let value = |w: &value::Witness| self.r.step(P, 0, &[], w, &coins).unwrap();
        let (mut pool, values) = (Pool::new(&self.r, l), cells.iter().map(value).collect::<Vec<_>>());
        let target = Target::new(values.iter().map(|o| o.root).collect(), vec![au.root]);
        assert!(values.into_iter().chain([au]).all(|o| pool.receive(o)));
        pool.make(&target, Goal::Release(1), &coins).unwrap();
        let d = pool.objects.iter().find(|o| o.root == target.root() && l.kind(o.id).is_some_and(Kind::small)).unwrap();
        jobs.push(job("rel", l.id(Kind::Rel), l.grades[0], &[d], Box::new(())));
        jobs.push(job("top", l.id(Kind::Top), l.top(), &[d], Box::new(())));
        let top = self.prove(&jobs[6]);
        jobs.push(job("seal", l.id(Kind::Seal), l.seal(), &[&top], Box::new(())));
        jobs
    }
}

pub fn without_glue(c: &Circuit) -> Circuit {
    let mut c = c.clone();
    c.rep.iter_mut().chain(&mut c.top).for_each(|m| { m.ent.clear(); m.ptr.fill(0); });
    c
}

/// A of the standard-parts design with r checks of ML-DSA-87, and tables for two payments.
pub fn standard(r: usize) -> (Circuit, [Witness; 2]) {
    let (e, s) = mldsa::entry(flat::ID, mldsa::Ring::Product, r, mldsa::SHAPES[r - 1]);
    let (shape, f) = (e.shape.clone(), flat::Form::standard(r));
    let reg = Registry::new(registry_params(System::Real), vec![e]);
    let table = |seed| {
        let (p, given) = flat::sample::quorum(&f, &*s, seed, 1, 1, 1);
        let mut c = Cx::new(Mode::Witness, &shape);
        reg.assign(&mut c, flat::ID, 0, &[], &p.assemble(&f, &*s, &given).unwrap(), &Cheat::default());
        assert!(c.ok);
        c.finish().0
    };
    (reg.c[flat::ID].clone().unwrap(), [table(1), table(2)])
}
