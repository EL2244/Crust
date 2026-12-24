//! Proofs on the ranked step: real ones, or the stand-in that runs each circuit's relation directly.
use crate::{chain::*, proofs::*, rules::*};
use authority::chain::plan;
use base::{failed, need, Dg, Z};
use flat::SignatureCheck;
use prover::circuit::{Cx, Dv};
use std::any::Any;
use std::collections::HashSet;
use std::sync::{atomic::*, Arc, Mutex};
use step::{Cheat, Coins, Entry, Object, Registry, System};
use tower::{plan::Goal, pool::Pool, trees::Target, Layout};
use values::{signature, value, *};

/// The preimage-proof signature, or a stand-in, in the slot of a flat authority proof.
pub struct Slot { pub scheme: signature::Scheme, pub alg: u64 }
impl SignatureCheck for Slot {
    type Witness = Vec<u64>;
    fn alg(&self) -> u64 { self.alg }
    fn copies(&self) -> bool { self.scheme == signature::Scheme::Ap }
    fn check(&self, c: &mut Cx, _: usize, w: &Vec<u64>, kd: &Dv, msg: &Dv) { self.scheme.check_in(c, kd, msg, w) }
}

/// Lays out the witness of a flat authority proof. With force, any list of replies is laid out as it comes.
pub trait Lay: Send + Sync { fn lay(&self, s: &Subject, masks: &[Masked], force: bool) -> Option<Box<dyn Any>>; }
pub struct Flat<S: SignatureCheck> { pub form: flat::Form, pub check: Arc<S>, /** the witness of a check, from a reply and its message */ pub read: fn(&[u64], &Dg) -> S::Witness }
impl<S: SignatureCheck + Send + 'static> Lay for Flat<S> where S::Witness: 'static {
    fn lay(&self, s: &Subject, masks: &[Masked], force: bool) -> Option<Box<dyn Any>> {
        let (mut cells, mut given) = (vec![None; s.rk.len()], vec![]);
        for m in masks {
            for o in &m.cells { *cells.get_mut(o.cell)? = Some(flat::Opening { pol: o.pol, mask: o.mask }); }
            for q in &m.quorums { for (seat, sig) in &q.signed {
                given.push(flat::Signed { policy: q.policy.clone(), seat: *seat, mask: m.mask(), class: m.class, sig: (self.read)(sig, &m.message(s)) });
            } }
        }
        if let Ok(w) = flat::assemble(&self.form, &*self.check, &s.m, &s.rk, &cells, &given) { return Some(Box::new(w)); }
        if !force || given.is_empty() { return None; }
        let mut w = flat::Witness::empty(0);
        w.rk[..s.rk.len().min(32)].copy_from_slice(&s.rk[..s.rk.len().min(32)]);
        w.m = s.m;
        for (i, x) in given.iter().enumerate().take(self.form.r) {
            let before = i.checked_sub(1).map(|j| &given[j]);
            w.checks.push(x.check(before.is_none_or(|b| b.policy.pol != x.policy.pol), before.is_none_or(|b| b.mask != x.mask)));
        }
        let n = w.checks.len();
        w.checks.resize(self.form.r, flat::Check { nw: 1, nm: 0, ..w.checks[n - 1].clone() });
        for (i, o) in cells.iter().enumerate().take(32) { if let Some(o) = o {
            let at = |p: &Dg| flat::bits(given[..n].iter().rposition(|x| x.policy.pol == *p).unwrap_or(0));
            w.slots[i] = flat::Slot { covered: 1, rk_mask: o.mask, pointer: [at(&o.pol[0]), at(&o.pol[1])], ..Default::default() };
        } }
        Some(Box::new(w))
    }
}

/// A one-layer seal on two lists.
pub trait ListSeal: Send + Sync {
    fn seal(&self, values: &[Object], authorities: &[Object], force: bool) -> Option<Vec<u8>>;
    fn check(&self, values: &[Dg], authorities: &[Dg], seal: &[u8]) -> bool;
    fn weight(&self, values: usize, authorities: usize) -> u64;
    fn lanes(&self) -> [usize; 2];
    /// The digest of the listed formats.
    fn head(&self) -> Dg;
    /// The tests of programs and tables.
    fn start(&self) -> bool;
}

pub enum Authority { Chain(authority::Params, Object), Flat(Box<dyn Lay>) }
pub enum Sealer {
    Tower,
    Lists(Box<dyn ListSeal>),
    /// Checks the objects and logs the root or the lists.
    Logged(Form, Mutex<HashSet<Dg>>),
}

pub struct Backend {
    pub r: Registry, pub layout: Layout, pub authority: Authority, pub sealer: Sealer,
    /// Prove false witnesses too.
    pub force: AtomicBool,
    /// Steps of the tower proved at once.
    pub jobs: usize,
}

const LOGGED: u8 = 64;
fn lists_digest(v: &[Dg], a: &[Dg]) -> Dg { list("SCLists", &[list("SCLane0", v), list("SCLane1", a)]) }

impl Backend {
    fn with(layout: Layout, wallet: Vec<Entry>, system: System, sealer: Sealer, authority: impl FnOnce(&Registry) -> Authority) -> Backend {
        let mut r = match sealer {
            Sealer::Tower => layout.registry(wallet, system),
            _ => Registry::new(step::Params { pers: layout.pers, ..authority::registry_params(system) }, wallet),
        };
        r.hashes = layout.hashes();
        Backend { authority: authority(&r), r, layout, sealer, force: false.into(), jobs: 1 }
    }
    pub fn sealed(w: &authority::Wallet, system: System, sealer: Sealer) -> Backend {
        Backend::with(Layout::sealed(), w.entries(), system, sealer, |r| Authority::Chain(w.auth, authority::chain::Prover::new(r, w.auth).null))
    }
    /// P and a flat authority proof, under the standard-parts design's tower with the given shapes.
    pub fn flat<S: SignatureCheck + Send + 'static>(d: usize, shape_p: &str, a: Entry, f: Flat<S>, tower: [&'static str; 4],
        system: System, sealer: Sealer) -> Backend where S::Witness: 'static {
        let w = authority::Wallet { value: value::Params::standard(d), shape_p: shape_p.into(), ..authority::Wallet::new(d, signature::Scheme::Ideal) };
        let entries = vec![w.entry_p(), a];
        Backend::with(Layout::standard(tower), entries, system, sealer, |_| Authority::Flat(Box::new(f)))
    }
    pub fn logged(form: Form) -> Sealer { Sealer::Logged(form, Default::default()) }
    fn place(&self, kind: Kind) -> (usize, u64) {
        match kind {
            Kind::Value => (self.layout.p, 0),
            Kind::Authority => (self.layout.a, self.layout.a_rank),
            Kind::Part => (authority::AU, authority::PARTY),
            Kind::Seal => (64, self.layout.seal()),
        }
    }
    pub fn ideal(&self) -> bool { self.r.p.system == System::StandIn }
    /// A stand-in object carries its root, so that it serves no other statement.
    fn release(&self, a: Option<Object>) -> Proved {
        let mut a = a.ok_or_else(|| { let f = failed(); if f.is_empty() { vec!["prover"] } else { f } })?;
        if self.ideal() { a.proof[..4].copy_from_slice(&a.root); }
        Ok(a.encode())
    }
    fn step(&self, id: usize, rank: u64, kids: &[&Object], w: &dyn Any, hedge: &Dg) -> Option<Object> {
        let cheat = Cheat { force: self.force.load(Ordering::Relaxed), ..Default::default() };
        self.r.step_with(id, rank, kids, vec![], w, &Coins { hedge: *hedge, ..Default::default() }, &cheat)
    }
    pub fn decode(&self, kind: Kind, root: &Dg, object: &[u8]) -> Option<Object> {
        let a = self.r.decode(object, root)?;
        let (id, rank) = self.place(kind);
        (need("object.id", a.id == id) && need("object.rank", a.rank == rank)).then_some(a)
    }
    /// A pool of checked wallet proofs and the target for this list.
    pub fn pool(&self, l: &[(Facts, Vec<Vec<u8>>)]) -> Option<(Pool<'_>, Target)> {
        let mut pool = Pool::new(&self.r, &self.layout);
        pool.jobs = self.jobs;
        for a in self.objects(l)?.concat() { if !pool.receive(a) { return None; } }
        let (v, a) = lanes(&l.iter().map(|x| x.0.clone()).collect::<Vec<_>>());
        Some((pool, Target::new(v, a)))
    }
    fn objects(&self, l: &[(Facts, Vec<Vec<u8>>)]) -> Option<[Vec<Object>; 2]> {
        let mut o = [vec![], vec![]];
        for (f, b) in l {
            if b.len() != f.values.len() + 1 { return None; }
            for (d, x) in f.values.iter().zip(b) { o[0].push(self.decode(Kind::Value, d, x)?); }
            o[1].push(self.decode(Kind::Authority, &f.authority, b.last()?)?);
        }
        Some(o)
    }
    /// One step of J on two parts.
    pub fn join_step(&self, s: &Subject, parts: [(u64, &Object); 2]) -> Proved {
        let w = authority::relation::Join { m: classes(&s.m), r: s.r(), cov: parts.map(|p| p.0), ..Default::default() };
        self.release(self.step(authority::J, authority::PARTY + 1, &parts.map(|p| p.1), &w, &Z))
    }
    /// A logged seal on lists whose proofs were not checked, for attacks on the checker's own tests.
    pub fn seal_roots(&self, v: &[Dg], a: &[Dg]) -> Option<Vec<u8>> {
        let Sealer::Logged(_, log) = &self.sealer else { return None };
        log.lock().unwrap().insert(lists_digest(v, a));
        Some([&[LOGGED][..], &bytes(&lists_digest(v, a))].concat())
    }
    fn logged_has(log: &Mutex<HashSet<Dg>>, root: &Dg, seal: &[u8]) -> bool {
        seal.len() == 33 && seal[0] == LOGGED && seal[1..] == bytes(root) && log.lock().unwrap().contains(root)
    }
}

impl Verifier for Backend {
    fn check(&self, kind: Kind, root: &Dg, object: &[u8]) -> bool {
        if let (Kind::Seal, Sealer::Logged(_, log)) = (kind, &self.sealer) { return Backend::logged_has(log, root, object); }
        self.decode(kind, root, object).is_some_and(|a| (!self.ideal() || a.proof[..4] == *root) && self.r.check(&a))
    }
    fn check_lists(&self, v: &[Dg], a: &[Dg], seal: &[u8]) -> bool {
        need("seal.zero", !v.contains(&Z) && !a.contains(&Z)) && match &self.sealer {
            Sealer::Lists(s) => s.check(v, a, seal),
            Sealer::Logged(_, log) => Backend::logged_has(log, &lists_digest(v, a), seal),
            Sealer::Tower => false,
        }
    }
    fn lanes(&self) -> [usize; 2] { match &self.sealer { Sealer::Lists(s) => s.lanes(), _ => [2560, 2560] } }
    fn seal_weight(&self, values: usize, authorities: usize) -> u64 {
        match &self.sealer { Sealer::Lists(s) => s.weight(values, authorities), Sealer::Logged(Form::OneLayer, _) => 256, _ => 0 }
    }
}

impl Prover for Backend {
    fn value(&self, w: &value::Witness, hedge: &Dg) -> Proved { failed(); self.release(self.step(self.layout.p, 0, &[], w, hedge)) }
    fn authority(&self, s: &Subject, masks: &[Masked], kind: Kind, hedge: &Dg) -> Proved {
        failed();
        match &self.authority {
            Authority::Flat(f) => {
                let w = f.lay(s, masks, self.force.load(Ordering::Relaxed) || self.ideal()).ok_or(vec!["flat.layout"])?;
                self.release(self.step(flat::ID, 0, &[], &*w, hedge))
            }
            Authority::Chain(p, null) => {
                let plan = plan(p, s, masks);
                let run = || {
                    let mut a = match &plan.start { Some(w) => self.step(authority::AU0, 0, &[], w, hedge)?, None => null.clone() };
                    for (i, w) in plan.steps.iter().enumerate() {
                        let rank = if i + 1 == plan.steps.len() { self.place(kind).1 } else { a.rank + 1 };
                        a = self.step(authority::AU, rank, &[&a], w, hedge)?;
                    }
                    Some(a)
                };
                self.release(run())
            }
        }
    }
    fn join(&self, s: &Subject, parts: &[(u64, Vec<u8>)], hedge: &Dg) -> Proved {
        let Authority::Chain(p, null) = &self.authority else { return Err(vec!["join.flat"]) };
        let parts = parts.iter().map(|(cov, b)| {
            let root = s.root(*cov);
            self.check(Kind::Part, &root, b).then(|| Some((*cov, self.r.decode(b, &root)?))).flatten()
        }).collect::<Option<Vec<_>>>().ok_or(vec!["join.part"])?;
        let prover = authority::chain::Prover { r: &self.r, p: *p, null: null.clone() };
        self.release(prover.join(s, &parts, &Coins { hedge: *hedge, ..Default::default() }))
    }
    fn seal(&self, l: &[(Facts, Vec<Vec<u8>>)]) -> Proved {
        match &self.sealer {
            Sealer::Tower => {
                let (mut pool, target) = self.pool(l).ok_or(vec!["pool.check"])?;
                self.release(pool.make(&target, Goal::Seal, &Coins::default()))
            }
            Sealer::Lists(s) => {
                let [v, a] = self.objects(l).ok_or(vec!["seal.input"])?;
                s.seal(&v, &a, self.force.load(Ordering::Relaxed)).ok_or(vec!["seal.prover"])
            }
            Sealer::Logged(form, log) => {
                let ok = l.iter().all(|(f, o)| o.len() == f.values.len() + 1
                    && f.values.iter().zip(o).all(|(d, o)| self.check(Kind::Value, d, o)) && self.check(Kind::Authority, &f.authority, &o[o.len() - 1]));
                if !need("seal.input", ok) { return Err(vec!["seal.input"]); }
                let f: Vec<Facts> = l.iter().map(|x| x.0.clone()).collect();
                let (v, a) = lanes(&f);
                let root = if *form == Form::OneLayer { lists_digest(&v, &a) } else { seal_root(&f) };
                log.lock().unwrap().insert(root);
                Ok([&[LOGGED][..], &bytes(&root)].concat())
            }
        }
    }
}
