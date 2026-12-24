//! A block prover's cache of checked objects, and the prover that runs a plan.
use crate::{plan::*, trees::*, Kind, Layout};
use base::{need, Dg};
use prover::fast::Pv;
use rayon::prelude::*;
use std::{sync::Mutex, time::Instant};
use step::{Cheat, Coins, Object, Registry};

pub struct Pool<'a> {
    pub r: &'a Registry, pub l: &'a Layout,
    pub objects: Vec<Object>, pub known: Known,
    /// tables kept from Check, for the first step over the object
    kept: Vec<Mutex<Option<Pv>>>,
    /// keep the tables of an authority proof's accumulator on receipt
    pub keep: bool,
    /// steps proved at once
    pub jobs: usize,
    /// (kind, seconds) of every step proved
    pub log: Vec<(Kind, f64)>,
}
impl<'a> Pool<'a> {
    pub fn new(r: &'a Registry, l: &'a Layout) -> Pool<'a> { Pool { r, l, objects: vec![], known: Known::default(), kept: vec![], keep: true, jobs: 1, log: vec![] } }
    fn add(&mut self, o: Object, t: Option<Pv>) { self.objects.push(o); self.kept.push(Mutex::new(t)); }
    /// A wallet proof, whose root the caller computed from the body.
    pub fn receive(&mut self, o: Object) -> bool {
        if !need("pool.wallet", (o.id, o.rank) == (self.l.p, 0) || (o.id, o.rank) == (self.l.a, self.l.a_rank)) { return false; }
        self.checked(o)
    }
    fn checked(&mut self, o: Object) -> bool {
        let t = self.r.check_keep(&o);
        if !need("pool.check", t.is_some()) { return false; }
        let keep = self.keep;
        self.add(o, t.flatten().filter(|_| keep)); true
    }
    /// A release, with the facts that its listing does not cut: those of the cells, and the authority roots.
    pub fn receive_release(&mut self, bytes: &[u8], listing: &Listing, values: &[Dg], authority: &[Dg]) -> bool {
        let mut k = Known::default();
        let Some(root) = listing.root([values, &authority.iter().map(au).collect::<Vec<_>>()], &mut k) else { return false };
        let Some(o) = self.r.decode(bytes, &root) else { return false };
        if !need("release.id", o.id == self.l.id(Kind::Rel) && self.l.grades.contains(&o.rank)) || !self.checked(o) { return false; }
        self.known.0.extend(k.0); true
    }
    pub fn items(&self) -> Vec<Item> { self.objects.iter().map(|o| Item { id: o.id, rank: o.rank, root: o.root }).collect() }
    pub fn plan(&mut self, t: &Target, goal: Goal) -> Option<Plan> { plan(self.l, &self.items(), &mut self.known, t, goal) }
    /// Prove the steps of a plan, lowest rank first. Inner objects join the cache, and the last object is returned.
    pub fn prove(&mut self, p: &Plan, coins: &Coins) -> Option<Object> {
        let mut made: Vec<Option<Object>> = vec![None; p.steps.len()];
        let mut order: Vec<usize> = (0..p.steps.len()).collect();
        order.sort_by_key(|i| p.steps[*i].rank);
        for row in order.chunk_by(|a, b| p.steps[*a].rank == p.steps[*b].rank) { for jobs in row.chunks(self.jobs) {
            let one = |i: &usize| {
                let (s, t) = (&p.steps[*i], Instant::now());
                let kids: Vec<&Object> = s.kids.iter().map(|k| match k { Src::Have(j) => &self.objects[*j], Src::Made(j) => made[*j].as_ref().unwrap() }).collect();
                let kept = s.kids.iter().map(|k| match k { Src::Have(j) => self.kept[*j].lock().unwrap().take(), _ => None }).collect();
                let w = choices(s, &kids.iter().map(|k| k.root).collect::<Vec<_>>(), &self.known);
                let o = self.r.step_with(self.l.id(s.kind), s.rank, &kids, kept, &w, coins, &Cheat::default())?;
                (o.root == s.root).then(|| (o, t.elapsed().as_secs_f64()))
            };
            let done: Vec<_> = if jobs.len() > 1 { jobs.par_iter().map(one).collect::<Option<_>>()? } else { vec![one(&jobs[0])?] };
            for (i, (o, t)) in jobs.iter().zip(done) { made[*i] = Some(o); self.log.push((p.steps[*i].kind, t)); }
        } }
        let last = made.pop()??;
        for (o, s) in made.into_iter().zip(&p.steps) { if s.kind.wide() || s.kind.small() { self.add(o?, None); } }
        Some(last)
    }
    pub fn make(&mut self, t: &Target, goal: Goal, coins: &Coins) -> Option<Object> { let p = self.plan(t, goal)?; self.prove(&p, coins) }
    /// Merge wallet proofs as they arrive: one first-level step on up to 32 cells and 32 authority proofs, or on 64 cells.
    pub fn arrive(&mut self, values: &[Dg], authority: &[Dg]) -> bool {
        let Some(p) = first_level(self.l, &self.items(), &mut self.known, values, authority) else { return false };
        match self.prove(&p, &Coins::default()) { Some(o) => { self.add(o, None); true } None => false }
    }
    /// The joined variant's first level, on the last n objects received. The caller has put the openings of their roots into known.
    pub fn arrive_joined(&mut self, n: usize) -> bool {
        let ((k, slots), from) = (if n <= 8 { (Kind::Ws, 8) } else { (Kind::Wx, 64) }, self.objects.len() - n);
        let kids: Vec<Src> = (0..slots).map(|i| Src::Have(from + if i < n { i } else { 0 })).collect();
        let (l, r): (Vec<Dg>, Vec<Dg>) = (0..slots).map(|i| self.known.open(&self.objects[from + if i < n { i } else { 0 }].root).unwrap()).unzip();
        let bits = [packing(slots, n), packing(slots, n)];
        let (l, r) = (self.known.tree(&l, &bits[0]), self.known.tree(&r, &bits[1]));
        let s = Step { kind: k, rank: self.l.inner.0, kids, root: self.known.join(&l, &r), bits, values: vec![], lone: false };
        match self.prove(&Plan { steps: vec![s], small: 0 }, &Coins::default()) { Some(o) => { self.add(o, None); true } None => false }
    }
    /// Drop cached inner objects.
    pub fn forget(&mut self, drop: impl Fn(&Object) -> bool) {
        let keep: Vec<bool> = self.objects.iter().map(|o| !drop(o)).collect();
        let mut i = keep.iter(); self.objects.retain(|_| *i.next().unwrap());
        let mut i = keep.iter(); self.kept.retain(|_| *i.next().unwrap());
    }
}
/// Rule C3 for one seal.
pub fn check_seal(r: &Registry, l: &Layout, bytes: &[u8], t: &Target) -> bool {
    need("seal.nonempty", t.lanes[0].len() > 0 && t.lanes[1].len() > 0)
        && r.decode(bytes, &t.root()).is_some_and(|o| need("seal.id", (o.id, o.rank) == (l.id(Kind::Seal), l.seal())) && r.check(&o))
}
