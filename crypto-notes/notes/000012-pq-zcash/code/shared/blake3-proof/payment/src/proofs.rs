//! Real proofs: leaf classes registered in an aggregation tower.
use crate::{leaf::*, ledger::Verifier, schedule::*}; use base::*; use prover::circuit::Shape; use stamp::*;
pub type CertFn = Box<dyn Fn(&Params, &Node, &Dg, &[(Dg, u64)], &Dg, &[u8]) -> bool + Send + Sync>;
pub struct Real { pub p: Params, pub classes: Vec<Class>, pub tower: Tower, pub cert: Option<CertFn> }
impl Real { pub fn new(p: &Params, groups: &[(&str, Vec<Class>)], prof: Profile) -> Real { let mut id = 0;
        Real { p: p.clone(), classes: groups.iter().flat_map(|g| g.1.clone()).collect(), tower: Tower::new(groups.iter().map(|(s, c)| c.iter().map(|c| { id += 1; setup_id(p, c, &Shape::parse(s), id).0 }).collect()).collect(), prof), cert: None } }
    pub fn class(&self, w: &Wit) -> Option<usize> { self.classes.iter().position(|c| (c.ins, c.outs) == (w.ins.len(), w.outs.len()) && c.bus == (w.x[0] == 1)) }
    pub fn prove(&self, w: &Wit, seed: &Dg) -> Option<Stamp> { let class = self.class(w)?; let ci = self.tower.circuit(class);
        for i in 0..8 { let (wt, ok) = witness(&self.p, &self.classes[class], ci, w); if !ok { return None; } let (d, s) = (wt.x[1..5].try_into().unwrap(), prf(seed, 0, i));
            if let Some(pr) = prover::prove::prove(ci, &ci.vk, wt, &s, false) { return Some(self.tower.leaf(class, d, pr)); } } None } }
impl Verifier for Real { fn stamp(&self, b: &[u8], a: &[Dg]) -> bool { self.tower.verify_bytes(b, a) } fn shape(&self, i: usize, o: usize) -> bool { self.classes.iter().any(|c| (c.ins, c.outs) == (i, o)) }
    fn map(&self, b: &[u8], a: &[Dg]) -> Option<(Dg, usize)> { self.tower.map(b, a) } fn cover(&self, b: &[u8], r: &[Dg]) -> bool { self.tower.verify_cover(b, r) }
    fn cuts(&self, b: &[u8]) -> usize { self.tower.cuts(b).unwrap_or(1 << 40) }
    fn mergeable(&self, s: &[&[u8]]) -> bool { self.tower.mergeable(&s.iter().map(|b| (*b.first().unwrap_or(&0) as usize, self.level(b) as u64)).collect::<Vec<_>>()) }
    fn level(&self, b: &[u8]) -> u32 { *b.get(1).unwrap_or(&0) as u32 }
    fn cert(&self, p: &Params, n: &Node, r: &Dg, s: &[(Dg, u64)], c: &Dg, b: &[u8]) -> bool { self.cert.as_ref().is_some_and(|f| f(p, n, r, s, c, b)) } }
