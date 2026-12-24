//! A chain of closed epochs for tests and benchmarks, and the meaning of the facts about history (Section A.2), read from it.
use super::{cache::*, *}; use base::Rng; use facts::{epoch::*, values::{lambda, nf, packed, sn}}; use std::collections::{BTreeMap, HashMap, HashSet};

pub struct World { pub p: Params, pub sw: usize, pub epochs: Vec<Closed>, pub rng: Rng, /** openings of lambda */ pub opened: HashMap<Dg, (Dg, u64)>, /** filler values in a block, blocks in an epoch */ pub fill: (usize, usize) }
impl World {
    pub fn new(p: &Params, sw: usize, seed: u64) -> World { World { p: *p, sw, epochs: vec![], rng: Rng::new(seed), opened: HashMap::new(), fill: (3, 8) } }
    /// T_{j-1}
    pub fn before(&self, j: u64) -> Dg { if j == 0 { Z } else { self.epochs[j as usize - 1].t } }
    /// Close the next epoch. Value i of first goes in the first blocks, those of last in the last block.
    pub fn close(&mut self, first: &[Dg], last: &[Dg]) { let (mut r, (n, blocks)) = (AppendTree::new(&self.p), self.fill); let each = first.len().div_ceil(blocks - 1);
        for b in 0..blocks { let mut v: Vec<Dg> = (0..n).map(|_| self.rng.dg()).collect(); v.extend(if b + 1 == blocks { last } else { &first[first.len().min(b * each)..first.len().min((b + 1) * each)] });
            r.push(100 + b * 4186 / (blocks - 1), &v); }
        let prev = self.before(self.epochs.len() as u64); self.epochs.push(Closed::new(&self.p, self.sw, r, prev).unwrap()); }
    /// A note to be born in the next epoch.
    pub fn note(&mut self, value: u64) -> Note { let (cm, e0) = (self.rng.dg(), self.epochs.len() as u64); self.opened.insert(lambda(&cm, e0), (cm, e0));
        Note { cm, e0, k: self.rng.dg(), value, position: self.opened.len() as u64, birth: Default::default(), paths: vec![] } }
    /// Give a host the next epoch; born lists its notes of any epoch.
    pub fn serve(&self, h: &mut Paths, born: &[Note]) -> bool { let e = &self.epochs[h.end as usize];
        let paths: BTreeMap<Dg, Exclusion> = h.notes.iter().filter_map(|(l, n)| Some((*l, e.s.exclusion(&n.nf(h.end))?))).collect();
        let new = born.iter().filter(|n| n.e0 == h.end).filter_map(|n| Some(Note { birth: e.birth(&self.p, &n.cm, &n.nf(n.e0), false)?, paths: vec![], ..n.clone() })).collect(); h.take(e.t, &paths, new) }
    /// Is the digest that the register exports a true NOTE or NS? Its fields are read from the first word.
    pub fn holds(&self, s: &State, links: &HashSet<Dg>) -> bool { let head = 5 ^ kmul(s.ns, 5 ^ 6) ^ kmul(s.a, 1 << 8) ^ kmul(s.te, 1 << 32); let (a, te) = (head >> 8 & 0xff_ffff, head >> 32);
        if s.ns > 1 || head & 255 != [5, 6][s.ns as usize] { return false; }
        let link = links.contains(&s.t) || self.epochs.iter().any(|e| e.t == s.t); let canonical = te >= 1 && te as usize <= self.epochs.len() && s.t == self.before(te);
        let clear = |from: u64| (from..te).all(|j| !self.epochs[j as usize].s.contains(&nf(&s.lambda, &s.k, j)));
        if s.ns == 1 { return a <= te && (link || s.t == s.t0 && a == te) && (!canonical || s.t0 == self.before(a) && clear(a)); }
        let Some((cm, e0)) = self.opened.get(&s.lambda) else { return false };
        te > a && link && *e0 == a && *cm != Z && (!canonical || { let r = &self.epochs[a as usize].r;
            r.find(cm).is_some_and(|(slot, _)| !r.values(slot >> (SLOT_BITS - self.p.sx) << (SLOT_BITS - self.p.sx)).contains(&nf(&s.lambda, &s.k, a))) && clear(a + 1) }) }
    /// Run an application outside the circuit over true children. None if it refuses; otherwise whether its root is true.
    pub fn judge(&self, id: usize, roots: &[Dg], w: &SyncWit) -> Option<bool> { let mut c = Cx::native(); let r: Vec<Dv> = roots.iter().map(|x| c.cd(x)).collect(); TRACE.set(Some(Default::default()));
        let o = val(&match id { FLAT => flat(&mut c, &self.p, w), MG => mg(&mut c, &r, w), _ => tail(&mut c, &self.p, &r, w) });
        let (out, links) = TRACE.take().unwrap(); base::failed(); if !c.ok { return None; } let links: HashSet<Dg> = links.into_iter().collect();
        let page = packed(&out.iter().map(|s| s.map_or(Z, |s| digest(&s))).collect::<Vec<_>>()); let kept = match id { MG => sn(&roots[0], &roots[1]), TAIL => roots[0], _ => Z };
        Some((o == sn(&page, &Z) || o == sn(&page, &kept)) && out.iter().flatten().all(|s| self.holds(s, &links))) }
}
/// The digest of a register's fact, with its first word formed as the circuit forms it.
pub fn digest(s: &State) -> Dg { let head = 5 ^ kmul(s.ns, 5 ^ 6) ^ kmul(s.a, 1 << 8) ^ kmul(s.te, 1 << 32); values::kh("st", &[&[head], &s.lambda, &s.k, &if s.ns == 1 { values::kh("tt", &[&s.t0, &s.t]) } else { s.t }]) }
