//! Subset-closed stamps: one proof for the root of a tagged tree of statement digests; pruning needs no proving.
pub mod recursion; pub mod tree; mod specified;
use base::*; use prover::circuit::*; use recursion::*; pub use tree::{Toll, Tree};
/// Leaf shapes at 132 bits (usable compressions in the name) and two insecure fast ones for tests. Ids 9 to 20 are the test and node shapes.
pub const LEAF_703: &str = "10,50,1,1,8,0,192,6,12,40,18,4,12,25,19@1";
pub const LEAF_799: &str = "10,50,1,1,8,0,216,6,12,41,18,4,12,26,16@2";
pub const LEAF_959: &str = "10,50,1,1,8,0,256,6,12,42,19,4,12,27,14@3";
pub const LEAF_1151: &str = "11,50,1,1,8,0,304,6,12,44,18,4,13,24,20@4";
pub const LEAF_1247: &str = "11,50,1,1,8,0,328,6,12,45,17,4,13,25,17@5";
pub const LEAF_1343: &str = "11,50,1,1,8,0,352,6,12,45,19,4,13,25,18@6";
pub const LEAF_1471: &str = "11,50,1,1,8,0,384,6,12,46,19,4,13,25,19@7";
pub const LEAF_1535: &str = "11,50,1,1,8,0,400,6,12,46,20,4,13,26,15@8";
pub const LEAF_1631: &str = "11,50,1,1,8,0,424,6,12,47,19,4,13,26,16@21";
pub const LEAF_1871: &str = "11,50,1,1,8,0,484,6,12,49,17,4,13,26,18@22";
pub const LEAF_1951: &str = "11,50,1,1,8,0,504,6,12,49,19,4,13,26,19@23";
pub const LEAF_1983: &str = "11,50,1,1,8,0,512,6,13,42,19,4,13,26,19@24";
pub const LEAF_2175: &str = "12,50,1,1,8,0,560,6,13,43,19,4,13,27,16@25";
pub const LEAF_2303: &str = "12,50,1,1,8,0,592,6,13,43,20,4,13,27,17@26";
pub const LEAF_2399: &str = "12,50,1,1,8,0,616,6,13,44,18,4,13,27,18@27";
pub const LEAF_2527: &str = "12,50,1,1,8,0,324,6,13,44,20,5,13,24,22@28";
pub const LEAF_2751: &str = "12,50,1,1,8,0,352,6,14,39,19,5,13,25,18@29";
pub const LEAF_2943: &str = "12,50,1,1,8,0,376,6,14,39,21,5,13,25,19@30";
pub const LEAF_3327: &str = "12,50,1,1,8,0,424,6,15,35,21,5,13,25,21@31";
pub const LEAF_3711: &str = "12,50,1,1,8,0,472,6,15,36,19,5,13,26,18@32";
pub const LEAF_4031: &str = "12,50,1,1,8,0,256,6,15,36,21,3,15,26,19,3,15,20,19@33";
/// geometries for 2, 4 and 8 input slots at scales S and L
pub const GEO_S: [&str; 3] = [LEAF_1871, LEAF_2399, LEAF_3327]; pub const GEO_L: [&str; 3] = [LEAF_1951, LEAF_2527, LEAF_3711];
pub const LEAF_TEST_799: &str = "10,53,1,1,8,0,54,6,10,8,0,6,5,4,0@9";
pub const LEAF_TEST_1471: &str = "11,53,1,1,8,0,96,6,11,8,0,6,6,4,0@10";
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Profile { SmallTest, Pair, Throughput, /** with the feature "tower", the only full-size table that has the third wrap */ ThirdWrap }
/// pair: 2-to-1 nodes; wide: (shape, leaves per node for each group, merge arity); term: terminal wrap; deep: extra wrap and its terminal; cover: terminals per cover node (needs wide).
/// Levels: 1-8 merge, 9 deep wrap, 10 terminal; covers 11-12 merge, 13 wrap, 14 terminal.
#[derive(Clone)] pub struct Config { pub pair: String, pub wide: Option<(String, Vec<usize>, usize)>, pub term: String, pub deep: Option<(String, String)>, pub trims: usize, pub toll: bool, pub cover: usize }
impl Config { pub fn of(p: Profile) -> Config { let s = String::from; match p {
    Profile::SmallTest => Config { pair: s("12,64,1,0,0,0,64,6,10,8,0,6,5,4,0@11"), wide: Some((s("13,64,1,0,0,0,128,6,11,8,0,6,6,4,0@12"), vec![4, 4], 4)), term: s("11,64,1,0,0,1,40,6,9,8,0,6,4,4,0@13"), deep: Some((s("11,64,1,0,0,0,40,6,9,8,0,6,4,4,0@14"), s("11,64,1,0,0,1,36,6,9,8,0,6,4,4,0@15"))), trims: 0, toll: false, cover: 4 },
    _ => Config { pair: s("12,52,1,0,0,0,404,6,13,46,21,5,13,25,20@16"), wide: (p != Profile::Pair).then(|| (s("15,52,1,0,0,0,392,6,12,107,19,4,12,46,20,4,12,28,18@17"), vec![16, 16], 8)),
        term: s("11,52,1,0,0,1,416,6,14,35,20,4,13,25,21@18"), deep: (!prover::hash::TOWER || p == Profile::ThirdWrap).then(|| (s("11,52,1,0,0,0,416,6,16,28,19,4,15,21,20@19"), s("11,52,1,0,0,1,312,6,17,23,27,4,17,17,24@20"))), trims: 0, toll: false, cover: 8 * (p != Profile::Pair) as usize } } } }
#[derive(Clone, PartialEq, Debug)] pub struct Stamp { pub agg: Agg, pub tree: Tree }
#[derive(Default, Clone, Debug)] pub struct Ids { pub groups: Vec<Vec<usize>>, pub wl: Vec<usize>, pub wm: usize, pub pl: Vec<usize>, pub pm: usize, pub trim: usize, pub wrap: usize, pub wp: usize, pub deep: usize, pub tl: Vec<usize>, pub tm: usize, pub td: usize, pub cl: Vec<usize>, pub cm: usize, pub cw: usize, pub ct: usize }
pub struct Tower { pub r: Registry, pub ids: Ids, pub cfg: Config, pub log: std::sync::Mutex<Vec<(usize, f64)>> }
impl Stamp {
    pub fn height(&self) -> u64 { self.agg.height }
    pub fn active(&self) -> Vec<Dg> { self.tree.active() }
    /// Unmerge: keep the chosen leaves, no proving. None if nothing is left.
    pub fn project(&self, mut keep: impl FnMut(&Dg) -> bool) -> Option<Stamp> { let tree = self.tree.project(&mut keep); tree.canonical().then(|| Stamp { agg: self.agg.clone(), tree }) }
    /// id, height, tree, accumulator, proof. Leaf digests come from the bodies.
    pub fn encode(&self) -> Vec<u8> { [&[self.agg.id as u8, self.agg.height as u8][..], &self.tree.encode(), &bytes(&self.agg.acc), &bytes(&self.agg.proof)].concat() }
}
/// Resolve overlaps: each wanted digest stays active in the first stamp that has it.
pub fn cover(stamps: &[Stamp], want: impl Fn(&Dg) -> bool) -> Vec<Stamp> { let mut seen = std::collections::HashSet::new(); stamps.iter().filter_map(|s| s.project(|d| want(d) && seen.insert(*d))).collect() }
impl Tower {
    /// groups: leaf circuits, one shape per group; class numbers run through the groups in order.
    pub fn new(groups: Vec<Vec<Circuit>>, p: Profile) -> Tower { let t = Tower::with(groups, Config::of(p)); assert!(p == Profile::SmallTest || t.r.c.iter().flatten().all(|c| c.sh.bits() >= 132.), "shape below 132 bits"); t }
    pub fn with(groups: Vec<Vec<Circuit>>, cfg: Config) -> Tower { if prover::hash::TOWER { Tower::specified(groups, cfg, 0) } else { Tower::wrapped(groups, vec![], cfg) } }
    /// wr: (leaf id, shape, finishing relation); these leaves are inner circuits and their wraps form one more group
    pub fn wrapped(groups: Vec<Vec<Circuit>>, wr: Vec<(usize, String, App)>, cfg: Config) -> Tower { let (mut ids, mut lv, mut nd, mut n) = (Ids::default(), vec![], vec![], 1); let lg = |n: usize| n.next_power_of_two().trailing_zeros() as usize;
        for g in groups { ids.groups.push((n..n + g.len()).collect()); for c in g { lv.push((n, c)); n += 1; } }
        // A group that holds an inner circuit is removed from those that can be merged. Setting KEEP retains it, for a test in signature-rows.
        if !wr.is_empty() { ids.groups.retain(|g| std::env::var("KEEP").is_ok() || wr.iter().all(|w| !g.contains(&w.0))); ids.groups.push((n..n + wr.len()).collect()); for w in wr { nd.push((n, Node { sh: Shape::parse(&w.1), k: 1, ch: vec![w.0], ib: 7, trims: 0, toll: false, lv: (1, 1), levels: 0, app: Some(w.2) })); n += 1; } } let (ng, ibl) = (ids.groups.len(), lg(n));
        let mut add = |id: usize, sh: &str, k: usize, ch: &[usize], ib: usize, trims: usize, lv: (u64, u64)| { nd.push((id, Node { sh: Shape::parse(sh), k, ch: ch.to_vec(), ib, trims, toll: cfg.toll, lv, levels: 0, app: None })); id };
        let nw = if cfg.wide.is_some() { ng + 1 } else { 0 }; let tr = (cfg.trims > 0) as usize; let np = ng + 1 + tr + cfg.wide.is_some() as usize; let w: Vec<usize> = (n..n + nw).collect(); let ibw = lg(n + nw); n = 1 << ibw; let p: Vec<usize> = (n..n + np).collect();
        let ib = lg(n + np); n = 1 << ib; let (m, t) = ((1, 8), n << cfg.deep.is_some() as usize);
        if let Some((sh, k, km)) = &cfg.wide { for g in 0..ng { ids.wl.push(add(w[g], sh, k[g.min(k.len() - 1)], &ids.groups[g], ibw, 0, m)); } ids.wm = add(w[ng], sh, *km, &w, ibw, 0, m); ids.wrap = add(p[np - 1], &cfg.pair, 1, &w, ib, 0, m); }
        for g in 0..ng { ids.pl.push(add(p[g], &cfg.pair, 2, &ids.groups[g], ib, 0, m)); } ids.pm = add(p[ng], &cfg.pair, 2, &p, ib, 0, m); if tr > 0 { ids.trim = add(p[ng + 1], &cfg.pair, 1, &p, ib, cfg.trims, m); }
        ids.tm = add(t, &cfg.term, 1, &p, ib, 0, (10, 10)); for g in 0..ng { ids.tl.push(add(t + 1 + g, &cfg.term, 1, &ids.groups[g], if nw > 0 { ib } else { ibl }, 0, (10, 10))); }
        if let Some((a, b)) = &cfg.deep { ids.deep = add(n, a, 1, &p, ib, 0, (9, 9)); ids.td = add(t + 1 + ng, b, 1, &[n], ib + 1, 0, (10, 10)); }
        if let (Some((sh, _, km)), true) = (&cfg.wide, cfg.cover > 0) { let c = t + 2 + ng; let ic = lg(c + 5); ids.cl.push(add(c, sh, cfg.cover, &(t..t + 1 + ng).collect::<Vec<_>>(), ic, 0, (11, 11)));
            if ids.td > 0 { ids.cl.push(add(c + 1, sh, cfg.cover << (cfg.cover >= 8) as usize, &[ids.td], ic, 0, (11, 11))); } ids.cm = add(c + 2, sh, *km, &ids.cl, ic, 0, (12, 12));
            ids.cw = add(c + 3, &cfg.pair, 1, &[&ids.cl[..], &[c + 2]].concat(), ic, 0, (13, 13)); ids.ct = add(c + 4, &cfg.term, 1, &[c + 3], ic, 0, (14, 14)); }
        Tower { r: registry(lv, nd), ids, cfg, log: Default::default() } }
    /// Level-0 stamp from a leaf proof of the given class (public words: digest, circuit id, 0, 0).
    pub fn leaf(&self, class: usize, d: Dg, proof: Vec<u64>) -> Stamp { Stamp { agg: Agg { proof, stmt: d, acc: vec![], id: 1 + class, height: 0 }, tree: Tree::Leaf(d) } }
    pub fn circuit(&self, class: usize) -> &Circuit { self.r.c[1 + class].as_ref().unwrap() }
    /// One proving step with circuit id over 1..=k children.
    pub fn step(&self, id: usize, ch: &[&Stamp], toll: Option<(Dg, u64)>) -> Option<Stamp> { if self.fixed() { return toll.is_none().then(|| self.step_from(id, ch, 1))?; } let nd = &self.r.node.get(id)?.as_ref()?.0; if ch.is_empty() || ch.len() > nd.k || ch.iter().any(|s| !nd.ch.contains(&s.agg.id)) { return None; }
        let mut hi = Hints { height: nd.lv.0.max(1 + ch.iter().map(|s| s.height()).max()?), ..Default::default() }; if hi.height > nd.lv.1 { return None; }
        if ch.iter().all(|s| s.agg.proof.is_empty() && s.tree == Tree::Cut(Z)) { return Some(Stamp { agg: Agg { id, height: hi.height, ..Default::default() }, tree: Tree::Cut(Z) }); } // planning only
        let mut l: Vec<Option<Tree>> = (0..nd.k).map(|i| ch.get(i).map(|s| s.tree.clone())).collect();
        while l.len() > 1 { l = l.chunks(2).map(|p| { hi.join.push(p[1].is_some() as u64); match &p[1] { Some(b) => Some(Tree::node(p[0].clone()?, b.clone())), None => p[0].clone() } }).collect(); }
        let mut tree = l.pop()??; while hi.trims.len() < nd.trims { let Some((t, w)) = tree.trim_one(TRIM_DEPTH) else { break }; tree = t; hi.trims.push(w); }
        if let Some((cm, rate)) = toll { (hi.toll_on, hi.toll) = (1, (cm, rate)); tree = Tree::toll(Toll { cm, rate, level: hi.height }, tree); }
        let t = std::time::Instant::now(); let agg = aggregate(&self.r, id, &(0..nd.k).map(|i| &ch[i.min(ch.len() - 1)].agg).collect::<Vec<_>>(), &hi)?;
        self.log.lock().unwrap().push((id, t.elapsed().as_secs_f64() * 1e3)); (agg.stmt == tree.root()).then_some(Stamp { agg, tree }) }
    fn k(&self, id: usize) -> usize { self.r.node[id].as_ref().unwrap().0.k }
    fn takes(&self, id: usize, s: &Stamp) -> bool { id > 0 && self.r.node[id].as_ref().unwrap().0.ch.contains(&s.agg.id) }
    /// Independent steps, four at a time; in turn while a circuit check is deleted.
    fn steps(&self, jobs: &[(usize, &[Stamp])], toll: Option<(Dg, u64)>) -> Option<Vec<Stamp>> { use rayon::prelude::*; let f = |j: &(usize, &[Stamp])| self.step(j.0, &j.1.iter().collect::<Vec<_>>(), toll);
        if seen().iter().any(|n| !on(n)) { return jobs.iter().map(f).collect(); } let mut o = vec![]; for c in jobs.chunks(4) { o.extend(c.par_iter().map(f).collect::<Option<Vec<_>>>()?); } Some(o) }
    /// Merge the lowest stamps first, the partial group before all others: fewest steps and least level.
    fn reduce(&self, id: usize, mut v: Vec<Stamp>, toll: Option<(Dg, u64)>) -> Option<Vec<Stamp>> { while v.len() > 1 { v.sort_by_key(|s| s.height()); let k = self.k(id); let f = (v.len() - 2) % (k - 1) + 2; let h = v[f - 1].height(); let n = f + (v.iter().filter(|s| s.height() <= h).count() - f) / k * k;
        let s = self.steps(&[&v[..f]].into_iter().chain(v[f..n].chunks(k)).map(|c| (id, c)).collect::<Vec<_>>(), if f == v.len() { toll } else { None })?; v.drain(..n); v.extend(s); } Some(v) }
    /// Merge any non-terminal stamps into one. None on an invalid or terminal input or past the height bound.
    pub fn aggregate(&self, v: Vec<Stamp>) -> Option<Stamp> { self.aggregate_toll(v, None) }
    /// The toll (cm, rate) is placed once, at the top.
    pub fn aggregate_toll(&self, v: Vec<Stamp>, toll: Option<(Dg, u64)>) -> Option<Stamp> { let i = &self.ids; let total = v.len(); if total == 1 && toll.is_none() { return v.into_iter().next(); } if self.fixed() { return toll.is_none().then(|| self.merge_all(v))?; }
        let (mut w, mut p, mut l) = (vec![], vec![], vec![vec![]; i.groups.len()]);
        for s in v { if let Some(g) = i.pl.iter().position(|id| self.takes(*id, &s)) { l[g].push(s) } else if self.takes(i.wm, &s) { w.push(s) } else if self.takes(i.pm, &s) { p.push(s) } else { return None } }
        let (mut jobs, mut any) = (vec![], !w.is_empty() && p.is_empty()); any |= i.wm > 0 && p.is_empty() && l.iter().any(|l| l.len() >= 4);
        for (g, l) in l.iter().enumerate() { let mut r = &l[..]; while !r.is_empty() { let id = if i.wm > 0 && (any || r.len() >= 4) { i.wl[g] } else { i.pl[g] }; let n = self.k(id).min(r.len()); jobs.push((id, &r[..n])); r = &r[n..]; } }
        if jobs.len() == 1 && jobs[0].1.len() == total { return self.steps(&jobs, toll)?.pop(); }
        for s in self.steps(&jobs, None)? { if self.takes(i.wm, &s) { w.push(s) } else { p.push(s) } }
        if total == 1 { return if p.is_empty() { self.step(i.wrap, &[&w[0]], toll) } else { self.step(i.pm, &[&p[0]], toll) }; }
        if p.is_empty() { return self.reduce(i.wm, w, toll)?.pop(); }
        if let Some(s) = self.reduce(i.wm, w, None)?.pop() { p.push(self.step(i.wrap, &[&s], None)?); } self.reduce(i.pm, p, toll)?.pop() }
    /// Load rule from (id, level) alone: these non-terminal stamps still merge into one terminal.
    pub fn mergeable(&self, v: &[(usize, u64)]) -> bool { v.is_empty() || self.aggregate(v.iter().map(|&(id, height)| Stamp { agg: Agg { id, height, ..Default::default() }, tree: Tree::Cut(Z) }).collect()).and_then(|s| self.finalize(&s, false)).is_some() }
    /// One more level that removes up to cfg.trims cuts.
    pub fn trim(&self, s: &Stamp) -> Option<Stamp> { if self.takes(self.ids.wm, s) { self.trim(&self.step(self.ids.wrap, &[s], None)?) } else { self.step(self.ids.trim, &[s], None) } }
    /// Small block form; projectable but not mergeable.
    pub fn finalize(&self, s: &Stamp, deep: bool) -> Option<Stamp> { if self.fixed() { return self.block_proof(s, deep); } let i = &self.ids;
        if let Some(g) = i.tl.iter().position(|id| self.takes(*id, s)) { return if deep && i.deep > 0 { self.finalize(&self.step(i.pl[g], &[s], None)?, true) } else { self.step(i.tl[g], &[s], None) }; }
        if self.takes(i.wm, s) { return self.finalize(&self.step(i.wrap, &[s], None)?, deep); }
        if deep && i.deep > 0 { self.step(i.td, &[&self.step(i.deep, &[s], None)?], None) } else { self.step(i.tm, &[s], None) } }
    /// One stamp for a range of blocks: terminals grouped by geometry (order kept inside a group), at most merge-arity groups of cfg.cover.
    pub fn cover_range(&self, v: &[Stamp]) -> Option<Stamp> { if self.fixed() { return self.covering(v.to_vec()); } let i = &self.ids; let mut jobs = vec![]; let kind = |s: &Stamp| i.cl.iter().copied().find(|id| self.takes(*id, s));
        let mut v = v.to_vec(); v.sort_by_key(|s| kind(s)); for run in v.chunk_by(|a, b| kind(a) == kind(b)) { let id = kind(&run[0])?; for c in run.chunks(self.k(id)) { jobs.push((id, c)); } }
        let mut s = self.steps(&jobs, None)?; if s.len() > 1 { s = self.steps(&[(i.cm, &s)], None)?; } self.step(i.ct, &[&self.step(i.cw, &[s.first()?], None)?], None) }
    /// Cover whose active leaves are the roots of all stamps of the blocks; the non-terminal stamps of each block are merged and finalized first.
    pub fn cover_blocks(&self, blocks: &[Vec<Stamp>]) -> Option<Stamp> { let mut v = vec![];
        if self.fixed() { return self.covering(blocks.iter().flatten().map(|s| Stamp { agg: s.agg.clone(), tree: Tree::Leaf(s.agg.stmt) }).collect()); }
        for b in blocks { let (t, r): (Vec<_>, Vec<_>) = b.iter().map(|s| Stamp { agg: s.agg.clone(), tree: Tree::Leaf(s.agg.stmt) }).partition(|s| s.height() == 10); v.extend(t); if !r.is_empty() { v.push(self.finalize(&self.aggregate(r)?, true)?); } } self.cover_range(&v) }
    /// roots: the stamp roots in the cover's traversal order; the caller checks that they are all the roots of the range.
    pub fn verify_cover(&self, b: &[u8], roots: &[Dg]) -> bool { need("cover.level", b.get(1) == Some(&14)) && self.verify_bytes(b, roots) }
    /// root of the pruned tree and the length of the map (id, level, tree)
    pub fn map(&self, b: &[u8], active: &[Dg]) -> Option<(Dg, usize)> { let (t, n) = Tree::decode(b.get(2..)?, &mut |i| active.get(i).copied())?; (need("map.active", t.active() == active) && t.canonical()).then(|| (t.root(), 2 + n)) }
    pub fn cuts(&self, b: &[u8]) -> Option<usize> { Tree::count_cuts(b.get(2..)?) }
    /// active: the digests the validator recomputed from bodies, in traversal order.
    pub fn verify(&self, s: &Stamp, active: &[Dg]) -> bool { need("stamp.active", s.active() == active) && need("tree.canonical", s.tree.canonical()) && need("stamp.root", s.tree.root() == s.agg.stmt)
        && need("stamp.leaf.bare", s.height() > 0 && self.r.mini[s.agg.id].is_none() || matches!(s.tree, Tree::Leaf(_))) && need("stamp.toll.levels", s.tree.levels_ok(if self.cfg.toll { s.height() } else { 0 })) && verify_agg(&self.r, &s.agg) }
    /// known id and room for a proof, before any tree work
    fn long(&self, b: &[u8]) -> Option<()> { (b.len() >= 8 * proof_len(self.r.c[*b.first()? as usize].as_ref()?).0).then_some(()) }
    /// Number of active leaves an encoded stamp expects.
    pub fn count(&self, b: &[u8]) -> Option<usize> { self.long(b)?; Some(Tree::decode(b.get(2..)?, &mut |i| (i < 1 << 20).then_some(Z))?.0.active().len()) }
    pub fn decode(&self, b: &[u8], active: &[Dg]) -> Option<Stamp> { self.long(b)?; let (tree, n) = Tree::decode(b.get(2..)?, &mut |i| active.get(i).copied())?; let (id, r) = (b[0] as usize, &b[2 + n..]);
        let al = 3 * self.r.node.get(id)?.as_ref().map_or(0, |x| x.1.len()); if !need("stamp.length", r.len() % 8 == 0) || r.len() < 8 * al { return None; } let w = words(r);
        Some(Stamp { agg: Agg { proof: w[al..].to_vec(), stmt: tree.root(), acc: w[..al].to_vec(), id, height: b[1] as u64 }, tree }) }
    pub fn verify_bytes(&self, b: &[u8], active: &[Dg]) -> bool { self.decode(b, active).is_some_and(|s| self.verify(&s, active)) }
}
/// Demo leaf with the load of a transaction: n compressions, about 4 words, 4 products and 0.5 adders each.
pub fn demo(c: &mut Cx, class: u64, n: usize, s: u64) { c.id = class + 1; let mut x = c.digest(&[s, class, 3, 4]);
    for i in 0..n as u64 - 1 { if i % 3 < 2 { x = climb_in(c, D_FOREST, &x, &vec![((x[0].v() % 3) as u8, [[i, s, 1, 2], [9, 9, s, i]])], 1); } else { let y = c.hw(app(D_E, i + class), &x); let b = leq(c, &x[0], &y[1]); x = seld(c, &b, &x, &y);
        for _ in 0..4 { bit(c, "demo", 1); } and(c, &x[0], &y[0]); } }
    let d = c.hw(app(D_STMT, 0), &x); for i in 0..4 { c.public(1 + i, &d[i]); } }
pub fn demo_circuit(sh: &str, class: u64) -> (Circuit, Count) { let sh = Shape::parse(sh); let mut c = Cx::new(Mode::Setup, &sh); demo(&mut c, class, sh.cap() - sh.zb() - 1, 0); let n = c.n.clone(); (c.finish().1.unwrap(), n) }
pub fn demo_leaf(t: &Tower, class: usize, s: u64) -> Stamp { let ci = t.circuit(class); for r in 0.. { let mut c = Cx::new(Mode::Witness, &ci.sh); demo(&mut c, class as u64, ci.sh.cap() - ci.sh.zb() - 1, s); let w = c.finish().0; let d = w.x[1..5].try_into().unwrap();
    if let Some(p) = prover::prove::prove(ci, &ci.vk, w, &[s, class as u64, r, 77], false) { return t.leaf(class, d, p); } } unreachable!() }
