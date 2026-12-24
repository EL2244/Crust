//! Subset-closed stamps: one proof for the root of a tagged tree of statement digests; pruning needs no proving.
#[path = "../../../blake3-proof/stamp/src/tree.rs"] pub mod tree;
pub mod recursion;
use base::*; use prover::circuit::*; use recursion::*; pub use tree::{Toll, Tree};
/// Insecure fast leaf shapes for tests (usable compressions in the name).
pub const LEAF_TEST_799: &str = "10,53,1,1,8,1,108,6,10,8,0,5,6,4,0@9";
pub const LEAF_TEST_1471: &str = "11,53,1,1,8,1,192,6,11,8,0,5,7,4,0@10";
const WIDE: &str = "17,106,1,0,0,1,768,7,11,209,16,4,10,84,15,4,9,30,15/81,1029,4@3"; const DOWN: &str = "13,106,1,0,0,1,512,7,12,59,18,5,11,20,17/83,759,4@4";
/// The keyed-data mode: wide, down, pair, terminal, deep, deep terminal. Terminal proofs have binary trees, which are shorter.
const KEYED_SHAPES: [&str; 6] = ["17,106,1,0,0,0,560,7,11,175,17,4,10,75,16,4,9,28,17/61,820,4@3", "13,106,1,0,0,0,384,7,11,66,18,5,10,22,18/55,603,4@4", "12,52,1,0,0,0,336,6,13,44,21,5,13,15,21/70,708,4@5",
    "11,52,1,0,0,2,336,6,15,30,20,4,12,16,21/66,535,4@6", "11,52,1,0,0,0,336,6,14,34,19,4,13,15,21/68,715,4@7", "11,52,1,0,0,2,288,6,15,29,21,4,13,14,23/65,504,4@8"];
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Profile { SmallTest, Pair, Throughput }
/// pair: 2-to-1 nodes; wide: (shape, leaves per node for each group, merge arity); term: terminal wrap; deep: extra wrap and its terminal; cover: terminals per cover node (needs wide).
/// Levels: 1-8 merge, 9 deep wrap, 10 terminal (two more with a down shape and no covers); covers 11-12 merge, 13 wrap, 14 terminal.
#[derive(Clone)] pub struct Config { pub pair: String, pub wide: Option<(String, Vec<usize>, usize)>, pub term: String, pub deep: Option<(String, String)>, pub trims: usize, pub toll: bool, pub cover: usize, pub down: Option<String>, /** Cleared check (c, depth) on group 0, update classes in the wide shape */ pub xs: Option<(usize, usize, Vec<UClass>)> }
impl Config { pub fn of(p: Profile) -> Config { let s = String::from;
    match p {
    Profile::SmallTest => Config { pair: s("12,64,1,0,0,1,192,6,10,8,0,5,6,4,0@11"), wide: Some((s("13,64,1,0,0,1,384,6,11,8,0,5,7,4,0@12"), vec![4, 4], 4)), term: s("11,64,1,0,0,1,120,6,9,8,0,5,5,4,0@13"), deep: Some((s("11,64,1,0,0,1,120,6,9,8,0,5,5,4,0@14"), s("11,64,1,0,0,1,112,6,9,8,0,5,5,4,0@15"))), trims: 0, toll: false, cover: 4, down: None, xs: None },
    _ if KEYED => { let [wide, down, pair, term, deep, last] = KEYED_SHAPES.map(s); let t = p == Profile::Throughput;
        Config { pair, wide: t.then(|| (wide, vec![64], 8)), down: t.then_some(down), term, deep: Some((deep, last)), trims: 0, toll: false, cover: 0, xs: None } }
    _ => Config { pair: s("12,52,1,0,0,1,416,6,14,40,20,5,13,15,21/90,697,4@5"), wide: (p == Profile::Throughput).then(|| (s(WIDE), vec![64], 8)), down: (p == Profile::Throughput).then(|| s(DOWN)),
        term: s("11,52,1,0,0,1,440,6,14,35,21,4,12,17,19/82,684,3@6"), deep: Some((s("11,52,1,0,0,1,448,6,14,36,18,4,13,16,14/93,781,4@7"), s("11,52,1,0,0,1,440,6,14,35,21,4,12,17,19/82,684,3@8"))), trims: 0, toll: false, cover: 0, xs: None } } } }
#[derive(Clone, PartialEq, Debug)] pub struct Stamp { pub agg: Agg, pub tree: Tree }
#[derive(Default, Clone, Debug)] pub struct Ids { pub groups: Vec<Vec<usize>>, pub wl: Vec<usize>, pub wm: usize, pub pl: Vec<usize>, pub pm: usize, pub trim: usize, pub wrap: usize, pub down: usize, pub deep: usize, pub tl: Vec<usize>, pub tm: usize, pub td: usize, pub cl: Vec<usize>, pub cm: usize, pub cw: usize, pub ct: usize, pub u: Vec<usize> }
pub struct Tower { pub r: Registry, pub ids: Ids, pub cfg: Config, pub log: std::sync::Mutex<Vec<(usize, f64)>> }
impl Stamp {
    /// Attach exclusion paths to a level-0 stamp; its parent node then shows d' for it.
    pub fn with_paths(mut self, x: Cleared) -> Stamp { assert!(self.agg.height == 0); self.agg.x = Some(x.into()); self }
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
    pub fn new(groups: Vec<Vec<Circuit>>, p: Profile) -> Tower { Tower::new_x(groups, p, None) }
    /// With qt = Some(c): level-1 nodes over group 0 carry the Cleared check, and the three update classes exist (wide tower only).
    pub fn new_x(groups: Vec<Vec<Circuit>>, p: Profile, qt: Option<usize>) -> Tower { let mut c = Config::of(p); c.xs = qt.map(|q| (q, 17, UClass::wide(q)));
        assert!(!c.toll && c.trims == 0, "toll and trim gadgets are for tests only"); let t = Tower::with(groups, c); assert!(p == Profile::SmallTest || t.r.c.iter().flatten().all(|c| c.sh.bits() >= 132.), "shape below 132 bits"); t }
    pub fn with(groups: Vec<Vec<Circuit>>, cfg: Config) -> Tower { let (mut ids, mut lv, mut nd, mut n) = (Ids::default(), vec![], vec![], 1); let lg = |n: usize| n.next_power_of_two().trailing_zeros() as usize;
        for g in groups { ids.groups.push((n..n + g.len()).collect()); for c in g { lv.push((n, c)); n += 1; } } let (ng, ibl) = (ids.groups.len(), lg(n));
        let (g0, uc) = (ids.groups[0].clone(), cfg.xs.clone().map_or(vec![], |x| x.2)); let u0 = n + ng + 1;
        let mut add = |id: usize, sh: &str, k: usize, ch: &[usize], ib: usize, trims: usize, lv: (u64, u64)| { nd.push((id, Node { sh: shape(sh), k, ch: ch.to_vec(), ib, trims, toll: cfg.toll, lv, x: cfg.xs.as_ref().filter(|_| ch == g0).map(|x| (x.0, x.1)), u: ch.is_empty().then(|| uc[id - u0]) })); id };
        let nw = if cfg.wide.is_some() { ng + 1 + uc.len() } else { 0 }; let tr = (cfg.trims > 0) as usize; let np = ng + 1 + tr + cfg.wide.is_some() as usize; let w: Vec<usize> = (n..n + nw).collect(); let ibw = lg(n + nw); n = 1 << ibw; let p: Vec<usize> = (n..n + np).collect();
        let dn = [n + np]; let ib = lg(n + np + cfg.down.is_some() as usize); n = 1 << ib; let up = 2 * (cfg.cover == 0 && cfg.down.is_some()) as u64; let (m, t) = ((1, 8 + up), n << cfg.deep.is_some() as usize);
        if let Some((sh, k, km)) = &cfg.wide { let mw = if cfg.down.is_some() { (1, 6 + up) } else { m }; for g in 0..ng { ids.wl.push(add(w[g], sh, k[g.min(k.len() - 1)], &ids.groups[g], ibw, 0, mw)); } ids.wm = add(w[ng], sh, *km, &w, ibw, 0, mw); for i in 0..uc.len() { ids.u.push(add(u0 + i, sh, 1, &[], ibw, 0, (1, 1))); } if let Some(d) = &cfg.down { ids.down = add(dn[0], d, 1, &w, ibw, 0, (2, 7 + up)); } ids.wrap = add(p[np - 1], &cfg.pair, 1, if ids.down > 0 { &dn } else { &w }, ib, 0, m); }
        for g in 0..ng { ids.pl.push(add(p[g], &cfg.pair, 2, &ids.groups[g], ib, 0, m)); } ids.pm = add(p[ng], &cfg.pair, 2, &p, ib, 0, m); if tr > 0 { ids.trim = add(p[ng + 1], &cfg.pair, 1, &p, ib, cfg.trims, m); }
        ids.tm = add(t, &cfg.term, 1, &p, ib, 0, (10 + up, 10 + up)); for g in 0..ng { ids.tl.push(add(t + 1 + g, &cfg.term, 1, &ids.groups[g], if nw > 0 { ib } else { ibl }, 0, (10 + up, 10 + up))); }
        if let Some((a, b)) = &cfg.deep { ids.deep = add(n, a, 1, &p, ib, 0, (9 + up, 9 + up)); ids.td = add(t + 1 + ng, b, 1, &[n], ib + 1, 0, (10 + up, 10 + up)); }
        if let (Some((sh, _, km)), true) = (&cfg.wide, cfg.cover > 0) { assert!(ids.down == 0, "covers need a tower without a down shape"); let c = t + 2 + ng; let ic = lg(c + 5); ids.cl.push(add(c, sh, cfg.cover, &(t..t + 1 + ng).collect::<Vec<_>>(), ic, 0, (11, 11)));
            if ids.td > 0 { ids.cl.push(add(c + 1, sh, cfg.cover << (cfg.cover >= 8) as usize, &[ids.td], ic, 0, (11, 11))); } ids.cm = add(c + 2, sh, *km, &ids.cl, ic, 0, (12, 12));
            ids.cw = add(c + 3, &cfg.pair, 1, &[&ids.cl[..], &[c + 2]].concat(), ic, 0, (13, 13)); ids.ct = add(c + 4, &cfg.term, 1, &[c + 3], ic, 0, (14, 14)); }
        Tower { r: registry(lv, nd), ids, cfg, log: Default::default() } }
    /// Level-0 stamp from a leaf proof of the given class (public words: digest, circuit id, 0, 0).
    pub fn leaf(&self, class: usize, d: Dg, proof: Vec<u64>) -> Stamp { Stamp { agg: Agg { proof, stmt: d, acc: vec![], id: 1 + class, height: 0, x: None }, tree: Tree::Leaf(d) } }
    pub fn circuit(&self, class: usize) -> &Circuit { self.r.c[1 + class].as_ref().unwrap() }
    /// One proving step with circuit id over 1..=k children.
    pub fn step(&self, id: usize, ch: &[&Stamp], toll: Option<(Dg, u64)>) -> Option<Stamp> { let nd = &self.r.node.get(id)?.as_ref()?.0; if ch.is_empty() || ch.len() > nd.k || ch.iter().any(|s| !nd.ch.contains(&s.agg.id)) { return None; }
        let mut hi = Hints { height: nd.lv.0.max(1 + ch.iter().map(|s| s.height()).max()?), ..Default::default() }; if hi.height > nd.lv.1 { return None; }
        if ch.iter().all(|s| s.agg.proof.is_empty() && s.tree == Tree::Cut(Z)) { return Some(Stamp { agg: Agg { id, height: hi.height, ..Default::default() }, tree: Tree::Cut(Z) }); } // planning only
        let mut l: Vec<Option<Tree>> = (0..nd.k).map(|i| ch.get(i).map(|s| match &s.agg.x { Some(x) if nd.x.is_some() => Tree::Leaf(x.digest(nd.x.unwrap().0, &s.agg.stmt)), _ => s.tree.clone() })).collect();
        while l.len() > 1 { l = l.chunks(2).map(|p| { hi.join.push(p[1].is_some() as u64); match &p[1] { Some(b) => Some(Tree::node(p[0].clone()?, b.clone())), None => p[0].clone() } }).collect(); }
        let mut tree = l.pop()??; while hi.trims.len() < nd.trims { let Some((t, w)) = tree.trim_one(TRIM_DEPTH) else { break }; tree = t; hi.trims.push(w); }
        if let Some((cm, rate)) = toll { (hi.toll_on, hi.toll) = (1, (cm, rate)); tree = Tree::toll(Toll { cm, rate, level: hi.height }, tree); }
        let t = std::time::Instant::now(); let agg = aggregate(&self.r, id, &(0..nd.k).map(|i| &ch[i.min(ch.len() - 1)].agg).collect::<Vec<_>>(), &hi)?;
        self.log.lock().unwrap().push((id, t.elapsed().as_secs_f64() * 1e3)); (agg.stmt == tree.root()).then_some(Stamp { agg, tree }) }
    /// One wide stamp whose leaves are the H_U of up to class.items() updates; merges like any level-1 wide stamp.
    pub fn update(&self, class: usize, w: &[Upd]) -> Option<Stamp> { let id = *self.ids.u.get(class)?; let u = self.r.node[id].as_ref()?.0.u?; if w.is_empty() || w.len() > u.items() || !w.iter().all(|x| u.takes(x)) { return None; }
        let mut hi = Hints { height: 1, upd: w.to_vec(), ..Default::default() }; let mut l: Vec<Option<Tree>> = (0..u.items().next_power_of_two()).map(|i| w.get(i).map(|x| Tree::Leaf(x.digest(u.c)))).collect();
        while l.len() > 1 { l = l.chunks(2).map(|p| { hi.join.push(p[1].is_some() as u64); match &p[1] { Some(b) => Some(Tree::node(p[0].clone()?, b.clone())), None => p[0].clone() } }).collect(); }
        let t = std::time::Instant::now(); let (tree, agg) = (l.pop()??, aggregate(&self.r, id, &[], &hi)?); self.log.lock().unwrap().push((id, t.elapsed().as_secs_f64() * 1e3)); (agg.stmt == tree.root()).then_some(Stamp { agg, tree }) }
    /// wide geometry to pair geometry
    pub fn wrap(&self, s: &Stamp, toll: Option<(Dg, u64)>) -> Option<Stamp> { if self.ids.down > 0 { self.step(self.ids.wrap, &[&self.step(self.ids.down, &[s], None)?], toll) } else { self.step(self.ids.wrap, &[s], toll) } }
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
    pub fn aggregate_toll(&self, v: Vec<Stamp>, toll: Option<(Dg, u64)>) -> Option<Stamp> { let i = &self.ids; let total = v.len(); if total == 1 && toll.is_none() { return v.into_iter().next(); }
        let (mut w, mut p, mut l) = (vec![], vec![], vec![vec![]; i.groups.len()]);
        for s in v { if let Some(g) = i.pl.iter().position(|id| self.takes(*id, &s)) { l[g].push(s) } else if self.takes(i.wm, &s) { w.push(s) } else if self.takes(i.pm, &s) { p.push(s) } else { return None } }
        let (mut jobs, mut any) = (vec![], !w.is_empty() && p.is_empty()); any |= i.wm > 0 && p.is_empty() && l.iter().any(|l| l.len() >= 4);
        for (g, l) in l.iter().enumerate() { let mut r = &l[..]; while !r.is_empty() { let id = if i.wm > 0 && (any || r.len() >= 4) { i.wl[g] } else { i.pl[g] }; let n = self.k(id).min(r.len()); jobs.push((id, &r[..n])); r = &r[n..]; } }
        if jobs.len() == 1 && jobs[0].1.len() == total { return self.steps(&jobs, toll)?.pop(); }
        for s in self.steps(&jobs, None)? { if self.takes(i.wm, &s) { w.push(s) } else { p.push(s) } }
        if total == 1 { return if p.is_empty() { self.wrap(&w[0], toll) } else { self.step(i.pm, &[&p[0]], toll) }; }
        if p.is_empty() { return self.reduce(i.wm, w, toll)?.pop(); }
        if let Some(s) = self.reduce(i.wm, w, None)?.pop() { p.push(self.wrap(&s, None)?); } self.reduce(i.pm, p, toll)?.pop() }
    /// Load rule from (id, level) alone: these non-terminal stamps still merge into one terminal.
    pub fn mergeable(&self, v: &[(usize, u64)]) -> bool { v.is_empty() || self.aggregate(v.iter().map(|&(id, height)| Stamp { agg: Agg { id, height, ..Default::default() }, tree: Tree::Cut(Z) }).collect()).and_then(|s| self.finalize(&s, false)).is_some() }
    /// One more level that removes up to cfg.trims cuts.
    pub fn trim(&self, s: &Stamp) -> Option<Stamp> { if self.takes(self.ids.wm, s) { self.trim(&self.wrap(s, None)?) } else { self.step(self.ids.trim, &[s], None) } }
    /// Small block form; projectable but not mergeable.
    pub fn finalize(&self, s: &Stamp, deep: bool) -> Option<Stamp> { let i = &self.ids;
        if let Some(g) = i.tl.iter().position(|id| self.takes(*id, s)) { return if deep && i.deep > 0 { self.finalize(&self.step(i.pl[g], &[s], None)?, true) } else { self.step(i.tl[g], &[s], None) }; }
        if self.takes(i.wm, s) { return self.finalize(&self.wrap(s, None)?, deep); }
        if deep && i.deep > 0 { self.step(i.td, &[&self.step(i.deep, &[s], None)?], None) } else { self.step(i.tm, &[s], None) } }
    /// One stamp for a range of blocks: terminals grouped by geometry (order kept inside a group), at most merge-arity groups of cfg.cover.
    pub fn cover_range(&self, v: &[Stamp]) -> Option<Stamp> { let i = &self.ids; let mut jobs = vec![]; let kind = |s: &Stamp| i.cl.iter().copied().find(|id| self.takes(*id, s));
        let mut v = v.to_vec(); v.sort_by_key(|s| kind(s)); for run in v.chunk_by(|a, b| kind(a) == kind(b)) { let id = kind(&run[0])?; for c in run.chunks(self.k(id)) { jobs.push((id, c)); } }
        let mut s = self.steps(&jobs, None)?; if s.len() > 1 { s = self.steps(&[(i.cm, &s)], None)?; } self.step(i.ct, &[&self.step(i.cw, &[s.first()?], None)?], None) }
    /// Cover whose active leaves are the roots of all stamps of the blocks; the non-terminal stamps of each block are merged and finalized first.
    pub fn cover_blocks(&self, blocks: &[Vec<Stamp>]) -> Option<Stamp> { let mut v = vec![];
        for b in blocks { let (t, r): (Vec<_>, Vec<_>) = b.iter().map(|s| Stamp { agg: s.agg.clone(), tree: Tree::Leaf(s.agg.stmt) }).partition(|s| s.height() == 10); v.extend(t); if !r.is_empty() { v.push(self.finalize(&self.aggregate(r)?, true)?); } } self.cover_range(&v) }
    /// roots: the stamp roots in the cover's traversal order; the caller checks that they are all the roots of the range.
    pub fn verify_cover(&self, b: &[u8], roots: &[Dg]) -> bool { need("cover.level", b.get(1) == Some(&14)) && self.verify_bytes(b, roots) }
    /// root of the pruned tree and the length of the map (id, level, tree)
    pub fn map(&self, b: &[u8], active: &[Dg]) -> Option<(Dg, usize)> { let (t, n) = Tree::decode(b.get(2..)?, &mut |i| active.get(i).copied())?; (need("map.active", t.active() == active) && t.canonical()).then(|| (t.root(), 2 + n)) }
    pub fn cuts(&self, b: &[u8]) -> Option<usize> { Tree::count_cuts(b.get(2..)?) }
    /// active: the digests the validator recomputed from bodies, in traversal order.
    pub fn verify(&self, s: &Stamp, active: &[Dg]) -> bool { need("stamp.active", s.active() == active) && need("tree.canonical", s.tree.canonical()) && need("stamp.root", s.tree.root() == s.agg.stmt)
        && need("stamp.leaf.bare", s.height() > 0 || matches!(s.tree, Tree::Leaf(_))) && need("stamp.toll.levels", s.tree.levels_ok(if self.cfg.toll { s.height() } else { 0 })) && verify_agg(&self.r, &s.agg) }
    /// known id and room for a proof, before any tree work
    fn long(&self, b: &[u8]) -> Option<()> { (b.len() >= 8 * proof_len(&self.r.c[*b.first()? as usize].as_ref()?.sh)).then_some(()) }
    /// Number of active leaves an encoded stamp expects.
    pub fn count(&self, b: &[u8]) -> Option<usize> { self.long(b)?; Some(Tree::decode(b.get(2..)?, &mut |i| (i < 1 << 20).then_some(Z))?.0.active().len()) }
    pub fn decode(&self, b: &[u8], active: &[Dg]) -> Option<Stamp> { self.long(b)?; let (tree, n) = Tree::decode(b.get(2..)?, &mut |i| active.get(i).copied())?; let (id, r) = (b[0] as usize, &b[2 + n..]);
        let al = 3 * self.r.node.get(id)?.as_ref().map_or(0, |x| x.1.len()); if !need("stamp.length", r.len() % 8 == 0) || r.len() < 8 * al { return None; } let w = words(r);
        Some(Stamp { agg: Agg { proof: w[al..].to_vec(), stmt: tree.root(), acc: w[..al].to_vec(), id, height: b[1] as u64, x: None }, tree }) }
    pub fn verify_bytes(&self, b: &[u8], active: &[Dg]) -> bool { self.decode(b, active).is_some_and(|s| self.verify(&s, active)) }
}
/// Demo leaf with the load of a transaction: n compressions, about 3 words, 3 products and 0.7 adders each.
pub fn demo(c: &mut Cx, class: u64, n: usize, s: u64) { c.id = class + 1; let mut x = c.digest(&[s, class, 3, 4]);
    for i in 0..n as u64 - 1 { if i % 3 < 2 { x = climb_in(c, &x, &vec![base::step((x[0].v() % 2) as usize, &[[i, s, 1, 2]; 3])], 1); } else { let y = c.hw(app(D_E, i + class), &x); let b = leq(c, &x[0], &y[1]); x = seld(c, &b, &x, &y);
        for _ in 0..4 { bit(c, "demo", 1); } and(c, &x[0], &y[0]); } }
    let d = c.hw(app(D_STMT, 0), &x); for i in 0..4 { c.public(1 + i, &d[i]); } }
/// A shape in the hash mode of this build: the small test shapes are written for the standard mode.
pub fn shape(s: &str) -> Shape { let mut x = Shape::parse(s); if KEYED && x.bin == 1 { x.bin = 0; } x }
pub fn demo_circuit(sh: &str, class: u64) -> (Circuit, Count) { let sh = shape(sh); let mut c = Cx::new(Mode::Setup, &sh); demo(&mut c, class, sh.cap() - sh.zb() - 1, 0); let n = c.n.clone(); (c.finish().1.unwrap(), n) }
pub fn demo_leaf(t: &Tower, class: usize, s: u64) -> Stamp { let ci = t.circuit(class); for r in 0.. { let mut c = Cx::new(Mode::Witness, &ci.sh); demo(&mut c, class as u64, ci.sh.cap() - ci.sh.zb() - 1, s); let w = c.finish().0; let d = w.x[1..5].try_into().unwrap();
    if let Some(p) = prover::prove::prove(ci, &ci.vk, w, &[s, class as u64, r, 77], false) { return t.leaf(class, d, p); } } unreachable!() }
