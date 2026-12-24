//! Validator state, the nullifier rules, and the holder store.
use crate::trie::*; use base::*; use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
/// anchors: grid | h, t - g <= h <= t - lag. deep: for n = ns[0], ns[1].
#[derive(Clone, Debug, PartialEq)] pub struct Par { pub c: usize, pub grid: u64, pub g: u64, pub lag: u64, pub deep: [u64; 2], pub ns: [usize; 2], pub cap: usize, /** items are refused below this height (u64::MAX: no pruning) */ pub prune_from: u64, /** least anchor (height of the last change of c) */ pub hmin: u64 }
impl Par { /** full-size constants, pruning off; item cap from the cell cap 9,833 of the keyed-data mode */ pub fn full(c: usize) -> Par { assert!(c <= 10); Par { c, grid: 8, g: 64, lag: 11, deep: [128, 192], ns: [256, 16], cap: 9833usize.div_ceil(64) + 1024, prune_from: u64::MAX, hmin: 0 } } }
/// kept: replaced (root, F, last grid height after which it was current), oldest first. win holds Log[base..] with the heights at which each key was recorded.
#[derive(Clone, Debug, PartialEq)] pub struct Shard { pub f: u64, pub root: Dg, pub kept: VecDeque<(Dg, u64, u64)>, pub base: u64, pub win: VecDeque<(Dg, u64)> }
/// e: None = map kind cell, Some(bits) = cleared cell.
#[derive(Clone, Debug, Default)] pub struct Cell { pub d: Dg, pub h: u64, pub nf: [Dg; 2], pub e: Option<[bool; 2]>, pub raw: [Option<QPath>; 2] }
#[derive(Clone, Debug, PartialEq)] pub struct Item { pub s: u32, pub n: usize, pub rt2: Dg }
/// deepen: openings of all non-empty roots at a height where c is raised, applied first.
#[derive(Clone, Debug, Default)] pub struct Block { pub deepen: Option<BTreeMap<u32, Open>>, pub cells: Vec<Cell>, pub items: Vec<Item> }
#[derive(Clone, Debug, PartialEq)] enum Undo { File(u32), Item(u32, Dg, u64, bool), Drop(u32, (Dg, u64, u64)), Prune(u32, Vec<(Dg, u64)>), All(Par, BTreeMap<u32, Shard>, VecDeque<(u64, u32)>) }
#[derive(Clone)] pub struct State { pub p: Par, /** height of the next block */ pub t: u64, pub sh: BTreeMap<u32, Shard>, pub set: HashSet<Dg>, exp: VecDeque<(u64, u32)>, undo: VecDeque<Vec<Undo>>, cur: Vec<Undo>, pub tw: Tw }
impl State { pub fn new(p: Par, t: u64) -> State { State { p, t, sh: BTreeMap::new(), set: HashSet::new(), exp: VecDeque::new(), undo: VecDeque::new(), cur: vec![], tw: Tw::new() } }
    fn at(&mut self, s: u32) -> &mut Shard { let z = self.tw.z; self.sh.entry(s).or_insert_with(|| Shard { f: 0, root: z, kept: VecDeque::new(), base: 0, win: VecDeque::new() }) }
    /// The anchor rule as seen by the backend.
    pub fn anchor_ok(&self, h: u64) -> bool { let p = &self.p; h <= self.t && need("x.anchor.grid", h % p.grid == 0) && need("x.anchor.old", h + p.g >= self.t) && need("x.anchor.new", h + p.lag <= self.t) && need("x.anchor.min", h >= p.hmin) }
    /// The root of nf's shard after block h.
    pub fn root_at(&self, nf: &Dg, h: u64) -> Dg { self.sh.get(&shard(nf, self.p.c)).map_or(self.tw.z, |s| s.kept.iter().find(|k| k.2 >= h).map_or(s.root, |k| k.0)) }
    /// Freshness: nf is nonzero and not in the window.
    pub fn fresh(&self, nf: &Dg) -> bool { need("x.file.nonzero", *nf != Z) && need("fresh.window", !self.set.contains(nf)) }
    pub fn file(&mut self, nf: &Dg) { let (s, t) = (shard(nf, self.p.c), self.t); self.at(s).win.push_back((*nf, t)); self.set.insert(*nf); self.cur.push(Undo::File(s)); }
    /// The digest that must be active for the cell.
    pub fn clear(&self, x: &Cell) -> Option<Dg> { if !self.anchor_ok(x.h) { return None; } let mut r = [Z; 2];
        for j in 0..2 { let (rt, e) = (self.root_at(&x.nf[j], x.h), x.e.is_some_and(|e| e[j])); if e && on("clear.tie") { r[j] = rt; } let done = e || rt == self.tw.z;
            match &x.raw[j] { None => need("clear.evidence", done), Some(p) => need("x.stamps.raw.needed", !done) && need("clear.raw", self.tw.x(self.p.c, &rt, &x.nf[j], p)) }.then_some(())?; }
        Some(if x.e.is_some() && on("clear.kind") { hcl(self.p.c, &x.d, &x.nf, &r) } else { x.d }) }
    /// The n keys an item would take.
    pub fn group(&self, s: u32, n: usize) -> Option<Vec<Dg>> { let (h, p) = (self.sh.get(&s)?, &self.p); let o = (h.f - h.base) as usize; h.win.get(o + n.checked_sub(1)?)?;
        (need("item.size", p.ns.contains(&n)) && need("item.deep", h.win.get(o + p.ns[0] - 1).is_some_and(|k| k.1 + p.deep[(n != p.ns[0]) as usize] <= self.t))).then(|| h.win.range(o..o + n).map(|x| x.0).collect()) }
    fn item(&mut self, x: &Item) -> Option<Dg> { need("item.nonzero", x.rt2 != Z).then_some(())?; let k = self.group(x.s, x.n)?; let (g, c, hm) = ((self.t.max(1) - 1) / self.p.grid * self.p.grid, self.p.c, self.p.hmin); let h = self.at(x.s); let d = hu(&h.root, &x.rt2, &kd(&k), x.n, c);
        let first = g >= hm && h.kept.back().map_or(true, |k| k.2 < g); let u = Undo::Item(x.s, h.root, h.f, first); if first { h.kept.push_back((h.root, h.f, g)); } if on("item.set") { h.root = x.rt2; } h.f += x.n as u64; let (f, e) = (h.f, h.kept.is_empty());
        if first { self.exp.push_back((g, x.s)); } self.cur.push(u); if e || !on("st.window") { self.prune(x.s, f); } Some(d) }
    /// Digests of items that must be active.
    pub fn items(&mut self, v: &[Item]) -> Option<Vec<Dg>> { (need("item.enabled", v.is_empty() || self.t >= self.p.prune_from) && need("item.cap", v.len() <= self.p.cap)).then_some(())?; v.iter().map(|x| self.item(x)).collect() }
    /// Closes the block: keeps the last g / grid grid heights.
    pub fn end(&mut self) { let p = &self.p; let low = (self.t / p.grid * p.grid + p.grid * (1 + !on("st.keep") as u64)).saturating_sub(p.g);
        while let Some(&(u, s)) = self.exp.front() { if u >= low { break; } self.exp.pop_front(); let h = self.at(s); let k = h.kept.pop_front().unwrap(); let to = h.kept.front().map_or(h.f, |k| k.1); self.cur.push(Undo::Drop(s, k)); self.prune(s, to); }
        self.undo.push_back(std::mem::take(&mut self.cur)); self.t += 1; }
    /// Drops a half-applied block.
    pub fn abort(&mut self) { let u = std::mem::take(&mut self.cur); self.back(u, true); }
    fn prune(&mut self, s: u32, to: u64) { let h = self.at(s); if to <= h.base { return; } let v: Vec<_> = h.win.drain(..(to - h.base) as usize).collect(); h.base = to; for k in &v { self.set.remove(&k.0); } self.cur.push(Undo::Prune(s, v)); }
    pub fn deepen(&mut self, o: &BTreeMap<u32, Open>) -> Option<()> { let (c, tw) = (self.p.c, self.tw); need("c.grid", self.t % self.p.grid == 0).then_some(())?; let mut new = BTreeMap::new();
        for (s, h) in &self.sh { let e = Open::Leaf([Z; 3]); let ch: [Dg; 8] = match o.get(s).unwrap_or(&e) { Open::Node(ch) => need("c.open", tw.node(c, ch) == h.root).then_some(*ch)?,
                Open::Leaf(k) => { need("c.open", tw.leaf(k) == h.root).then_some(())?; let k: Vec<Dg> = k.iter().copied().filter(|k| *k != Z).collect(); std::array::from_fn(|j| tw.leaf(&pad3(&sub(&k, c, j)))) } };
            for j in 0..8 { let win: VecDeque<_> = h.win.range(if on("c.trim") { (h.f - h.base) as usize } else { 0 }..).copied().filter(|k| digit(&k.0, c) == j).collect();
                if ch[j] != tw.z || !win.is_empty() { new.insert(8 * s + j as u32, Shard { f: 0, root: ch[j], kept: VecDeque::new(), base: 0, win }); } } }
        let old = std::mem::replace(&mut self.sh, new); self.cur.push(Undo::All(self.p.clone(), old, std::mem::take(&mut self.exp))); self.p.c += 1; self.p.hmin = self.t; self.index(); Some(()) }
    fn index(&mut self) { self.set = self.sh.values().flat_map(|h| h.win.iter().map(|k| k.0)).collect(); }
    fn run(&mut self, b: &Block, active: &mut dyn FnMut(&Dg) -> bool) -> Option<()> { if let Some(o) = &b.deepen { self.deepen(o)?; }
        for x in &b.cells { let d = self.clear(x)?; need("x.stamps.active", active(&d)).then_some(())?; for n in &x.nf { self.fresh(n).then_some(())?; self.file(n); } }
        let d = self.items(&b.items)?; need("item.active", d.iter().all(active)).then_some(()) }
    /// Applies a block or leaves the state unchanged. active(d): d is an active leaf of a verified stamp.
    pub fn apply(&mut self, b: &Block, active: &mut dyn FnMut(&Dg) -> bool) -> Option<()> { let r = self.run(b, active); if r.is_some() { self.end() } else { self.abort() } r }
    fn back(&mut self, u: Vec<Undo>, all: bool) { for x in u.into_iter().rev() { match x { Undo::File(s) => { let z = self.tw.z; let h = self.at(s); let k = h.win.pop_back(); let e = h.win.is_empty() && h.root == z && h.f == 0; if let Some(k) = k { self.set.remove(&k.0); } if e { self.sh.remove(&s); } }
        Undo::Item(s, r, f, first) => { let k = all || on("undo.root"); let h = self.at(s); if k { h.root = r; } h.f = f; if first { h.kept.pop_back(); self.exp.pop_back(); } } Undo::Drop(s, k) => { self.at(s).kept.push_front(k); self.exp.push_front((k.2, s)); }
        Undo::Prune(s, v) => { if all || on("undo.window") { self.set.extend(v.iter().map(|k| k.0)); } let h = self.at(s); h.base -= v.len() as u64; for k in v.into_iter().rev() { h.win.push_front(k); } }
        Undo::All(c, s, e) => { (self.p, self.sh, self.exp) = (c, s, e); self.index(); } } } }
    /// Undoes the last block; false past the kept undo log.
    pub fn rewind(&mut self) -> bool { let Some(u) = self.undo.pop_back() else { return false }; self.back(u, false); self.t -= 1; true }
    pub fn forget(&mut self, depth: usize) { while self.undo.len() > depth { self.undo.pop_front(); } }
    /// Digest of the whole state (linear; for tests and joining).
    pub fn digest(&self) -> Dg { let mut w = vec![self.p.c as u64, self.p.hmin]; for (s, h) in &self.sh { w.extend([*s as u64, h.f, h.base, h.kept.len() as u64, h.win.len() as u64]); w.extend(h.root); for k in &h.kept { w.extend(k.0); w.extend([k.1, k.2]); } for k in &h.win { w.extend(k.0); w.push(k.1); } } b2("pq.xb", &bytes(&w)) } }
/// Keyless index: trie versions by root. Facts are context-free, so it needs no rewind; old versions are dropped by retain.
pub struct Holder { pub tw: Tw, pub v: HashMap<(usize, u32, Dg), Trie> }
impl Holder { pub fn new() -> Holder { Holder { tw: Tw::new(), v: HashMap::new() } }
    pub fn trie(&self, c: usize, s: u32, rt: &Dg) -> Option<Trie> { if *rt == self.tw.z { Some(Trie::of(&self.tw, c, &[])) } else { self.v.get(&(c, s, *rt)).cloned() } }
    /// Evidence under the root after block h: exclusion path, or membership path if nf is in the trie.
    pub fn path(&self, st: &State, nf: &Dg, h: u64) -> Option<(Dg, QPath)> { let rt = st.root_at(nf, h); Some((rt, self.trie(st.p.c, shard(nf, st.p.c), &rt)?.path(nf))) }
    /// The next item of a shard with its witness; the new version is stored.
    pub fn update(&mut self, st: &State, s: u32, n: usize) -> Option<(Item, Upd)> { let k = st.group(s, n)?; let mut t = self.trie(st.p.c, s, &st.sh[&s].root)?; let u = Upd::make(&self.tw, &mut t, &k)?; self.v.insert((st.p.c, s, t.root), t); Some((Item { s, n, rt2: u.rt2 }, u)) }
    /// Rebuild one shard from its log prefix (from any archive); checked against the root.
    pub fn load(&mut self, c: usize, s: u32, rt: &Dg, log: &[Dg]) -> bool { if log.iter().any(|k| *k == Z || shard(k, c) != s) || log.iter().collect::<HashSet<_>>().len() < log.len() { return false; } let t = Trie::of(&self.tw, c, log); t.root == *rt && { self.v.insert((c, s, *rt), t); true } }
    /// Openings for raising c; the child tries are stored.
    pub fn split(&mut self, c: usize, roots: &[(u32, Dg)]) -> Option<BTreeMap<u32, Open>> { let mut o = BTreeMap::new(); for (s, r) in roots { let t = self.trie(c, *s, r)?; o.insert(*s, t.open());
        for j in 0..8 { let x = match &t.top { Nd::In(a) => Trie { c: c + 1, top: a.ch[j].clone(), root: a.h[j] }, Nd::Leaf(a) => Trie::of(&self.tw, c + 1, &sub(&a.iter().copied().filter(|k| *k != Z).collect::<Vec<_>>(), c, j)), Nd::Empty => continue }; self.v.insert((c + 1, 8 * s + j as u32, x.root), x); } } Some(o) } }
