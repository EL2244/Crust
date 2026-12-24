//! The planner: which steps turn the objects at hand into an object with a wanted root.
use crate::{apps::*, trees::*, Kind, Kind::*, Layout};
use base::{Dg, Z};
use std::collections::{HashMap, HashSet};

/// What the planner reads of an object.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Item { pub id: usize, pub rank: u64, pub root: Dg }
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Src { Have(usize), Made(usize) }
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Goal { Seal, /** a release of grade 1 or 2 */ Release(usize) }

/// The choices of a step, with the climbs of a Canon step left as values.
#[derive(Clone)]
pub struct Step { pub kind: Kind, pub rank: u64, pub kids: Vec<Src>, pub root: Dg, pub bits: [Vec<u64>; 2], pub values: Vec<Dg>, pub lone: bool }
#[derive(Clone, Default)]
pub struct Plan { pub steps: Vec<Step>, /** the rank at which the plan reaches shape D */ pub small: u64 }
impl Plan {
    pub fn cost(&self) -> u64 { self.steps.iter().map(|s| cost(s.kind)).sum() }
    pub fn count(&self, k: Kind) -> usize { self.steps.iter().filter(|s| s.kind == k).count() }
}
/// Milliseconds on one core, roughly.
pub fn cost(k: Kind) -> u64 { [600, 350, 550, 600, 750, 500, 250, 250, 250, 350, 350, 250][k as usize] }

/// How a Zip step cuts one lane: the piece at each of its eight positions.
type Frontier = [Option<Piece>; 8];
fn frontiers(p: Piece, depth: usize) -> Vec<Vec<Option<Piece>>> {
    if depth == 0 { return vec![vec![Some(p)]]; }
    let none = vec![None; 1 << (depth - 1)];
    let mut out: Vec<_> = frontiers(p, depth - 1).into_iter().map(|l| [l, none.clone()].concat()).collect();
    if p.len > 1 {
        let (a, b) = p.split();
        for l in frontiers(a, depth - 1) { for r in frontiers(b, depth - 1) { out.push([l.clone(), r].concat()); } }
    }
    out
}
#[derive(Clone)]
enum Shape { Base(Kind), Zip([Frontier; 2]) }
/// Cheapest trees of Zip steps over base steps, by the numbers of leaves in the two lanes.
/// A lane of length 0 is one that the parent does not read.
struct Sizes { canon: bool, memo: HashMap<(usize, usize, usize), Option<(u64, Shape)>> }
impl Sizes {
    fn base(&self, v: usize, a: usize) -> Option<Kind> {
        if self.canon { return (v <= 1024 && a <= 1024 || v <= 2048 && a == 0).then_some(Wc); }
        if a == 0 { (v <= 64).then_some(Wp) } else if v.max(a) <= 8 { Some(Ws) } else { (v.max(a) <= 32).then_some(Wx) }
    }
    /// At most h levels of Zip steps.
    fn best(&mut self, v: usize, a: usize, h: usize) -> Option<(u64, Shape)> {
        if let Some(k) = self.base(v, a) { return Some((cost(k), Shape::Base(k))); }
        let room = (if self.canon { 1024usize } else { 32 }) << (3 * h);
        if h == 0 || v > 2 * room || a > room { return None; }
        if let Some(x) = self.memo.get(&(v, a, h)) { return x.clone(); }
        let cuts = |n: usize, most: usize| -> Vec<Frontier> {
            if n == 0 { return vec![[None; 8]]; }
            frontiers(Piece { start: 0, len: n }, 3).into_iter().filter(|f| f.iter().flatten().all(|p| p.len <= most)).map(|f| f.try_into().unwrap()).collect()
        };
        let mut best: Option<(u64, Shape)> = None;
        let len = |p: Option<Piece>| p.map_or(0, |p| p.len);
        for fv in &cuts(v, room / 4) { 'pair: for fa in &cuts(a, room / 8) {
            let mut c = cost(Wm);
            for i in 0..8 { if fv[i].is_some() || fa[i].is_some() {
                let Some(x) = self.best(len(fv[i]), len(fa[i]), h - 1) else { continue 'pair };
                c += x.0;
                if best.as_ref().is_some_and(|b| b.0 <= c) { continue 'pair; }
            } }
            best = Some((c, Shape::Zip([*fv, *fa])));
        } }
        self.memo.insert((v, a, h), best.clone());
        best
    }
    /// The least number of levels, if it is at most h.
    fn within(&mut self, v: usize, a: usize, h: usize) -> Option<usize> { (0..=h).find(|i| self.best(v, a, *i).is_some()) }
}
/// A dry run on counts alone: (levels of Zip steps, cost) for sorted single proofs of v cells and a transactions, at the least height.
pub fn sorted_height(v: usize, a: usize) -> (usize, u64) {
    let mut s = Sizes { canon: false, memo: HashMap::new() };
    (0..).find_map(|h| Some((h, s.best(v, a, h)?.0))).unwrap()
}

type Reach = HashMap<Dg, (usize, Dg)>;
struct Builder<'a> { l: &'a Layout, have: &'a [Item], t: &'a Target, known: &'a mut Known, steps: Vec<Step>, singles: [HashMap<Dg, usize>; 2] }
impl Builder<'_> {
    fn item(&self, s: Src) -> Item { match s { Src::Have(i) => self.have[i], Src::Made(i) => { let x = &self.steps[i]; Item { id: self.l.id(x.kind), rank: x.rank, root: x.root } } } }
    fn push(&mut self, kind: Kind, least: u64, mut kids: Vec<Src>, root: Dg, bits: [Vec<u64>; 2], values: Vec<Dg>, lone: bool) -> Src {
        let rank = kids.iter().map(|k| self.item(*k).rank + 1).max().unwrap().max(least);
        if !matches!(kind, Wx | Ws | Dr) { kids.resize(kind.copies(), kids[0]); } // an idle slot repeats a child
        self.steps.push(Step { kind, rank, kids, root, bits, values, lone });
        Src::Made(self.steps.len() - 1)
    }
    /// A first-level step on single proofs, given by their roots. An empty list is a lane that nobody reads.
    fn first(&mut self, kind: Kind, v: &[Dg], a: &[Dg]) -> Option<Src> {
        let n = kind.copies();
        let pick = |lane: usize, x: &[Dg]| -> Option<Vec<usize>> {
            let mut i: Vec<usize> = x.iter().map(|d| self.singles[lane].get(d).copied()).collect::<Option<_>>()?;
            if i.is_empty() { i.push(*self.singles[lane].values().min()?); }
            i.resize(n, i[0]); Some(i)
        };
        let p = pick(0, v)?;
        let bits = [packing(n, v.len()), packing(n, a.len())];
        let left = self.known.tree(&p.iter().map(|i| self.have[*i].root).collect::<Vec<_>>(), &bits[0]);
        if kind == Wp { let root = self.known.join(&left, &Z); return Some(self.push(kind, self.l.inner.0, p.into_iter().map(Src::Have).collect(), root, bits, vec![], false)); }
        let q = pick(1, a)?;
        let right = self.known.tree(&q.iter().map(|i| au(&self.have[*i].root)).collect::<Vec<_>>(), &bits[1]);
        let root = self.known.join(&left, &right);
        Some(self.push(kind, self.l.inner.0, p.into_iter().zip(q).flat_map(|(x, y)| [Src::Have(x), Src::Have(y)]).collect(), root, bits, vec![], false))
    }
    fn zip(&mut self, kids: &[Option<Src>], used: [Vec<bool>; 2]) -> Option<Src> {
        let kids: Vec<Src> = (0..8).map(|i| kids.get(i).copied().flatten().or(kids[0])).collect::<Option<_>>()?;
        let halves: Vec<(Dg, Dg)> = kids.iter().map(|k| self.known.open(&self.item(*k).root)).collect::<Option<_>>()?;
        let bits = used.map(|u| used_bits(&u));
        let (l, r): (Vec<Dg>, Vec<Dg>) = halves.into_iter().unzip();
        let (l, r) = (self.known.tree(&l, &bits[0]), self.known.tree(&r, &bits[1]));
        let root = self.known.join(&l, &r);
        Some(self.push(Wm, self.l.inner.0, kids, root, bits, vec![], false))
    }
    /// The tree u over the children of a Canon step, and all that lies under it within a climb.
    fn gather(&mut self, kind: Kind, kids: &[Src]) -> Reach {
        let mut roots: Vec<Dg> = kids.iter().map(|k| self.item(*k).root).collect();
        roots.resize(kind.copies(), roots[0]);
        let u = self.known.tree(&roots, &packing(kind.copies(), kids.len()));
        self.known.under(&u, kind.canon().1)
    }
    /// Fill the positions at..at + room with values under u whose tree is the node over p.
    fn place(&self, lane: usize, p: Piece, reach: &Reach, at: usize, room: usize, row: &mut [Option<Dg>]) -> Option<()> {
        let x = self.t.lanes[lane].node(p);
        if reach.contains_key(&x) { row[at] = Some(x); return Some(()); }
        if p.len == 1 || room == 1 { return None; }
        let (a, b) = p.split();
        self.place(lane, a, reach, at, room / 2, row)?; self.place(lane, b, reach, at + room / 2, room / 2, row)
    }
    fn export(&mut self, kind: Kind, kids: &[Src], mut row: Vec<Option<Dg>>, lone: bool) -> Src {
        let any = *row.iter().flatten().next().unwrap();
        row[0].get_or_insert(any);
        let bits = [packing(kind.copies(), kids.len()), used_bits(&row.iter().map(Option::is_some).collect::<Vec<_>>())];
        let values: Vec<Dg> = row.iter().map(|x| x.unwrap_or(any)).collect();
        let t = self.known.tree(&values, &bits[1]);
        let root = if lone { self.known.join(&t, &Z) } else { t };
        self.push(kind, self.l.inner.0, kids.to_vec(), root, bits, values, lone)
    }
    /// One Canon step for a piece of each lane.
    fn canon(&mut self, kind: Kind, kids: &[Src], reach: &Reach, v: Option<Piece>, a: Option<Piece>) -> Option<Src> {
        let n = kind.canon().0;
        let mut row = vec![None; n];
        match a { None => self.place(0, v?, reach, 0, n, &mut row)?,
            Some(a) => { self.place(1, a, reach, n / 2, n / 2, &mut row)?; if let Some(v) = v { self.place(0, v, reach, 0, n / 2, &mut row)?; } } }
        Some(self.export(kind, kids, row, a.is_none()))
    }
    /// Realize the cheapest tree for the pieces; pool holds the children of the Canon steps, or is None for single proofs.
    fn build(&mut self, s: &mut Sizes, v: Option<Piece>, a: Option<Piece>, h: usize, pool: Option<(&[Src], &Reach)>) -> Option<Src> {
        let len = |p: Option<Piece>| p.map_or(0, |p| p.len);
        match s.best(len(v), len(a), h)?.1 {
            Shape::Base(k) => match pool {
                Some((kids, reach)) => self.canon(k, kids, reach, v, a),
                None => { let cut = |x: &[Dg], p: Option<Piece>| p.map_or(vec![], |p| x[p.start..p.start + p.len].to_vec());
                    let (v, a) = (cut(self.t.lanes[0].leaves(), v), cut(&self.t.authority, a)); self.first(k, &v, &a) }
            },
            Shape::Zip(f) => {
                let shift = |q: Option<Piece>, p: Option<Piece>| Some(Piece { start: p?.start + q?.start, len: q?.len });
                let mut kids = vec![];
                for i in 0..8 { kids.push(if f[0][i].is_some() || f[1][i].is_some() { Some(self.build(s, shift(f[0][i], v), shift(f[1][i], a), h - 1, pool)?) } else { None }); }
                self.zip(&kids, f.map(|f| f.iter().map(Option::is_some).collect()))
            }
        }
    }
    fn whole(&self) -> [Option<Piece>; 2] { [0, 1].map(|l| Some(Piece { start: 0, len: self.t.lanes[l].len() }).filter(|p| p.len > 0)) }
    fn tree(&mut self, canon: bool, base: u64, limit: u64, pool: Option<(&[Src], &Reach)>) -> Option<Src> {
        let (mut s, [v, a]) = (Sizes { canon, memo: HashMap::new() }, self.whole());
        let h = s.within(self.t.lanes[0].len(), self.t.lanes[1].len(), limit.checked_sub(base)? as usize)?;
        self.build(&mut s, v, a, h, pool)
    }
    /// An object of shape D with the wanted root, at rank at most limit, from single proofs alone.
    fn singles(&mut self, limit: u64) -> Option<Src> {
        let (v, a) = (self.t.lanes[0].leaves().to_vec(), self.t.authority.clone());
        if v.len() <= 2 && (1..=2).contains(&a.len()) { return self.first(Dr, &v, &a); }
        let w = self.tree(false, self.l.inner.0, limit - 1, None)?;
        Some(self.pass(Dn, self.l.inner.0, w))
    }
    fn pass(&mut self, k: Kind, least: u64, kid: Src) -> Src { let root = self.item(kid).root; self.push(k, least, vec![kid], root, Default::default(), vec![], false) }
    /// The same from merged objects, completed by single proofs.
    fn merged(&mut self, objects: &[usize], limit: u64) -> Option<Src> {
        let (l, want) = (self.l, self.t.root());
        let kind = |b: &Self, i: usize| l.kind(b.have[i].id).unwrap();
        if let Some(&i) = objects.iter().find(|i| self.have[**i].root == want && kind(self, **i) != Rel) {
            return Some(if kind(self, i).small() { Src::Have(i) } else { self.pass(Dn, l.inner.0, Src::Have(i)) });
        }
        // choose objects that bring wanted facts: first those that bring many, then any that brings a fact with no single proof
        let mut missing: HashSet<Dg> = self.t.lanes.iter().flat_map(|x| x.leaves().iter().copied()).collect();
        let single: HashSet<Dg> = self.singles[0].keys().copied().chain(self.singles[1].keys().map(au)).collect();
        let mut facts: Vec<(usize, Vec<Dg>)> = objects.iter().filter(|i| !kind(self, **i).small())
            .map(|&i| (i, self.known.under(&self.have[i].root, 21).into_keys().filter(|d| missing.contains(d)).collect())).collect();
        facts.sort_by_key(|f| std::cmp::Reverse(f.1.len()));
        let (mut wide, mut rels) = (vec![], vec![]);
        for second in [false, true] { for (i, f) in &facts {
            let new = f.iter().filter(|d| missing.contains(*d));
            if if second { new.filter(|d| !single.contains(*d)).count() > 0 } else { new.count() >= 8 } {
                f.iter().for_each(|d| { missing.remove(d); });
                (if kind(self, *i) == Rel { &mut rels } else { &mut wide }).push(Src::Have(*i));
            }
        } }
        if wide.is_empty() && rels.is_empty() { return None; }
        let [v, a] = self.whole();
        if wide.is_empty() && missing.is_empty() {
            if rels.len() <= 4 { let reach = self.gather(Da, &rels); if let Some(d) = self.canon(Da, &rels, &reach, v, a) { return Some(d); } }
            if rels.len() <= 8 { let reach = self.gather(Wa, &rels); if let Some(w) = self.canon(Wa, &rels, &reach, v, a) { return Some(self.pass(Dn, l.inner.0, w)); } }
        }
        // bring everything under at most four wide objects
        rels.sort_by_key(|k| self.item(*k).rank);
        for group in rels.chunks(8) {
            let mut row = vec![None; 2048];
            for (i, k) in group.iter().enumerate() { let (x, y) = self.known.open(&self.item(*k).root)?; (row[128 * i], row[1024 + 128 * i]) = (Some(x), Some(y)); }
            self.gather(Wa, group);
            wide.push(self.export(Wa, group, row, false));
        }
        let rest: Vec<Dg> = self.t.lanes[0].leaves().iter().filter(|d| missing.contains(*d)).copied().collect();
        let auth: Vec<Dg> = self.t.authority.iter().filter(|y| missing.contains(&au(y))).copied().collect();
        let mut rest = &rest[..];
        for a in auth.chunks(32) {
            let (n, kind) = if a.len() <= 8 && (rest.len() <= 8 || rest.len() > 32) { (8, Ws) } else { (32, Wx) };
            let (v, tail) = rest.split_at(n.min(rest.len())); rest = tail;
            wide.push(self.first(kind, v, a)?);
        }
        for v in rest.chunks(64) { wide.push(self.first(Wp, v, &[])?); }
        while wide.len() > 4 {
            wide.sort_by_key(|k| self.item(*k).rank);
            let low = self.item(wide[0]).rank;
            let same = wide.iter().filter(|k| self.item(**k).rank == low).count();
            let (mut at, mut left, mut made) = (0, wide.len(), vec![]);
            // whole groups of the lowest rank, or one group that reaches above it
            while left > 4 && (at == 0 || same - at.min(same) >= 8) {
                let n = 8.min(left - 3).min(wide.len() - at);
                let used = (0..8).map(|i| i < n).collect::<Vec<_>>();
                made.push(self.zip(&wide[at..at + n].iter().copied().map(Some).collect::<Vec<_>>(), [used.clone(), used])?);
                (at, left) = (at + n, left + 1 - n);
            }
            wide.drain(..at); wide.extend(made);
        }
        let reach = self.gather(Wc, &wide);
        let base = 1 + wide.iter().map(|k| self.item(*k).rank).max()?;
        let w = match self.canon(Wc, &wide, &reach, v, a) { Some(w) => w, None => self.tree(true, base, limit - 1, Some((&wide, &reach)))? };
        Some(self.pass(Dn, l.inner.0, w))
    }
}

/// The three dry runs: on all objects, on all but the releases, and on single proofs. The caller has put the openings of all objects into known.
pub fn dry_runs(l: &Layout, have: &[Item], known: &mut Known, t: &Target, goal: Goal) -> [Option<Plan>; 3] {
    let (last, rank) = match goal { Goal::Seal => (Top, l.top()), Goal::Release(g) => (Rel, l.grades[g - 1]) };
    if t.lanes[0].len() == 0 || last == Rel && t.lanes.iter().any(|x| x.len() > LANE) { return [None, None, None]; }
    known.learn(t);
    let (mut least, mut objects, mut singles) = (HashMap::new(), vec![], [HashMap::new(), HashMap::new()]);
    // of objects with one id and root, the one of least rank stays
    for (i, x) in have.iter().enumerate() { let e = least.entry((x.id, x.root)).or_insert(i); if x.rank < have[*e].rank { *e = i; } }
    for (i, x) in have.iter().enumerate() {
        if least[&(x.id, x.root)] != i { continue; }
        match l.kind(x.id) {
            None if x.id == l.p && x.rank == 0 => { singles[0].insert(x.root, i); }
            None if x.id == l.a && x.rank == l.a_rank => { singles[1].insert(x.root, i); }
            None | Some(Top | Seal) => (),
            Some(k) => if x.rank + 1 + !k.small() as u64 <= rank { objects.push(i); }
        }
    }
    let inner: Vec<usize> = objects.iter().copied().filter(|i| l.kind(have[*i].id) != Some(Rel)).collect();
    [Some(&objects), Some(&inner), None].map(|from| {
        let mut b = Builder { l, have, t, known: &mut *known, steps: vec![], singles: singles.clone() };
        let d = match from { Some(o) => b.merged(o, rank - 1)?, None => b.singles(rank - 1)? };
        let small = b.item(d).rank;
        if small >= rank { return None; }
        assert_eq!(b.item(d).root, t.root());
        let hidden = b.pass(last, rank, d);
        if goal == Goal::Seal { b.pass(Seal, l.seal(), hidden); }
        Some(Plan { steps: b.steps, small })
    })
}
/// The cheapest plan that fits.
pub fn plan(l: &Layout, have: &[Item], known: &mut Known, t: &Target, goal: Goal) -> Option<Plan> {
    dry_runs(l, have, known, t, goal).into_iter().flatten().min_by_key(Plan::cost)
}

/// The witness of a step, given its children's roots.
pub fn choices(s: &Step, roots: &[Dg], known: &Known) -> Choices {
    let mut w = Choices { bits: s.bits.clone(), lone: s.lone as u64, ..Default::default() };
    match s.kind {
        Wm | Wx | Ws => w.halves = roots.iter().filter_map(|r| known.open(r)).collect(),
        Wc | Wa | Da => {
            let length = s.kind.canon().1;
            let u = Known::default().tree(roots, &s.bits[0]);
            let reach = known.under(&u, length);
            w.climbs = s.values.iter().map(|v| {
                let (mut path, mut x) = (vec![], *v);
                while x != u { let up = reach[&x].1; let (l, r) = known.open(&up).unwrap(); path.push(if l == x { (0, r) } else { (1, l) }); x = up; }
                let stop = (0..=length).map(|i| (i == path.len()) as u64).collect();
                Climb { value: *v, path, stop, raw: None }
            }).collect();
        }
        _ => (),
    }
    w
}

/// A single first-level step on the given wallet proofs.
pub fn first_level(l: &Layout, have: &[Item], known: &mut Known, values: &[Dg], authority: &[Dg]) -> Option<Plan> {
    let find = |id| have.iter().enumerate().filter(|x| x.1.id == id).map(|(i, x)| (x.root, i)).collect();
    let none = Target::new(vec![], vec![]);
    let kind = Sizes { canon: false, memo: HashMap::new() }.base(values.len(), authority.len())?;
    let mut b = Builder { l, have, t: &none, known, steps: vec![], singles: [find(l.p), find(l.a)] };
    b.first(kind, values, authority)?;
    Some(Plan { steps: b.steps, small: 0 })
}
