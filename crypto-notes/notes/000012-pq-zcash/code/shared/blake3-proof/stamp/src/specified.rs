//! The tower as the registry design specifies it (Section 7 there): one table of circuits with their allowed levels,
//! accumulators of one format, and a complete tree over the children of every merge.
use crate::*;
use rayon::prelude::*;

const fn span(a: u32, b: u32) -> u16 { ((1u32 << (b + 1)) - (1 << a)) as u16 }
const MERGE: u16 = span(1, 8);
const COVER: u16 = span(11, 12);

impl Tower {
    /// groups: wallet circuits, one geometry for each group. With cfg.deep the table also has the third wrap, its terminal and their parent.
    pub fn specified(groups: Vec<Vec<Circuit>>, cfg: Config, generation: u64) -> Tower {
        assert!(cfg.trims == 0 && !cfg.toll && generation < 16);
        let mut seen: Vec<Shape> = vec![];
        let mut geometry = |sh: &Shape| {
            let bare = Shape { dom: 0, ..sh.clone() };
            let g = seen.iter().position(|s| *s == bare).unwrap_or_else(|| { seen.push(bare.clone()); seen.len() - 1 });
            assert!(g < 16, "at most 16 geometries");
            Shape { dom: 1 << 12 | generation << 8 | g as u64, ..bare }
        };
        let (mut ids, mut leaves, mut n) = (Ids::default(), vec![], 1);
        for g in groups {
            ids.groups.push((n..n + g.len()).collect());
            for mut c in g { assert!(c.sh.zk, "wallet proofs hide, and merges do not, so they share no geometry"); c.sh = geometry(&c.sh); leaves.push((n, c)); n += 1; }
        }
        let mut next = || { n += 1; n - 1 };
        let (ng, wide) = (ids.groups.len(), cfg.wide.is_some());
        ids.pl = (0..ng).map(|_| next()).collect();
        (ids.pm, ids.tm) = (next(), next());
        if wide { ids.wl = (0..ng).map(|_| next()).collect(); (ids.wm, ids.wp, ids.wrap) = (next(), next(), next()); }
        if cfg.deep.is_some() { (ids.deep, ids.td) = (next(), next()); }
        if wide && cfg.cover > 0 { ids.cl = (0..1 + cfg.deep.is_some() as usize).map(|_| next()).collect(); }
        let small: Vec<usize> = ids.pl.iter().copied().chain([ids.pm]).chain(wide.then_some(ids.wrap)).collect();
        let large: Vec<usize> = ids.wl.iter().copied().chain([ids.wm, ids.wp]).chain(ids.cl.iter().copied()).collect();

        let mut nodes = vec![];
        let mut add = |id: usize, sh: &str, k: usize, ch: &[usize], levels: u16| {
            let lv = (levels.trailing_zeros() as u64, 15 - levels.leading_zeros() as u64);
            nodes.push((id, Node { sh: geometry(&Shape::parse(sh)), k, ch: ch.to_vec(), ib: 8, trims: 0, toll: false, lv, levels, app: None }));
        };
        for g in 0..ng { add(ids.pl[g], &cfg.pair, 2, &ids.groups[g], MERGE); }
        add(ids.pm, &cfg.pair, 2, &small, MERGE);
        add(ids.tm, &cfg.term, 1, &small, 1 << 10 | 1 << 14);
        if let Some((sh, k, km)) = &cfg.wide {
            for g in 0..ng { add(ids.wl[g], sh, k[g.min(k.len() - 1)], &ids.groups[g], MERGE | COVER); }
            add(ids.wm, sh, *km, &large, MERGE | COVER);
            add(ids.wp, sh, *km, &small, MERGE | COVER);
            add(ids.wrap, &cfg.pair, 1, &large, 1 << 9 | 1 << 13 | if cfg.deep.is_some() { MERGE } else { 0 });
            for (id, child) in ids.cl.iter().zip([ids.tm, ids.td]) { add(*id, sh, cfg.cover, &[child], COVER); }
        }
        if let Some((wrap, term)) = &cfg.deep { add(ids.deep, wrap, 1, &small, 1 << 9); add(ids.td, term, 1, &[ids.deep], 1 << 10); }
        Tower { r: registry(leaves, nodes), ids, cfg, log: Default::default() }
    }

    pub(crate) fn fixed(&self) -> bool { self.r.node[self.ids.pm].as_ref().is_some_and(|n| n.0.levels > 0) }

    /// One proving step at the least allowed level from floor on. Levels above 10 are used only on request or over such a level.
    /// Spare places repeat the last child, and the map shows them as cuts.
    pub fn step_from(&self, id: usize, ch: &[&Stamp], floor: u64) -> Option<Stamp> {
        let nd = &self.r.node.get(id)?.as_ref()?.0;
        if ch.is_empty() || ch.len() > nd.k || ch.iter().any(|s| !nd.ch.contains(&s.agg.id)) { return None; }
        let low = floor.max(1 + ch.iter().map(|s| s.height()).max()?);
        let height = (low..if low > 11 || floor > 10 { 15 } else { 11 }).find(|l| nd.allows(*l))?;
        if ch.iter().all(|s| s.agg.proof.is_empty() && s.tree == Tree::Cut(Z)) { // planning only
            return Some(Stamp { agg: Agg { id, height, ..Default::default() }, tree: Tree::Cut(Z) });
        }
        let last = ch[ch.len() - 1];
        let mut row: Vec<Tree> = (0..nd.k).map(|i| ch.get(i).map_or(Tree::Cut(last.agg.stmt), |s| s.tree.clone())).collect();
        while row.len() > 1 { row = row.chunks(2).map(|p| Tree::node(p[0].clone(), p[1].clone())).collect(); }
        let tree = row.pop()?;
        let t = std::time::Instant::now();
        let children: Vec<&Agg> = (0..nd.k).map(|i| &ch.get(i).unwrap_or(&last).agg).collect();
        let agg = aggregate(&self.r, id, &children, &Hints { height, ..Default::default() })?;
        self.log.lock().unwrap().push((id, t.elapsed().as_secs_f64() * 1e3));
        (agg.stmt == tree.root()).then_some(Stamp { agg, tree })
    }

    /// Merges v in runs of the circuit's arity, four steps at a time; in turn while a circuit check is deleted.
    fn runs(&self, id: usize, v: &[Stamp], floor: u64) -> Option<Vec<Stamp>> {
        if v.is_empty() { return Some(vec![]); }
        let f = |c: &[Stamp]| self.step_from(id, &c.iter().collect::<Vec<_>>(), floor);
        let jobs: Vec<&[Stamp]> = v.chunks(self.k(id)).collect();
        if seen().iter().any(|n| !on(n)) { return jobs.into_iter().map(f).collect(); }
        let mut o = vec![];
        for c in jobs.chunks(4) { o.extend(c.par_iter().map(|c| f(c)).collect::<Option<Vec<_>>>()?); }
        Some(o)
    }

    /// Sorts stamps below level 9 into wallet proofs by geometry, small merges and large merges.
    fn sort(&self, v: Vec<Stamp>) -> Option<(Vec<Vec<Stamp>>, Vec<Stamp>, Vec<Stamp>)> {
        let i = &self.ids;
        let (mut wallets, mut small, mut large) = (vec![vec![]; i.groups.len()], vec![], vec![]);
        for s in v {
            if s.height() > 8 { return None; }
            if let Some(g) = i.pl.iter().position(|id| self.takes(*id, &s)) { wallets[g].push(s) }
            else if self.takes(i.pm, &s) { small.push(s) } else if self.takes(i.wm, &s) { large.push(s) } else { return None }
        }
        small.sort_by_key(|s| s.height());
        Some((wallets, small, large))
    }

    /// Turns everything into large merges.
    fn enlarge(&self, wallets: Vec<Vec<Stamp>>, small: Vec<Stamp>, mut large: Vec<Stamp>) -> Option<Vec<Stamp>> {
        for (g, l) in wallets.iter().enumerate() { large.extend(self.runs(self.ids.wl[g], l, 1)?); }
        large.extend(self.runs(self.ids.wp, &small, 1)?);
        Some(large)
    }

    /// Up to three small steps in the small geometry, and otherwise large merges.
    pub(crate) fn merge_all(&self, v: Vec<Stamp>) -> Option<Stamp> {
        let i = &self.ids;
        let (wallets, mut small, large) = self.sort(v)?;
        let n = small.len() + wallets.iter().map(|l| l.len().div_ceil(2)).sum::<usize>();
        let steps = 2 * n - 1 - small.len();
        if large.is_empty() && (i.wm == 0 || steps <= 3) {
            for (g, l) in wallets.iter().enumerate() { small.extend(self.runs(i.pl[g], l, 1)?); }
            return self.reduce(i.pm, small, None)?.pop();
        }
        self.reduce(i.wm, self.enlarge(wallets, small, large)?, None)?.pop()
    }

    /// The level-10 proof: a wrap at level 9 and a terminal wrap, or with deep a further wrap at a merge level.
    pub(crate) fn block_proof(&self, s: &Stamp, deep: bool) -> Option<Stamp> {
        let (i, deep) = (&self.ids, deep && self.ids.deep > 0);
        if s.height() > 8 { return None; }
        let own;
        let s = if let Some(g) = i.pl.iter().position(|id| self.takes(*id, s)) { own = self.step_from(i.pl[g], &[s], 1)?; &own }
            else if self.takes(i.wm, s) { own = self.step_from(i.wrap, &[s], if deep { 1 } else { 9 })?; &own } else { s };
        if deep { self.step_from(i.td, &[&self.step_from(i.deep, &[s], 9)?], 10) } else { self.step_from(i.tm, &[s], 10) }
    }

    /// The level-14 proof over the stamps of a range of blocks (rule C7). Stamps below level 9 are merged as far as levels 1 to 8 allow.
    pub(crate) fn covering(&self, v: Vec<Stamp>) -> Option<Stamp> {
        let i = &self.ids;
        if i.cl.is_empty() { return None; }
        let (blocks, rest): (Vec<_>, Vec<_>) = v.into_iter().partition(|s| s.height() == 10);
        let (wallets, small, large) = self.sort(rest)?;
        let mut low = self.enlarge(wallets, small, large)?;
        for level in 1..8 {
            let (now, later): (Vec<_>, Vec<_>) = low.into_iter().partition(|s| s.height() <= level);
            low = if now.len() > 1 && (now.len() >= self.k(i.wm) || later.is_empty() || level == 7) { self.runs(i.wm, &now, 1)? } else { now };
            low.extend(later);
        }
        let mut top = vec![];
        for id in &i.cl { top.extend(self.runs(*id, &blocks.iter().filter(|s| self.takes(*id, s)).cloned().collect::<Vec<_>>(), 11)?); }
        if top.len() + low.len() > self.k(i.wm) { low = self.runs(i.wm, &low, 11)?; }
        top.extend(low);
        let all = if top.len() > 1 { self.step_from(i.wm, &top.iter().collect::<Vec<_>>(), 12)? } else { top.pop()? };
        self.step_from(i.tm, &[&self.step_from(i.wrap, &[&all], 13)?], 14)
    }
}
