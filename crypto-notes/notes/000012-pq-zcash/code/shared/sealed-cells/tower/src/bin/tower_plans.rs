//! Dry runs of the planner: the ranks at which it reaches shape D, with no proving. Argument: sealed (default) or standard.
use base::{Dg, Rng};
use tower::{plan::*, trees::*, Kind::*, *};

struct World { l: Layout, have: Vec<Item>, known: Known, txs: Vec<(Dg, Vec<Dg>, Dg)> }
impl World {
    /// n transactions of c cells, in order of arrival
    fn new(l: &Layout, n: usize, c: usize) -> World {
        let mut g = Rng::new(1);
        let txs: Vec<_> = (0..n).map(|_| (g.dg(), (0..c).map(|_| g.dg()).collect::<Vec<_>>(), g.dg())).collect();
        let mut have = vec![];
        for t in &txs { have.extend(t.1.iter().map(|d| Item { id: l.p, rank: 0, root: *d })); have.push(Item { id: l.a, rank: l.a_rank, root: t.2 }); }
        World { l: l.clone(), have, known: Known::default(), txs }
    }
    fn keep(&mut self, p: &Plan) { let s = p.steps.last().unwrap(); self.have.push(Item { id: self.l.id(s.kind), rank: s.rank, root: s.root }); }
    /// first-level steps in order of arrival
    fn arrive(&mut self) {
        let (v, a): (Vec<Dg>, Vec<Dg>) = (self.txs.iter().flat_map(|t| t.1.clone()).collect(), self.txs.iter().map(|t| t.2).collect());
        let paired = 32 * a.len().div_ceil(32);
        let item = |id, rank| move |d: &Dg| Item { id, rank, root: *d };
        let jobs = v[..paired.min(v.len())].chunks(32).zip(a.chunks(32)).chain(v[paired.min(v.len())..].chunks(64).map(|x| (x, &[][..])));
        for (x, y) in jobs.collect::<Vec<_>>() {
            let have: Vec<Item> = x.iter().map(item(self.l.p, 0)).chain(y.iter().map(item(self.l.a, self.l.a_rank))).collect();
            let p = first_level(&self.l, &have, &mut self.known, x, y).unwrap(); self.keep(&p);
        }
    }
    /// releases of the given grade over runs of m transactions
    fn release(&mut self, m: usize, grade: usize) {
        for run in self.txs.clone().chunks(m) {
            let t = Target::sorted(run.to_vec()); self.known.learn(&t);
            self.have.push(Item { id: self.l.id(Rel), rank: self.l.grades[grade - 1], root: t.root() });
        }
    }
    fn run(&mut self, which: usize, goal: Goal) -> String {
        let t = Target::sorted(self.txs.clone());
        match &dry_runs(&self.l, &self.have, &mut self.known, &t, goal)[which] {
            Some(p) => format!("shape D at rank {}, {} steps, about {:.1} s", p.small, p.steps.len(), p.cost() as f64 / 1e3),
            None => "no plan".into(),
        }
    }
}
fn main() {
    let l = if std::env::args().nth(1).as_deref() == Some("standard") { Layout::standard(UNPINNED) } else { Layout::sealed() };
    println!("1,024 cells, single proofs: {}", World::new(&l, 1024, 1).run(2, Goal::Release(1)));
    let mut w = World::new(&l, 1024, 1); w.release(64, 1);
    println!("1,024 cells, sixteen releases of grade 1: {}", w.run(0, Goal::Release(2)));
    for c in [1, 2, 32] {
        let n = (1 << 18) / (c + 1);
        println!("2^18 leaves, c = {c}, sorted single proofs: {}", World::new(&l, n, c).run(2, Goal::Seal));
        let mut w = World::new(&l, n, c); w.arrive();
        println!("2^18 leaves, c = {c}, merged in order of arrival: {}", w.run(1, Goal::Seal));
        let mut w = World::new(&l, n, c); w.release(1024 / c, 2);
        println!("2^18 leaves, c = {c}, releases of grade 2: {}", w.run(0, Goal::Seal));
    }
    // rule C1 at depth d: (2^d - 16) / 2 cells in a block of 75 s, under two seals
    for d in [15, 19] {
        let cells = ((1usize << d) - 16) / 2;
        let (h, cost) = sorted_height(cells / 2, cells / 2);
        println!("depth {d}: {cells} cells, {:.0} payments per second; each of two seals reaches shape D at rank {}, about {:.0} s", cells as f64 / 75., l.inner.0 + h as u64 + 1, cost as f64 / 1e3);
    }
    let cells = 50_000 * 75 / 2;
    println!("50,000 payments per second: {cells} cells under each seal, sorted single proofs reach shape D at rank {}", l.inner.0 + sorted_height(cells, cells).0 as u64 + 1);
    for n in [300_000, 524_288, 600_000, 1_000_000, 1_875_000] {
        let mut w = World::new(&l, n, 1); w.arrive();
        println!("{n} cells merged in order of arrival: {}", w.run(1, Goal::Seal));
    }
    println!("range seal, 1,024 payments: {}", World::new(&l, 1024, 1).run(2, Goal::Seal));
    println!("range seal, 64 blocks of 37 cells in two transactions: {}", { let mut w = World::new(&l, 64, 32); let s = World::new(&l, 64, 5);
        let mut g = Rng::new(2); for mut t in s.txs { t.0 = g.dg(); t.1.iter_mut().for_each(|d| *d = g.dg()); t.2 = g.dg();
            w.have.extend(t.1.iter().map(|d| Item { id: l.p, rank: 0, root: *d })); w.have.push(Item { id: l.a, rank: l.a_rank, root: t.2 }); w.txs.push(t); }
        w.run(2, Goal::Seal) });
}
