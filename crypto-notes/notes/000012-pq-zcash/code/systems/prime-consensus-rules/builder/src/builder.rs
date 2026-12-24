//! An honest builder: it indexes closed epochs, packs their trees into a Range and makes Stretches.

use crate::chain::{Chain, Tick};
use crate::names::*;
use crate::prover::{Object, Prover};
use crate::schedule::{self, Plan, Worker};
use crate::steps::{Epoch, Step};

/// A set of words with the object that names it. For a Halves, "side" says which half is meant.
#[derive(Clone)]
pub struct Part {
    pub object: Object,
    pub side: bool,
    pub list: List,
    pub depth: u64,
}

struct Indexer<'a> {
    prover: &'a Prover,
    plan: Plan,
    ticks: Vec<&'a Tick>,
    epoch: u64,
    /// The anchor before the epoch's entry, and the entry.
    entry: (Dg, Dg),
    r0: Dg,
    banks: Vec<(Object, OpenBank)>,
}

/// The two lists into which a bit of the route divides the words.
pub fn divide(r0: &Dg, depth: u64, lists: &[List]) -> [List; 2] {
    let words: Vec<Dg> = lists.iter().flat_map(|l| l.members()).collect();
    [0, 1].map(|b| List::new(words.iter().filter(|x| spell(route(r0, x), depth, 1) == b).copied().collect()))
}

fn merged(lists: &[List]) -> [List; 2] {
    [List::new(lists.iter().flat_map(|l| l.members()).collect()), List::default()]
}

impl Indexer<'_> {
    fn on_stamps(&self, stamps: std::ops::Range<usize>) -> Step {
        let list = |i: usize| self.ticks[stamps.clone()].get(i).map_or(List::default(), |t| t.list.clone());
        let anchor = self.ticks.get(stamps.start).map_or(self.entry.1, |t| t.before);
        Step { anchor, epoch: self.epoch, r0: self.r0, stamps: stamps.len(), left: [list(0), list(1)], ..Default::default() }
    }
    fn on_parts(a: &Part, b: Option<&Part>) -> Step {
        let left = [a.list.clone(), b.map_or(List::default(), |b| b.list.clone())];
        Step { sides: [a.side, b.is_some_and(|b| b.side)], left, ..Default::default() }
    }
    fn halves(object: Object, lists: [List; 2], depth: u64) -> [Part; 2] {
        let [a, b] = lists;
        [(false, a), (true, b)].map(|(side, list)| Part { object: object.clone(), side, list, depth })
    }
}

impl Worker for Indexer<'_> {
    type Part = Part;
    fn size(&self, part: &Part) -> usize {
        part.list.words.len()
    }
    fn halve_stamps(&mut self, stamps: std::ops::Range<usize>) -> [Part; 2] {
        let w = self.on_stamps(stamps);
        let right = divide(&self.r0, 0, &w.left);
        Self::halves(self.prover.step("sr", "StampsHalve", &[], Step { right: right.clone(), ..w }), right, 1)
    }
    fn flatten_stamps(&mut self, stamps: std::ops::Range<usize>) -> Part {
        let w = self.on_stamps(stamps);
        let right = merged(&w.left);
        let list = right[0].clone();
        Part { object: self.prover.step("sr", "StampsFlatten", &[], Step { right, ..w }), side: false, list, depth: 0 }
    }
    fn halve(&mut self, a: &Part, b: Option<&Part>) -> [Part; 2] {
        let w = Self::on_parts(a, b);
        let right = divide(&self.r0, a.depth, &w.left);
        let kids: Vec<&Object> = [Some(a), b].into_iter().flatten().map(|p| &p.object).collect();
        let name = if b.is_some() { "JoinHalve" } else { "Halve" };
        Self::halves(self.prover.step(self.plan.split, name, &kids, Step { right: right.clone(), ..w }), right, a.depth + 1)
    }
    fn flatten(&mut self, a: &Part, b: &Part) -> Part {
        let w = Self::on_parts(a, Some(b));
        let right = merged(&w.left);
        let list = right[0].clone();
        let object = self.prover.step(self.plan.split, "JoinFlatten", &[&a.object, &b.object], Step { right, ..w });
        Part { object, side: false, list, depth: a.depth }
    }
    fn store(&mut self, a: &Part, b: Option<&Part>) -> bool {
        let w = Self::on_parts(a, b);
        let Some(cells) = Cells::sort(&self.r0, a.depth, &merged(&w.left)[0].words) else { return false };
        let kids: Vec<&Object> = [Some(a), b].into_iter().flatten().map(|p| &p.object).collect();
        let name = if b.is_some() { "JoinStore" } else { "Store" };
        let bank = self.prover.step(self.plan.store, name, &kids, Step { anchor: self.entry.0, cells: cells.clone(), ..w });
        self.banks.push((bank.clone(), OpenBank::new(bank.header, cells)));
        true
    }
}

/// The word that stands for a Bank or a Tree under a node.
fn word(o: &Object) -> Dg {
    if o.header[0] == BANK {
        bank_leaf(&o.header)
    } else {
        hw(&o.header, 3)
    }
}

/// A node over four Banks or Trees, in one step or in three.
fn node(prover: &Prover, plan: &Plan, g: &[Object]) -> Object {
    if plan.in_one_step() {
        let (h, root) = (&g[0].header, hx("bt", &[&g.iter().flat_map(word).collect::<Vec<_>>()]));
        let header = hd(TREE, [h[1], 0, 0], [hw(h, 0), hw(h, 1), hw(h, 2), root, Z]);
        let headers: [Hd; 4] = std::array::from_fn(|i| g[i].header);
        return prover.run("t4", &g.iter().collect::<Vec<_>>(), &headers, header, false).expect("node");
    }
    let name = if g[0].header[0] == BANK { "BankPair" } else { "PairJoin" };
    let pair = |i: usize| prover.step(plan.tree, name, &[&g[i], &g[i + 1]], Step::default());
    prover.step(plan.tree, "TreeJoin", &[&pair(0), &pair(2)], Step::default())
}

/// The index of one epoch.
pub struct Index {
    pub banks: Vec<(Object, OpenBank)>,
    pub tree: Object,
    /// The words at each level of the tree, leaves first.
    levels: Vec<Vec<Dg>>,
}

impl Index {
    pub fn build(prover: &Prover, chain: &Chain, plan: Plan, epoch: u64, r0: Dg) -> Index {
        let ticks = chain.ticks_of(epoch);
        let sizes: Vec<usize> = ticks.iter().map(|t| t.list.words.len()).collect();
        let mut w = Indexer { prover, plan, ticks, epoch, entry: chain.entries[epoch as usize], r0, banks: vec![] };
        schedule::index(&mut w, &plan, &sizes);
        let (tree, levels) =
            schedule::grow(w.banks.iter().map(|b| b.0.clone()).collect(), &mut |g| node(prover, &plan, g), &mut |a| {
                prover.step(plan.tree, "Raise", &[a], Step::default())
            });
        Index { banks: w.banks, tree, levels: levels.iter().map(|l| l.iter().map(word).collect()).collect() }
    }
    /// The number of the bank whose prefix the route of x has.
    pub fn bank_of(&self, x: &Dg) -> usize {
        let fits = |h: &Hd| spell(route(&hw(h, 2), x), 0, h[2]) == h[3];
        self.banks.iter().position(|b| fits(&b.1.header)).unwrap()
    }
    /// The descent to bank i, from the top.
    pub fn descent(&self, i: usize) -> Vec<([Dg; 4], usize)> {
        let level = |(h, l): (usize, &Vec<Dg>)| {
            let at = i >> (2 * h);
            (l[at / 4 * 4..at / 4 * 4 + 4].try_into().unwrap(), at % 4)
        };
        self.levels.iter().enumerate().map(level).rev().collect()
    }
    /// The evidence about the word x, but for the path in the Range.
    pub fn evidence(&self, x: &Dg) -> Epoch {
        let i = self.bank_of(x);
        let bank = &self.banks[i].1;
        Epoch {
            tree: self.tree.header,
            up: vec![],
            levels: self.descent(i),
            bank: bank.header,
            cell: bank.cell(bank.place(x)),
            word: *x,
        }
    }
}

/// Joins a run of items in balanced order.
pub fn balanced<T: Clone>(items: &[T], join: &dyn Fn(&T, &T) -> T) -> T {
    if items.len() == 1 {
        return items[0].clone();
    }
    let (a, b) = items.split_at(items.len().div_ceil(2));
    join(&balanced(a, join), &balanced(b, join))
}

/// A Range over objects, with the path of each.
pub fn range(prover: &Prover, leaves: &[&Object]) -> (Object, Vec<Up>) {
    let start = |o: &&Object| {
        let name = match o.header[0] {
            TREE => "RangeStartTree",
            SEG => "RangeStartSeg",
            _ => "RangeStartStretch",
        };
        (prover.small(name, &[o], Step::default()), vec![vec![]])
    };
    balanced(&leaves.iter().map(start).collect::<Vec<_>>(), &|a, b| {
        let extend = |paths: &Vec<Up>, step: (u64, Dg)| paths.iter().map(|p| [&p[..], &[step]].concat()).collect::<Vec<Up>>();
        let paths = [extend(&a.1, (0, hw(&b.0.header, 2))), extend(&b.1, (1, hw(&a.0.header, 2)))].concat();
        (prover.small("RangeJoin", &[&a.0, &b.0], Step::default()), paths)
    })
}

/// A Stretch over a run of ticks, with the opening of its name.
pub fn stretch(prover: &Prover, ticks: &[&Tick]) -> (Object, Set) {
    let start = |t: &&Tick| {
        let w = Step { anchor: t.before, epoch: t.epoch, word: t.list.name(TG), ..Default::default() };
        (prover.small("StretchStart", &[], w), Set::List(List::new(vec![t.after])))
    };
    balanced(&ticks.iter().map(start).collect::<Vec<_>>(), &|a, b| {
        (prover.small("StretchJoin", &[&a.0, &b.0], Step::default()), Set::join(&a.1, &b.1))
    })
}
