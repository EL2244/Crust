//! The order in which a builder joins, halves and stores. The same code drives real steps and a count of steps.

use crate::circuits::{own_shape, program};
use crate::gadgets::{Room, S};
use crate::names::*;

/// The most words in a list.
const LIST: usize = CH << DL;

/// Which circuits do the work, and the builder's choices.
#[derive(Clone, Copy, Debug)]
pub struct Plan {
    /// The circuits that join and halve, that store, and that build trees of banks.
    pub split: S,
    pub store: S,
    pub tree: S,
    /// The first levels are planned for a run of stamps at a time. A run fills this share of the room, in percent.
    pub levels: usize,
    pub fill: usize,
    /// Whether two parts may be flattened into one before they are joined with a third and halved.
    pub merge: bool,
}

impl Plan {
    /// The builders' circuits verify one another's proofs.
    pub const DIRECT: Plan = Plan { split: "sp", store: "st", tree: "tr", levels: 7, fill: 88, merge: true };
    /// Circuits of the large shape, each of whose proofs is first imported into the small shape.
    pub const IMPORTED: Plan = Plan { split: "ga", store: "ss", tree: "p", levels: 7, fill: 92, merge: true };

    /// Whether a node of the tree of banks takes one step on four children.
    pub fn in_one_step(&self) -> bool {
        self.tree == "tr" && own_shape()
    }
}

/// The steps of indexing. A part is a set of words with one prefix, from a run of adjacent stamps.
pub trait Worker {
    type Part: Clone;
    fn size(&self, part: &Self::Part) -> usize;
    /// StampsHalve on none, one or two stamps, given by their numbers.
    fn halve_stamps(&mut self, stamps: std::ops::Range<usize>) -> [Self::Part; 2];
    /// StampsFlatten.
    fn flatten_stamps(&mut self, stamps: std::ops::Range<usize>) -> Self::Part;
    fn halve(&mut self, a: &Self::Part, b: Option<&Self::Part>) -> [Self::Part; 2];
    fn flatten(&mut self, a: &Self::Part, b: &Self::Part) -> Self::Part;
    /// Store or JoinStore. False if a cell would overflow.
    fn store(&mut self, a: &Self::Part, b: Option<&Self::Part>) -> bool;
}

struct Rooms {
    split: Room,
    store: Room,
    /// How many parts a Store takes.
    stored: usize,
}

/// Words that two stamps may hold if both halves are to fit in lists.
const TWO_STAMPS: usize = 2 * LIST - 768;

/// Indexes an epoch whose stamps have these sizes.
pub fn index<W: Worker>(w: &mut W, plan: &Plan, stamps: &[usize]) {
    let rooms = Rooms { split: program(plan.split).left, store: program(plan.store).left, stored: program(plan.store).kids };
    let total: usize = stamps.iter().sum();
    if stamps.len() <= 2 && total <= LIST && rooms.store.fits(total, 0) {
        let flat = w.flatten_stamps(0..stamps.len());
        return finish(w, &rooms, vec![flat], true);
    }
    let most = TWO_STAMPS.min((rooms.split.groups - 1) * rooms.split.words());
    let room = most * plan.fill / 100;
    let levels = (1..plan.levels).find(|k| total >> k <= room).unwrap_or(plan.levels);
    let (mut prefixes, mut from) = (vec![vec![]; 1 << levels], 0);
    while from < stamps.len() {
        let (mut to, mut sum) = (from + 1, stamps[from]);
        while to < stamps.len() && (levels > 1 || to < from + 2) && sum + stamps[to] <= (room << (levels - 1)).max(TWO_STAMPS) {
            sum += stamps[to];
            to += 1;
        }
        let cheapest = Cheapest::new(&stamps[from..to], most * 98 / 100, levels, plan.merge);
        for (all, new) in prefixes.iter_mut().zip(cheapest.run(w, &rooms, from, 0, to - from, levels)) {
            all.extend(new);
        }
        from = to;
    }
    for parts in prefixes {
        finish(w, &rooms, parts, true);
    }
}

/// How stamps i..j come to one part for each prefix of k bits.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Way {
    /// Join the parts of i..m and m..j, one bit shorter, and halve. With m = j there is nothing to join.
    Halve(usize),
    /// Flatten the parts of i..m and m..j.
    Merge(usize),
}

/// For a run of stamps, the fewest steps for each i, j and k, and the way.
struct Cheapest {
    n: usize,
    table: Vec<Vec<(usize, Way)>>,
}

impl Cheapest {
    const NEVER: usize = usize::MAX / 4;

    fn new(stamps: &[usize], room: usize, levels: usize, merge: bool) -> Cheapest {
        let n = stamps.len() + 1;
        let sums: Vec<usize> = (0..n).map(|i| stamps[..i].iter().sum()).collect();
        let mut table = vec![vec![(Self::NEVER, Way::Halve(0)); n * n]; levels + 1];
        for k in 1..=levels {
            for (i, j) in (1..n).flat_map(|length| (0..n - length).map(move |i| (i, i + length))) {
                let words = sums[j] - sums[i];
                let cost = |k: usize, a: usize, b: usize| if a == b { 0 } else { table[k][a * n + b].0 };
                let mut best = (Self::NEVER, Way::Halve(j));
                if k == 1 && (j - i == 1 || j - i == 2 && words <= TWO_STAMPS) {
                    best.0 = 1;
                }
                if k > 1 && words >> (k - 1) <= room {
                    let ways = (i + 1..=j).map(|m| (cost(k - 1, i, m) + cost(k - 1, m, j) + (1 << (k - 1)), Way::Halve(m)));
                    best = best.min(ways.min().unwrap());
                }
                if merge && words >> k <= room.min(LIST * 97 / 100) && j - i > 1 {
                    let ways = (i + 1..j).map(|m| (cost(k, i, m) + cost(k, m, j) + (1 << k), Way::Merge(m)));
                    best = best.min(ways.min().unwrap());
                }
                table[k][i * n + j] = best;
            }
        }
        Cheapest { n, table }
    }

    /// The parts of each prefix of k bits. Where no way was found, the run is cut in the middle and the parts stay apart.
    fn run<W: Worker>(&self, w: &mut W, rooms: &Rooms, first: usize, i: usize, j: usize, k: usize) -> Vec<Vec<W::Part>> {
        let (steps, way) = self.table[k][i * self.n + j];
        let found = steps < Self::NEVER;
        let (cut, below) = match way {
            _ if !found => ((i + j) / 2, k),
            Way::Halve(_) if k == 1 => return w.halve_stamps(first + i..first + j).map(|p| vec![p]).into(),
            Way::Halve(m) => (m, k - 1),
            Way::Merge(m) => (m, k),
        };
        let mut prefixes = self.run(w, rooms, first, i, cut, below);
        if cut < j {
            for (all, new) in prefixes.iter_mut().zip(self.run(w, rooms, first, cut, j, below)) {
                all.extend(new);
            }
        }
        if below < k {
            return prefixes.iter().flat_map(|parts| halve_all(w, rooms, parts)).collect();
        }
        let merge = |parts: Vec<W::Part>| match &parts[..] {
            [a, b] if found && rooms.split.always_fits(w.size(a) + w.size(b)) => vec![w.flatten(a, b)],
            _ => parts,
        };
        prefixes.into_iter().map(merge).collect()
    }
}

/// Halves the parts of one prefix, joining neighbours where they fit.
fn halve_all<W: Worker>(w: &mut W, rooms: &Rooms, parts: &[W::Part]) -> [Vec<W::Part>; 2] {
    let (mut sides, mut i) = ([vec![], vec![]], 0);
    while i < parts.len() {
        let next = parts
            .get(i + 1)
            .filter(|b| rooms.split.fits(w.size(&parts[i]), w.size(b)) && w.size(&parts[i]) + w.size(b) <= TWO_STAMPS);
        let [a, b] = w.halve(&parts[i], next);
        i += 1 + next.is_some() as usize;
        sides[0].push(a);
        sides[1].push(b);
    }
    sides
}

/// Takes the parts of one prefix, in the order of the chain, down to banks.
fn finish<W: Worker>(w: &mut W, rooms: &Rooms, mut parts: Vec<W::Part>, may_store: bool) {
    let total: usize = parts.iter().map(|p| w.size(p)).sum();
    let small = total <= LIST && rooms.store.fits(total, 0);
    if may_store && small && (parts.len() == 1 || parts.len() <= 3 && rooms.split.always_fits(total)) {
        while parts.len() > rooms.stored {
            parts = parts.chunks(2).map(|p| if p.len() == 2 { w.flatten(&p[0], &p[1]) } else { p[0].clone() }).collect();
        }
        if !w.store(&parts[0], parts.get(1)) {
            finish(w, rooms, parts, false);
        }
        return;
    }
    for side in halve_all(w, rooms, &parts) {
        finish(w, rooms, side, true);
    }
}

/// Builds the tree over the banks by groups of four, and raises it to a height that LV divides.
/// Gives the root and the levels, lowest first.
pub fn grow<T: Clone>(banks: Vec<T>, node: &mut dyn FnMut(&[T]) -> T, raise: &mut dyn FnMut(&T) -> T) -> (T, Vec<Vec<T>>) {
    let (mut level, mut levels) = (banks, vec![]);
    while levels.is_empty() || level.len() > 1 {
        let last = level.last().unwrap().clone();
        level.resize(level.len().next_multiple_of(4), last);
        let up = level.chunks(4).map(&mut *node).collect();
        levels.push(std::mem::replace(&mut level, up));
    }
    while levels.len() % LV != 0 {
        let up = raise(&level[0]);
        levels.push(vec![level[0].clone(); 4]);
        level = vec![up];
    }
    (level.remove(0), levels)
}
