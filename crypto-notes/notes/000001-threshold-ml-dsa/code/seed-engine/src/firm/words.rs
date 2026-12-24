//! Words from seeds.
use super::pads::Class;
use super::sweep;
use super::sweep::Drawn;
use super::sweep::Job;
use super::sweep::Logs;
use super::sweep::Table;
use super::sweep::Units;
use crate::Set;
use crate::hash;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::program::Family;
use crate::program::Ring;
use crate::program::members;
use crate::small::Small;
use crate::store::Data;

/// A vector of words: count elements of E (Bits) or of the Galois ring (Wide), or residues, which are zero on the slots first..first + len.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ask {
    pub class: Class,
    pub count: usize,
    pub slots: (usize, usize),
}

const RINGS: [Ring; 4] = [Ring::Bit, Ring::Residue, Ring::Short, Ring::Z(32)];

/// The name of the stream of words of a round.
pub fn label(name: &Digest, round: usize, view: &Digest) -> Digest {
    hash::digest("seed-engine/firm-word-name", &[name, &(round as u16).to_le_bytes(), view])
}

/// The words of holder of among these senders, as wires read at it: this holder's points, which are the words
/// themselves if of is its own number. It gives those in wanted.
/// Elements of E come as m planes. The senders pass the slots of each ask by 2f or more.
pub fn words(
    keys: &Keys,
    label: &Digest,
    senders: Set,
    asks: &[Ask],
    wanted: &[bool],
    of: usize,
) -> Vec<Data> {
    of_all(keys, label, senders, asks, wanted, 1 << of).swap_remove(0)
}

/// The same for each of some holders, rising, in one pass.
pub fn of_all(
    keys: &Keys,
    label: &Digest,
    senders: Set,
    asks: &[Ask],
    wanted: &[bool],
    provers: Set,
) -> Vec<Vec<Data>> {
    under(keys, label, (senders, senders), asks, wanted, provers)
}

/// The factor of each holder u in the weights of the words of holder of.
fn factors(keys: &Keys, zeros: Set, of: usize) -> Vec<Units> {
    let (e, mut out) = (keys.terms.small(), Vec::new());
    for u in 0..keys.terms.n {
        let mut factor = Units::holder(keys.me).minus(Units::holder(u));
        if (zeros >> u) & 1 == 0 {
            factor = factor.times(e, Units::holder(of).minus(Units::holder(u)).inverse(e));
        }
        out.push(factor);
    }
    out
}

fn tables(keys: &Keys, zeros: Set, all: &[usize]) -> Vec<Table> {
    let (logs, mut out) = (Logs::new(keys.terms.small()), Vec::new());
    for k in 0..all.len() {
        out.push(Table::new(&logs, &factors(keys, zeros, all[k])));
    }
    out
}

/// The lengths of the rows of each class, the first unit of each ask in them, and the classes that are wanted.
struct Rows {
    lens: Vec<Vec<usize>>,
    at: Vec<usize>,
    used: [bool; 4],
}

fn lengthen(lens: &mut [usize], rows: usize, by: usize) {
    for x in 0..rows {
        lens[x] += by;
    }
}

/// Drops the empty rows at the end.
fn trim(lens: &mut Vec<usize>) {
    while lens[lens.len() - 1] == 0 {
        lens.pop();
    }
}

impl Rows {
    fn take(&mut self, e: Small, i: usize, ask: Ask, wanted: bool, rows: usize) {
        let class = ask.class as usize;
        self.at[i] = self.lens[class][0];
        lengthen(&mut self.lens[class], rows, sweep::row(e, RINGS[class], ask.count, true));
        self.used[class] |= wanted && ask.count > 0;
    }

    fn span(&mut self, e: Small, asks: &[Ask], wanted: &[bool], size: usize, span: usize) {
        for i in 0..asks.len() {
            if asks[i].slots.1 == span {
                self.take(e, i, asks[i], wanted[i], size - span);
            }
        }
    }

    /// Asks on fewer slots have more rows, and stand first in each row of their class.
    fn new(e: Small, f: usize, size: usize, asks: &[Ask], wanted: &[bool]) -> Rows {
        let mut out = Rows { lens: vec![vec![0; size - 1]; 4], at: vec![0; asks.len()], used: [false; 4] };
        for span in 1..f + 2 {
            out.span(e, asks, wanted, size, span);
        }
        out
    }

    /// One job for each holder and each class that is wanted, and the number of the first job of each class.
    fn jobs(&mut self, all: &[usize]) -> (Vec<Job>, [usize; 4]) {
        let (mut jobs, mut first) = (Vec::new(), [0; 4]);
        for class in 0..4 {
            first[class] = jobs.len();
            if self.used[class] {
                trim(&mut self.lens[class]);
                jobs_of(class, &self.lens[class], all, &mut jobs);
            }
        }
        (jobs, first)
    }
}

fn jobs_of(class: usize, lens: &[usize], all: &[usize], jobs: &mut Vec<Job>) {
    for table in 0..all.len() {
        let (family, step) = (Family::Known(all[table], 0), Units::holder(all[table]));
        let (at, lens) = (sweep::class(RINGS[class]).1 * class * sweep::RANGE, lens.to_vec());
        jobs.push(Job { class, family, table, at, lens, step, own: false });
    }
}

/// The factor that vanishes on these slots, at the point of holder of.
fn scale(keys: &Keys, of: usize, slots: (usize, usize)) -> Units {
    let (e, mut out) = (keys.terms.small(), Units::ONE);
    for s in slots.0..slots.0 + slots.1 {
        out = out.times(e, Units::holder(of).minus(Units::slot(keys, s)));
    }
    out
}

/// The word for one ask of holder of, whose sums have the number k in their class.
fn word(
    keys: &Keys,
    drawn: &[Drawn],
    first: &[usize; 4],
    (k, of): (usize, usize),
    ask: Ask,
    at: usize,
) -> Data {
    let (class, scale) = (ask.class as usize, scale(keys, of, ask.slots));
    drawn[first[class] + k].take(keys.terms.small(), (RINGS[class], ask.count, true), at, Some(scale))
}

/// The sums of a pass, with what finds the words in them.
struct Swept {
    drawn: Vec<Drawn>,
    first: [usize; 4],
    at: Vec<usize>,
}

impl Swept {
    fn of(&self, keys: &Keys, (k, of): (usize, usize), asks: &[Ask], wanted: &[bool]) -> Vec<Data> {
        let mut out = Vec::with_capacity(asks.len());
        for i in 0..asks.len() {
            if wanted[i] && asks[i].count > 0 {
                out.push(word(keys, &self.drawn, &self.first, (k, of), asks[i], self.at[i]));
            } else {
                out.push(Data::None);
            }
        }
        out
    }

    fn all(&self, keys: &Keys, all: &[usize], asks: &[Ask], wanted: &[bool]) -> Vec<Vec<Data>> {
        let mut out = Vec::with_capacity(all.len());
        for k in 0..all.len() {
            out.push(self.of(keys, (k, all[k]), asks, wanted));
        }
        out
    }
}

/// The same with zeros at the members of U in a set of its own, which only tests choose.
pub fn under(
    keys: &Keys,
    label: &Digest,
    (senders, zeros): (Set, Set),
    asks: &[Ask],
    wanted: &[bool],
    provers: Set,
) -> Vec<Vec<Data>> {
    ct::wiped!(1 << 15, {
        let (e, f, size) = (keys.terms.small(), keys.terms.f, senders.count_ones() as usize);
        let all = members(provers);
        let (tables, mut rows) = (tables(keys, zeros, &all), Rows::new(e, f, size, asks, wanted));
        let (jobs, first) = rows.jobs(&all);
        let prefix = crate::lanes::prefix("KMAC", "seed-engine/firm-word");
        let drawn = sweep::sweep(keys, (&prefix, label), zeros, &tables, &jobs);
        Swept { drawn, first, at: rows.at }.all(keys, &all, asks, wanted)
    })
}
