//! Draws of chosen wires, and the masks and veils of accounts.
use super::sweep;
use super::sweep::Drawn;
use super::sweep::Job;
use super::sweep::Logs;
use super::sweep::Table;
use super::sweep::Units;
use crate::draw::draw_among;
use crate::hash;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::lanes;
use crate::long;
use crate::program::Family;
use crate::program::Node;
use crate::program::Op;
use crate::program::Plan;
use crate::program::Region;
use crate::program::Ring;
use crate::program::Unit;
use crate::program::Use;
use crate::program::Wire;
use crate::small::Small;
use crate::store::Data;
use crate::store::Store;

fn job(class: usize, len: usize, (family, own): (Family, bool), table: usize, at: usize) -> Job {
    Job { class, family, table, at, lens: vec![len], step: Units::ONE, own }
}

/// A wire, its first lane and the count of lanes.
pub(crate) type Lanes = (Wire, usize, usize);

/// The region of a drawn wire, and its place there.
pub(crate) fn drawn_at(plan: &Plan, w: Wire) -> Option<(usize, usize)> {
    if let Op::Drawn(r, at) = plan.nodes[w.0].op { Some((r, at)) } else { None }
}

/// Whether this holder has all seeds of a family.
fn owns(family: Family, me: usize) -> bool {
    match family {
        Family::All => false,
        Family::Known(owner, _) => owner == me,
        Family::One(u) => (u >> me) & 1 == 0,
    }
}

/// The lanes of the first word before a run of bits.
fn before(ring: Ring, lane: usize) -> usize {
    if ring == Ring::Bit { lane % 64 } else { 0 }
}

fn place(slots: &[usize], slot: usize) -> usize {
    let mut at = 0;
    while slots[at] != slot {
        at += 1;
    }
    at
}

/// The runs of one stream and name: their jobs and numbers, and a table for each slot.
struct Group {
    jobs: Vec<Job>,
    from: Vec<usize>,
    slots: Vec<usize>,
    tables: Vec<Table>,
}

impl Group {
    fn table(&mut self, keys: &Keys, logs: &Logs, slot: usize) -> usize {
        if !self.slots.contains(&slot) {
            self.slots.push(slot);
            self.tables.push(Table::phi(keys, logs, slot));
        }
        place(&self.slots, slot)
    }

    /// Adds run number i, whose wire stands at this place of a region.
    fn add(
        &mut self,
        keys: &Keys,
        logs: &Logs,
        (region, at): (Region, usize),
        ring: Ring,
        i: usize,
        run: Lanes,
    ) {
        let (e, table, skip) = (keys.terms.small(), self.table(keys, logs, region.slot), before(ring, run.1));
        let at = sweep::class(ring).1 * region.start + at + sweep::row(e, ring, run.1 - skip, false);
        let (len, own) = (sweep::row(e, ring, skip + run.2, false), owns(region.family, keys.me));
        self.jobs.push(job(sweep::class(ring).0, len, (region.family, own), table, at));
        self.from.push(i);
    }

    /// Adds run number i if it waits and reads this stream, and tells whether it is done.
    fn offer(
        &mut self,
        (keys, logs): (&Keys, &Logs),
        plan: &Plan,
        (stream, name): (Use, usize),
        (i, run): (usize, Lanes),
        done: bool,
    ) -> bool {
        let Some((r, at)) = drawn_at(plan, run.0) else { return done };
        let region = plan.regions[r];
        if !done && region.stream == stream && region.name.0 == name {
            self.add(keys, logs, (region, at), plan.nodes[run.0.0].ring, i, run);
            return true;
        }
        done
    }

    fn of(
        (keys, logs): (&Keys, &Logs),
        plan: &Plan,
        stream: (Use, usize),
        wanted: &[Lanes],
        first: usize,
        done: &mut [bool],
    ) -> Group {
        let mut out = Group { jobs: Vec::new(), from: Vec::new(), slots: Vec::new(), tables: Vec::new() };
        for i in first..wanted.len() {
            done[i] = out.offer((keys, logs), plan, stream, (i, wanted[i]), done[i]);
        }
        out
    }

    /// Writes the points of all its runs, and the values that this holder knows.
    fn take(&self, e: Small, plan: &Plan, wanted: &[Lanes], drawn: &[Drawn], out: &mut [(Data, Data)]) {
        for k in 0..self.jobs.len() {
            let (at, own) = (self.from[k], self.jobs[k].own);
            let run = wanted[at];
            let (w, lane, count) = run;
            put(e, &drawn[k], (plan.nodes[w.0].ring, lane, count), own, &mut out[at]);
        }
    }
}

fn put(e: Small, drawn: &Drawn, (ring, lane, count): (Ring, usize, usize), own: bool, to: &mut (Data, Data)) {
    let skip = before(ring, lane);
    to.0 = cut(drawn.take(e, (ring, skip + count, false), 0, Some(Units::ONE)), e.m, skip, count);
    if own {
        to.1 = cut(drawn.take(e, (ring, skip + count, false), 0, None), 1, skip, count);
    }
}

/// What lanes has found, and which runs are done.
struct Found {
    out: Vec<(Data, Data)>,
    done: Vec<bool>,
}

impl Found {
    fn new(count: usize) -> Found {
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push((Data::None, Data::None));
        }
        Found { out, done: vec![false; count] }
    }

    /// The runs from first on that share its stream and name.
    fn group(
        &mut self,
        (keys, logs): (&Keys, &Logs),
        plan: &Plan,
        names: &[Digest],
        wanted: &[Lanes],
        first: usize,
    ) {
        let Some((lead, _)) = drawn_at(plan, wanted[first].0) else { return };
        let (stream, name) = (plan.regions[lead].stream, plan.regions[lead].name.0);
        let group = Group::of((keys, logs), plan, (stream, name), wanted, first, &mut self.done);
        if !group.jobs.is_empty() {
            let drawn =
                sweep::sweep(keys, (&long::prefix(stream), &names[name]), 0, &group.tables, &group.jobs);
            group.take(keys.terms.small(), plan, wanted, &drawn, &mut self.out);
        }
    }

    fn groups(&mut self, keys: &Keys, plan: &Plan, names: &[Digest], wanted: &[Lanes]) {
        let logs = Logs::new(keys.terms.small());
        for first in 0..wanted.len() {
            self.group((keys, &logs), plan, names, wanted, first);
        }
    }
}

/// Runs of lanes (wire, first lane, count) of drawn wires: their points, and their values if this holder has all their
/// seeds. names holds rid for a batch, or the names of the attempts of a run. It gives these lanes alone,
/// though it may expand further blocks, and gives nothing for a wire that is not drawn.
pub fn lanes(
    keys: &Keys,
    plan: &Plan,
    names: &[Digest],
    wanted: &[(Wire, usize, usize)],
) -> Vec<(Data, Data)> {
    ct::wiped!(1 << 16, {
        let mut found = Found::new(wanted.len());
        numbers(keys, plan, names, wanted, &mut found);
        found.groups(keys, plan, names, wanted);
        found.out
    })
}

/// The region and the place of a drawn wire modulo 2^n.
fn number_at(plan: &Plan, w: Wire) -> Option<(Region, usize)> {
    let (r, at) = drawn_at(plan, w)?;
    let region = plan.regions[r];
    if matches!(region.unit, Unit::Number(_)) { Some((region, at)) } else { None }
}

/// The regions and wires of a plan that holds some runs alone, and the numbers of these runs.
struct Narrow {
    regions: Vec<Region>,
    nodes: Vec<Node>,
    from: Vec<usize>,
}

impl Narrow {
    fn add(&mut self, node: &Node, (region, at): (Region, usize), i: usize, (_, lane, count): Lanes) {
        let each = if node.ring.whole() { 256 } else { 1 };
        let (first, block) = (at + each * lane, 16 / region.unit.bytes(1));
        let (start, len) = (region.start + first / block, first % block + each * count);
        self.nodes.push(Node { count, op: Op::Drawn(self.regions.len(), first % block), ..node.clone() });
        self.regions.push(Region { start, len, also: 0, copy: None, ..region });
        self.from.push(i);
    }

    fn of(plan: &Plan, wanted: &[Lanes], done: &mut [bool]) -> Narrow {
        let mut out = Narrow { regions: Vec::new(), nodes: Vec::new(), from: Vec::new() };
        for i in 0..wanted.len() {
            let run = wanted[i];
            if let Some(at) = number_at(plan, run.0) {
                out.add(&plan.nodes[run.0.0], at, i, run);
                done[i] = true;
            }
        }
        out
    }
}

/// So many empty vectors.
pub(crate) fn nothing(count: usize) -> Vec<Data> {
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(Data::None);
    }
    out
}

/// Strikes the regions from k on that share the stream and name of region k.
fn strike(regions: &[Region], k: usize, left: &mut [bool]) {
    let (stream, name) = (regions[k].stream, regions[k].name.0);
    for other in k..left.len() {
        left[other] &= (regions[other].stream, regions[other].name.0) != (stream, name);
    }
}

/// Draws the stream of region k, unless it is drawn.
fn draw_once(keys: &Keys, small: &Plan, names: &[Digest], k: usize, left: &[bool], store: &mut Store) {
    let (stream, name) = (small.regions[k].stream, small.regions[k].name.0);
    if left[k] {
        draw_among(keys, small, stream, (name, 0, left.len()), &names[name], store);
    }
}

fn draw_all(keys: &Keys, small: &Plan, names: &[Digest], from: &[usize], out: &mut [(Data, Data)]) {
    let (points, values, mut left) = (nothing(from.len()), nothing(from.len()), vec![true; from.len()]);
    let mut store = Store { points, values, publics: Vec::new(), handed: Vec::new(), stars: Vec::new() };
    for k in 0..from.len() {
        draw_once(keys, small, names, k, &left, &mut store);
        strike(&small.regions, k, &mut left);
        core::mem::swap(&mut out[from[k]].0, &mut store.points[k]);
    }
}

/// The runs modulo 2^n, by the draws of the engine on a plan that holds these lanes alone.
fn numbers(keys: &Keys, plan: &Plan, names: &[Digest], wanted: &[Lanes], found: &mut Found) {
    let narrow = Narrow::of(plan, wanted, &mut found.done);
    if narrow.from.is_empty() {
        return;
    }
    let mut small = plan.clone();
    (small.regions, small.nodes) = (narrow.regions, narrow.nodes);
    (small.steps, small.publics) = (Vec::new(), Vec::new());
    draw_all(keys, &small, names, &narrow.from, &mut found.out);
}

fn moved(x: &[u64], m: usize, skip: usize, count: usize) -> Vec<u64> {
    let (each, w) = (x.len() / m, count.div_ceil(64));
    let mut out = vec![0; m * w];
    for c in 0..m {
        crate::wire::copy_bits(&mut out[c * w..(c + 1) * w], 0, &x[c * each..(c + 1) * each], skip, count);
    }
    out
}

/// Drops the first lanes of planes of bits.
fn cut(data: Data, m: usize, skip: usize, count: usize) -> Data {
    if skip > 0 && matches!(data, Data::Words(_)) {
        return Data::Words(moved(data.words(), m, skip, count));
    }
    data
}

fn whole(plan: &Plan, wanted: &[Wire]) -> Vec<Lanes> {
    let mut runs = Vec::with_capacity(wanted.len());
    for i in 0..wanted.len() {
        runs.push((wanted[i], 0, plan.count(wanted[i])));
    }
    runs
}

fn set(store: &mut Store, w: Wire, drawn: &mut (Data, Data)) {
    if drawn.0.is_some() {
        core::mem::swap(&mut store.points[w.0], &mut drawn.0);
        core::mem::swap(&mut store.values[w.0], &mut drawn.1);
    }
}

/// Sets the points of these drawn wires, and their values if this holder has all their seeds.
pub fn wires(keys: &Keys, plan: &Plan, names: &[Digest], wanted: &[Wire], store: &mut Store) {
    let mut drawn = lanes(keys, plan, names, &whole(plan, wanted));
    for i in 0..wanted.len() {
        set(store, wanted[i], &mut drawn[i]);
    }
}

/// The first unit of each vector in its class, and the units of each class.
fn placed(e: Small, asks: &[(Ring, usize)]) -> (Vec<usize>, [usize; 5]) {
    let (mut next, mut at) = ([0; 5], Vec::new());
    for i in 0..asks.len() {
        let ask = asks[i];
        let (ring, count) = ask;
        let class = sweep::class(ring).0;
        at.push(next[class]);
        next[class] += sweep::row(e, ring, count, class < 3);
    }
    (at, next)
}

/// A job for each class that has units, and its number.
fn classes(next: &[usize; 5], family: Family) -> (Vec<Job>, [usize; 5]) {
    let (mut jobs, mut number) = (Vec::new(), [0; 5]);
    for class in 0..5 {
        number[class] = jobs.len();
        if next[class] > 0 {
            jobs.push(job(class, next[class], (family, false), 0, sweep::EACH[class] * class * sweep::RANGE));
        }
    }
    (jobs, number)
}

fn vector(e: Small, drawn: &[Drawn], number: &[usize; 5], (ring, count): (Ring, usize), at: usize) -> Data {
    if count == 0 {
        return Data::None;
    }
    let class = sweep::class(ring).0;
    drawn[number[class]].take(e, (ring, count, class < 3), at, Some(Units::ONE))
}

/// Vectors that follow each other in the range of their class, in slot 0. Pieces of bits are elements of E.
fn fresh(keys: &Keys, label: &str, name: &Digest, family: Family, asks: &[(Ring, usize)]) -> Vec<Data> {
    let e = keys.terms.small();
    let (at, next) = placed(e, asks);
    let ((jobs, number), tables) = (classes(&next, family), [Table::phi(keys, &Logs::new(e), 0)]);
    let drawn = sweep::sweep(keys, (&lanes::prefix("KMAC", label), name), 0, &tables, &jobs);
    let mut out = Vec::with_capacity(asks.len());
    for i in 0..asks.len() {
        out.push(vector(e, &drawn, &number, asks[i], at[i]));
    }
    out
}

fn ones(rings: &[Ring]) -> Vec<(Ring, usize)> {
    let mut out = Vec::new();
    for i in 0..rings.len() {
        out.push((rings[i], 1));
    }
    out
}

/// The points of masks over all sets for the account of holder j on a statement.
pub fn masks(keys: &Keys, j: usize, statement: &Digest, asks: &[(Ring, usize)]) -> Vec<Data> {
    ct::wiped!(1 << 16, {
        let name = hash::digest("seed-engine/firm-acct-name", &[&[j as u8], statement]);
        fresh(keys, "seed-engine/firm-acct", &name, Family::All, asks)
    })
}

/// The points of the veil for the account of holder j on a summary, one whole element in each of these rings.
pub fn veil(keys: &Keys, j: usize, summary: &Digest, rings: &[Ring]) -> Vec<Data> {
    ct::wiped!(1 << 16, {
        let name = hash::digest("seed-engine/firm-veil-name", &[&[j as u8], summary]);
        fresh(keys, "seed-engine/firm-veil", &name, Family::Known(keys.me, 1 << j), &ones(rings))
    })
}
