//! Tools for an audit of how programs use the engine's random values, apart from the placement's own checks.
//!
//! A walk over a finished program tests three facts. Each opened value is the square or the cube of a source, a value
//! under a mask of its own, a bit on the sources of one candidate, or a sum under such a candidate. The masks can be
//! ordered so that no value under a mask, no factor and no earlier opened value reads that mask. With each mask
//! replaced by the value that it hides, the hidden values of different attempts read different sources, but
//! for those that nonces share: a block for four nonces, or lines for all. Together they give that, for
//! uniform slots, the masked openings are uniform and the signs stay uniform and independent beside them.
use super::*;
use crate::layout::SLOTS;
use crate::mac::Placed;
use crate::testing::World;

/// The mark of a slot that masks nothing, and of an opened value with no mask.
pub const NONE: u32 = u32::MAX;

/// A finished program at one party, with the counts of nodes and of opened values at the start of each round.
pub struct Run {
    /// The programs and the slots.
    pub world: World,
    /// The counts by round.
    pub rounds: Vec<[usize; 2]>,
}

/// Runs the stages until one gives false. The sums of the first round may be changed.
pub fn play<S>(mut world: World, mut stage: S, change: impl Fn(&mut [Fp])) -> Run
where
    S: FnMut(usize, &mut Program) -> bool,
{
    let mut rounds = Vec::new();
    loop {
        rounds.push([world.programs[0].nodes.len(), world.programs[0].count]);
        if !world.programs.iter_mut().enumerate().all(|(i, program)| stage(i, program)) {
            return Run { world, rounds };
        }
        let first = rounds.len() == 1;
        world.open_with(|sums| {
            if first {
                change(sums)
            }
        });
    }
}

/// A walk over the first program of a run.
pub struct Walk<'a> {
    /// The program.
    pub program: &'a Program,
    fresh: usize,
    one: usize,
    node_of: Vec<u32>,
    /// The wire of each opened value with its mask.
    pub opened: Vec<[u32; 2]>,
    /// For each slot the opened value that it masks.
    pub masked: Vec<u32>,
    source: Vec<bool>,
    /// The opened values with no mask that are neither squares nor cubes.
    pub bare: Vec<usize>,
    seen: Vec<u32>,
    epoch: u32,
}

impl<'a> Walk<'a> {
    /// Sorts the opened values by the shape of their formulas.
    pub fn new(run: &'a Run) -> Result<Self, String> {
        let program = &run.world.programs[0];
        let (fresh, one) = (program.layout.fresh().end, program.one().0 as usize);
        let mut node_of = vec![NONE; program.wires];
        for (n, node) in program.nodes.iter().enumerate() {
            node_of[node.out as usize..(node.out + node.len) as usize].fill(n as u32);
        }
        let (masked, source, seen) = (vec![NONE; fresh], vec![false; fresh], vec![0; program.wires]);
        let (opened, bare) = (Vec::new(), Vec::new());
        let mut walk = Self { program, fresh, one, node_of, opened, masked, source, bare, seen, epoch: 0 };
        let wires = program.opening.iter().flat_map(|v| (0..v.len()).map(|i| v.wire(&program.lists, i)));
        for (j, wire) in wires.enumerate() {
            let mask = walk.mask(wire);
            if wire < one {
                let [a, b] = if wire < fresh { [0, 1] } else { walk.factors(wire) };
                ensure(a == b && !walk.source[a], "an opened slot is not the square of a new source")?;
                walk.source[a] = true;
            } else if mask == NONE {
                walk.bare.push(j);
            } else {
                ensure(walk.masked[mask as usize] == NONE, "a mask serves twice")?;
                walk.masked[mask as usize] = j as u32;
            }
            walk.opened.push([wire as u32, mask]);
        }
        // An opened value with no mask that reads one free slot alone must be its cube.
        for j in core::mem::take(&mut walk.bare) {
            match walk.reads(&[walk.opened[j][0]])[..] {
                [a] if !walk.source[a as usize] => {
                    let a = a as usize;
                    ensure(program.values[j] == run.world.slots[a].pow(3), "an opened value is no cube")?;
                    walk.source[a] = true;
                }
                _ => walk.bare.push(j),
            }
        }
        ensure((0..fresh).all(|c| !walk.source[c] || walk.masked[c] == NONE), "a source is a mask")?;
        Ok(walk)
    }

    fn factors(&self, product: usize) -> [usize; 2] {
        let at = product - self.fresh;
        self.program.layout.pair(at / SLOTS).map(|k| SLOTS * k + at % SLOTS)
    }

    /// The inputs of a made wire, each with its factor.
    fn inputs(&self, wire: usize, mut each: impl FnMut(usize, Factor)) {
        let (p, node) = (self.program, self.program.nodes[self.node_of[wire] as usize]);
        let (lane, range) =
            (wire - node.out as usize, node.first as usize..(node.first + node.count) as usize);
        if let Some(outside) = p.outside.iter().find(|x| x.node == self.node_of[wire] as usize) {
            let read = outside.map.reads(lane).unwrap_or_else(|| Vec::from_iter(0..outside.input.len()));
            return read.into_iter().for_each(|i| each(outside.input.wire(&p.lists, i), Factor::ONE));
        }
        match node.kind {
            Kind::Terms => {
                p.terms[range].iter().for_each(|t| each(t.wire.0 as usize, Factor::number(t.factor)))
            }
            Kind::Lanes => p.inputs[range].iter().for_each(|x| each(x.wires.wire(&p.lists, lane), x.factor)),
            Kind::Mapped(map) => {
                let (input, run) = (
                    p.inputs[range.start].wires,
                    if matches!(map, Map::Ntt) { 256 } else { node.len as usize },
                );
                (lane / run * run..lane / run * run + run)
                    .for_each(|i| each(input.wire(&p.lists, i), Factor::ONE));
            }
        }
    }

    /// The count of neighbouring outputs of node n that read the same inputs, and whether a linear map makes them.
    fn run(&self, n: usize) -> (usize, bool) {
        let node = self.program.nodes[n];
        if let Some(outside) = self.program.outside.iter().find(|x| x.node == n) {
            return (if outside.map.reads(0).is_some() { 1 } else { node.len as usize }, true);
        }
        match node.kind {
            Kind::Mapped(Map::Ntt) => (256, true),
            Kind::Mapped(_) => (node.len as usize, true),
            _ => (1, false),
        }
    }

    /// The slot that enters this wire last, once and with a fixed factor of 1 or -1.
    fn mask(&self, wire: usize) -> u32 {
        if wire <= self.one || self.run(self.node_of[wire] as usize).1 {
            return NONE;
        }
        let mut direct = Vec::new();
        self.inputs(wire, |x, factor| direct.push((x, factor)));
        let Some(&(x, factor)) = direct.last() else { return NONE };
        let fixed = matches!((factor.first, factor.second), (Source::Nothing(..), Source::Nothing(..)));
        let unit = factor.scale * factor.scale == Fp::ONE;
        if x < self.fresh
            && fixed
            && unit
            && direct.len() > 1
            && direct.iter().filter(|d| d.0 == x).count() == 1
        {
            x as u32
        } else {
            NONE
        }
    }

    /// Whether an order of the masks exists. A level is the longest chain of opened values that a wire waits for. A
    /// mask waits for the value that it hides, and a node for all values that returned before it was made, but for
    /// those that no step reads.
    pub fn ordered(&self, rounds: &[[usize; 2]], unread: core::ops::Range<usize>) -> bool {
        let p = self.program;
        let (mut level, mut opened) = (vec![0u8; p.wires], vec![0u8; self.opened.len()]);
        for _ in 0..60 {
            let most =
                |end: usize| (0..end).filter(|j| !unread.contains(j)).map(|j| opened[j]).max().unwrap_or(0);
            let floors: Vec<u8> = rounds.iter().map(|r| most(r[1])).collect();
            let floor = |k: usize, x: usize| floors[rounds.partition_point(|r| r[k] <= x).max(1) - 1];
            let of = |level: &[u8], wire: usize, mask: u32| {
                let (n, mut l) = (self.node_of[wire] as usize, 0);
                let lane = wire as u32 - p.nodes[n].out;
                self.inputs(wire, |x, factor| {
                    l = l.max(if x as u32 == mask { 0 } else { level[x] });
                    for source in [factor.first, factor.second] {
                        if let Source::Opened(first, step) = source {
                            l = l.max(opened[(first + step * lane) as usize]);
                        }
                    }
                });
                l.max(floor(0, n))
            };
            for w in self.fresh..self.one {
                let [a, b] = self.factors(w);
                level[w] = level[a].max(level[b]);
            }
            for (n, node) in p.nodes.iter().enumerate() {
                let run = self.run(n).0;
                for w in node.out as usize..(node.out + node.len) as usize {
                    level[w] = if !(w - node.out as usize).is_multiple_of(run) {
                        level[w - 1]
                    } else {
                        of(&level, w, NONE)
                    };
                }
            }
            let next = |(j, &[wire, mask]): (usize, &[u32; 2])| {
                let own = if mask == NONE { level[wire as usize] } else { of(&level, wire as usize, mask) };
                1 + own.max(if wire as usize > self.one { floor(1, j) } else { 0 })
            };
            let next: Vec<u8> = self.opened.iter().enumerate().map(next).collect();
            if next == opened {
                return true;
            }
            opened = next;
            for (j, &[_, mask]) in self.opened.iter().enumerate().filter(|x| x.1[1] != NONE) {
                level[mask as usize] = opened[j];
            }
        }
        false
    }

    /// L5: whether no value that opens in the round of a tie, or before it, reads the mask of the tie, but for the tie
    /// itself.
    pub fn read_later(&self, rounds: &[[usize; 2]]) -> bool {
        let (p, round) = (self.program, |j: usize| rounds.partition_point(|r| r[1] <= j) as u8 + 1);
        let mut level =
            Vec::from_iter(self.masked.iter().map(|&j| if j == NONE { 0 } else { round(j as usize) }));
        level.resize(p.wires, 0);
        let of = |level: &[u8], wire: usize, mask: u32| {
            let mut l = 0;
            self.inputs(wire, |x, _| l = l.max(if x as u32 == mask { 0 } else { level[x] }));
            l
        };
        for w in self.fresh..self.one {
            let [a, b] = self.factors(w);
            level[w] = level[a].max(level[b]);
        }
        for (n, node) in p.nodes.iter().enumerate() {
            let run = self.run(n).0;
            for w in node.out as usize..(node.out + node.len) as usize {
                let first = (w - node.out as usize).is_multiple_of(run);
                level[w] = if first { of(&level, w, NONE) } else { level[w - 1] };
            }
        }
        let first = rounds[0][1];
        self.opened.iter().enumerate().skip(first).all(|(j, &[wire, mask])| {
            (if mask == NONE { level[wire as usize] } else { of(&level, wire as usize, mask) }) < round(j)
        })
    }

    /// The sources and free slots that these wires read, once each mask is replaced by the value that it hides.
    pub fn reads(&mut self, start: &[u32]) -> Vec<u32> {
        self.reads_beside(start, 0..0)
    }

    /// The same, without what is read through these wires alone.
    pub fn reads_beside(&mut self, start: &[u32], cut: core::ops::Range<usize>) -> Vec<u32> {
        self.epoch += 1;
        self.seen[cut].fill(self.epoch);
        let p = self.program;
        let (mut stack, mut found) = (Vec::from_iter(start.iter().map(|&w| w as usize)), Vec::new());
        while let Some(w) = stack.pop() {
            if core::mem::replace(&mut self.seen[w], self.epoch) == self.epoch || w == self.one {
                continue;
            }
            if w < self.fresh && self.masked[w] == NONE {
                found.push(w as u32);
            } else if w >= self.fresh && w < self.one {
                stack.extend(self.factors(w));
            } else {
                let made = if w < self.fresh { self.opened[self.masked[w] as usize][0] as usize } else { w };
                let node = p.nodes[self.node_of[made] as usize];
                let (lane, (run, mapped)) = (made - node.out as usize, self.run(self.node_of[made] as usize));
                if mapped {
                    self.seen[made - lane % run..made - lane % run + run].fill(self.epoch);
                    self.inputs(made, |x, _| stack.push(x));
                } else {
                    let live = |factor: Factor| factor.lane(&p.stored, &p.values, lane) != Fp::ZERO;
                    self.inputs(made, |x, factor| {
                        if x != w && live(factor) {
                            stack.push(x)
                        }
                    });
                }
            }
        }
        found.sort_unstable();
        found
    }

    /// The wires that enter a made wire.
    pub fn direct(&self, wire: u32) -> Vec<u32> {
        let mut direct = Vec::new();
        self.inputs(wire as usize, |x, _| direct.push(x as u32));
        direct
    }

    /// The input wires of each linear map on vectors of this length, in the order made.
    pub fn mapped(&self, len: usize) -> Vec<Vec<u32>> {
        let p = self.program;
        let nodes = p.nodes.iter().filter(|n| n.len as usize == len && matches!(n.kind, Kind::Mapped(_)));
        let wires =
            |n: &Node| (0..len).map(|g| p.inputs[n.first as usize].wires.wire(&p.lists, g) as u32).collect();
        nodes.map(wires).collect()
    }

    /// The input wires and the output wires of map number k among those that the design supplied.
    pub fn outside(&self, k: usize) -> (Vec<u32>, core::ops::Range<usize>) {
        let (p, outside) = (self.program, &self.program.outside[k]);
        let node = p.nodes[outside.node];
        let inputs = (0..outside.input.len()).map(|i| outside.input.wire(&p.lists, i) as u32).collect();
        (inputs, node.out as usize..(node.out + node.len) as usize)
    }

    /// The counts of sources and of other slots in a set.
    pub fn sources(&self, set: &[u32]) -> [usize; 2] {
        let count = set.iter().filter(|&&c| self.source[c as usize]).count();
        [count, set.len() - count]
    }

    /// Each slot of a row serves that row alone, its key is free, and its later keys hide that key.
    pub fn rows(&mut self, sets: &[Placed]) -> Result<(), String> {
        let mut taken = vec![false; self.fresh];
        for (set, r) in sets.iter().flat_map(|set| (0..set.rows()).map(move |r| (set, r))) {
            let mut keys: Vec<_> =
                (0..set.masks()).flat_map(|k| (0..3).map(move |l| (set.key_beside(r, k, l).0, l))).collect();
            keys.sort_unstable();
            keys.dedup();
            for &(key, l) in &keys {
                ensure(self.reads(&[key]) == [set.key(r, l).0], "a key of a row hides another value")?;
            }
            for c in keys.iter().map(|k| k.0).chain((0..set.masks()).map(|k| set.mask(r, k).0)) {
                let used = core::mem::replace(&mut taken[c as usize], true);
                ensure(!used && !self.source[c as usize], "a slot serves two rows")?;
            }
        }
        Ok(())
    }
}

/// Whether each mask of a row hides the value that the row carries, and each bare mask hides nothing. The sets are
/// those of the finished program.
pub fn masks_serve_their_rows(walk: &Walk, sets: &[Placed]) -> bool {
    let masks = |set: &Placed| {
        Vec::from_iter((0..set.rows() * set.masks()).map(|i| (i / set.masks(), i % set.masks())))
    };
    let own = |set: &Placed, (r, k)| walk.masked[set.mask(r, k).0 as usize] as usize == set.carried_at(r, k);
    sets.iter().all(|set| masks(set).into_iter().all(|at| own(set, at)))
}

/// The fault, unless the fact holds.
pub fn ensure(holds: bool, fault: &str) -> Result<(), String> {
    if holds { Ok(()) } else { Err(fault.into()) }
}

/// The count of entries in both rising lists.
pub fn common(a: &[u32], b: &[u32]) -> usize {
    a.iter().filter(|x| b.binary_search(x).is_ok()).count()
}

/// The entries of a that the rising list b lacks.
pub fn without(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().copied().filter(|x| b.binary_search(x).is_err()).collect()
}

/// The opened values and the stored numbers of a program.
pub fn public(program: &Program) -> [&[Fp]; 2] {
    [&program.values, &program.stored]
}
