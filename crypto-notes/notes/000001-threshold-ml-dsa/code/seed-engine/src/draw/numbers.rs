//! Regions of numbers modulo 2^n and of residues modulo P. A region and its copies in other slots read each stream once.
use super::Part;
use super::kernels;
use super::kernels::BLOCK;
use super::kernels::Cell;
use super::kernels::GROUP;
use super::kernels::Number;
use super::kernels::SIDE;
use super::kernels::Total;
use super::of_primes;
use super::parts;
use super::run_end;
use super::short::table_q;
use super::spread;
use crate::Set;
use crate::ext::Sink;
use crate::fq;
use crate::gr;
use crate::gr::Element;
use crate::keys::Keys;
use crate::keys::MOST_SEEDS;
use crate::lam::Lam;
use crate::lanes;
use crate::lifts;
use crate::long;
use crate::long::Kappa;
use crate::long::Reader;
use crate::prime;
use crate::program::Plan;
use crate::program::Region;
use crate::program::Ring;
use crate::program::Unit;
use crate::small::Small;
use crate::store::Data;
use crate::store::Store;
use mldsa::ring;
use zeroize::Zeroize;

/// The sets whose products under 2^113 are added before a reduction.
const SPAN: usize = if cfg!(test) { 2 * GROUP } else { 1 << 14 };
/// The most such products that fit beside a residue.
pub const FIT: u128 = u128::MAX / (prime::ROOM as u128 * prime::P as u128) - 1;
const _: () = assert!(SPAN.is_multiple_of(GROUP) && SPAN as u128 <= FIT);
// The halves of add_up take the terms of all seeds with no reduction.
const _: () = assert!(MOST_SEEDS as u64 <= u64::MAX / ((prime::P >> 24) << 17));

/// The products in the Galois ring over all subsets of the factors.
fn table_ring(e: Small, factors: &[Element]) -> Vec<Element> {
    let mut out = vec![gr::ONE; 1 << factors.len()];
    for set in 1..out.len() {
        out[set] = gr::mul(e, &out[set & (set - 1)], &factors[set.trailing_zeros() as usize]);
    }
    out
}

/// The same modulo P.
fn table_p(factors: &[u64]) -> Vec<u64> {
    let mut out = vec![1; 1 << factors.len()];
    for set in 1..out.len() {
        out[set] = prime::mul(out[set & (set - 1)], factors[set.trailing_zeros() as usize]);
    }
    out
}

/// The product of x and the element with these columns.
#[inline(always)]
fn times(columns: &[Element; 8], x: &Element) -> Element {
    let mut out = [0u64; 8];
    for d in 0..8 {
        for c in 0..8 {
            out[c] = out[c].wrapping_add(columns[d][c].wrapping_mul(x[d]));
        }
    }
    out
}

/// phi_U of this holder at a slot, as the product of the parts for the low and the high numbers.
struct Weights {
    /// The number that names the field of the points. A Small has padding, which a copy could fill from the stack.
    points: usize,
    half: usize,
    low: Vec<Element>,
    high: Vec<Element>,
    /// The high part of the last set, and the columns of its factor.
    last: usize,
    columns: [Element; 8],
}

impl Weights {
    fn new(keys: &Keys, slot: usize) -> Weights {
        let (e, half, mut factors) = (keys.terms.small(), keys.terms.n / 2, Vec::new());
        for u in 0..keys.terms.n {
            factors.push(gr::phi(e, 1 << u, keys.me as u8 + 1, keys.terms.slot(slot)));
        }
        let (low, high) = (table_ring(e, &factors[..half]), table_ring(e, &factors[half..]));
        let points = keys.terms.n + keys.terms.slots - 1;
        Weights { points, half, low, high, last: 0, columns: gr::columns(e, &gr::ONE) }
    }

    /// Makes the columns those of this high part.
    #[inline(always)]
    fn turn(&mut self, high: usize) {
        if high != self.last {
            self.last = high;
            self.columns = gr::columns(Small::of(self.points), &self.high[high]);
        }
    }

    #[inline(always)]
    fn of(&mut self, set: Set) -> Element {
        self.turn(set as usize >> self.half);
        times(&self.columns, &self.low[set as usize & ((1 << self.half) - 1)])
    }

    /// The weights of the group of held sets from number first on, with zeros past the last set.
    fn group(&mut self, sets: &[Set], held: &[usize], first: usize) -> [Element; GROUP] {
        let mut out = [[0; 8]; GROUP];
        for g in 0..GROUP.min(held.len() - first) {
            out[g] = self.of(sets[held[first + g]]);
        }
        out
    }
}

/// The same modulo P and modulo q, at the point 0.
pub struct Primes {
    half: usize,
    low: Vec<u64>,
    high: Vec<u64>,
    residues: [Vec<u32>; 2],
}

impl Primes {
    pub fn new(keys: &Keys) -> Primes {
        let (half, mut factors, mut over_q) = (keys.terms.n / 2, Vec::new(), Vec::new());
        for u in 0..keys.terms.n {
            factors.push(prime::phi(1 << u, keys.me));
            over_q.push(fq::phi_at(1 << u, keys.me, 0));
        }
        let residues = [table_q(&over_q[..half]), table_q(&over_q[half..])];
        Primes { half, low: table_p(&factors[..half]), high: table_p(&factors[half..]), residues }
    }

    /// The weights of these sets.
    pub fn all(&self, sets: &[Set]) -> Vec<u64> {
        let mut out = Vec::with_capacity(sets.len());
        for i in 0..sets.len() {
            out.push(self.of(sets[i]));
        }
        out
    }

    fn residue(&self, set: Set) -> u32 {
        let (low, high) = (set as usize & ((1 << self.half) - 1), set as usize >> self.half);
        ring::mul(self.residues[0][low], self.residues[1][high])
    }

    pub fn of(&self, set: Set) -> u64 {
        prime::mul(self.low[set as usize & ((1 << self.half) - 1)], self.high[set as usize >> self.half])
    }
}

/// Numbers of two bytes.
#[inline(always)]
fn twos<T: Number>(to: &mut [T], bytes: &[u8]) {
    for i in 0..to.len() {
        to[i] = T::cut(u16::from_le_bytes([bytes[2 * i], bytes[2 * i + 1]]) as u64);
    }
}

/// Numbers of four bytes.
#[inline(always)]
fn fours<T: Number>(to: &mut [T], bytes: &[u8]) {
    for i in 0..to.len() {
        let b = &bytes[4 * i..4 * i + 4];
        to[i] = T::cut(u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as u64);
    }
}

/// Numbers of eight bytes.
#[inline(always)]
fn eights<T: Number>(to: &mut [T], bytes: &[u8]) {
    for i in 0..to.len() {
        to[i] = T::cut(lanes::word(bytes, i));
    }
}

/// Writes the numbers of this size in bytes that the bytes hold.
#[inline(always)]
fn unpack<T: Number>(to: &mut [T], bytes: &[u8], size: usize) {
    if size == 2 {
        twos(to, bytes);
    } else if size == 4 {
        fours(to, bytes);
    } else {
        eights(to, bytes);
    }
}

/// Lent room for the numbers of a stream, and their size in bytes.
#[allow(dead_code)]
pub struct Fill<'a, T>(pub &'a mut [T], pub usize);

impl<T: Number> Sink for Fill<'_, T> {
    #[inline(always)]
    fn take(&mut self, at: usize, bytes: &[u8]) {
        unpack(&mut self.0[16 / self.1 * at..][..bytes.len() / self.1], bytes, self.1);
    }
}

/// Room for the numbers of streams, the place at which the present stream starts, and their size in bytes.
struct Rows<T> {
    all: Vec<T>,
    first: usize,
    size: usize,
}

impl<T: Number> Sink for Rows<T> {
    #[inline(always)]
    fn take(&mut self, at: usize, bytes: &[u8]) {
        let (from, len) = (self.first + 16 / self.size * at, bytes.len() / self.size);
        unpack(&mut self.all[from..from + len], bytes, self.size);
    }
}

/// x mod P for any x.
pub fn reduce(x: u128) -> u64 {
    prime::reduce((prime::reduce(x >> 60) as u128) << 60 | (x & ((1 << 60) - 1)))
}

/// The blocks of a run for numbers of up to four bytes.
fn narrow_chunk(reader: &Reader, slots: usize) -> usize {
    reader.chunk(true) / if slots > 1 { 2 } else { 1 }
}

/// The same for numbers that are summed in eight bytes.
fn wide_chunk(reader: &Reader, size: usize, slots: usize) -> usize {
    reader.chunk(true) * size / if slots > 1 { 32 } else { 16 }
}

/// The memory of a run of numbers of up to four bytes, wiped on drop. Planes have room places.
struct Narrow<T: Number> {
    unit: Unit,
    room: usize,
    /// The numbers of a group of seeds.
    x: Rows<T>,
    /// The sums modulo 2^n, slot by slot.
    sums: Vec<T>,
    /// The sums modulo P of second forms, and those modulo P and q of small pieces.
    halves: Vec<u64>,
    both: Vec<u128>,
    /// The planes that go to the wires.
    low: Vec<u32>,
    run: Vec<u64>,
}

impl<T: Number> Drop for Narrow<T> {
    fn drop(&mut self) {
        self.x.all.zeroize();
        self.sums.zeroize();
        self.halves.zeroize();
        self.both.zeroize();
        self.low.zeroize();
        self.run.zeroize();
    }
}

impl<T: Number> Narrow<T> {
    fn new(unit: Unit, slots: usize, m: usize, room: usize) -> Narrow<T> {
        let (up, small) = ((unit == Unit::Up) as usize, (unit == Unit::Small) as usize);
        Narrow {
            unit,
            room,
            x: Rows { all: vec![T::default(); GROUP * room], first: 0, size: unit.bytes(1) },
            sums: vec![T::default(); slots * m * room],
            halves: vec![0; up * 2 * room],
            both: vec![0; small * 2 * room],
            low: vec![0; small * room],
            run: vec![0; m * room],
        }
    }

    fn clear(&mut self) {
        self.sums.fill(T::default());
        self.halves.fill(0);
        self.both.fill(0);
    }

    /// Adds the first count numbers of the present row to the sums modulo P and q.
    fn second(&mut self, count: usize, primes: &Primes, set: Set) {
        let first = self.x.first;
        if self.unit == Unit::Up {
            add_up(&mut self.halves, &self.x.all[first..first + count], primes.of(set));
        } else if self.unit == Unit::Small {
            add_small(&mut self.both, &self.x.all[first..first + count], primes.of(set), primes.residue(set));
        }
    }

    /// Reads the group of held sets from number first on. The run starts at block span.0 and has span.1 blocks.
    fn read(
        &mut self,
        from: &Seeds,
        sets: &[Set],
        streams: &[Kappa],
        reader: &mut Reader,
        span: (usize, usize),
    ) {
        for g in 0..GROUP.min(from.held.len() - from.first) {
            let at = from.held[from.first + g];
            self.x.first = g * self.room;
            reader.pour(&streams[at], span.0, span.1, &mut self.x);
            self.second(16 / self.x.size * span.1, &from.primes, sets[at]);
        }
    }

    /// Adds the numbers of the group times their weights, slot by slot.
    fn weigh<const M: usize, const W: usize>(
        &mut self,
        weights: &mut [Weights],
        from: &Seeds,
        sets: &[Set],
        count: usize,
    ) {
        let len = M * self.room;
        for s in 0..weights.len() {
            let w = weights[s].group(sets, &from.held, from.first);
            kernels::narrow::<T, M, W>(
                &mut self.sums[s * len..(s + 1) * len],
                &self.x.all,
                self.room,
                &w,
                count,
            );
        }
    }

    /// Copies the sums of count places from place at on into the wires.
    fn put<const M: usize, const W: usize>(&mut self, to: &mut Wires, at: usize, count: usize) {
        let (room, len) = (self.room, M * self.room);
        for s in 0..to.rings.len() {
            gather::<T, M, W>(&mut self.run, &self.sums[s * len..(s + 1) * len], room, count);
            to.next[s + 1] = spread(&mut to.rings[s], to.next[s + 1], &self.run, (M, room), at, count);
        }
        join_up(&self.halves, &mut self.run);
        join_small(&self.both, &mut self.run, &mut self.low);
        spread(&mut to.residues, 0, &self.low, (1, room), at, count);
        to.next[0] = spread(&mut to.primes, to.next[0], &self.run, (1, room), at, count);
    }
}

/// Planes from sums that lie in blocks of W lanes.
fn gather<T: Number, const M: usize, const W: usize>(run: &mut [u64], sums: &[T], room: usize, count: usize) {
    for i in 0..count {
        for c in 0..M {
            run[c * room + i] = sums[M * W * (i / W) + W * c + i % W].wide();
        }
    }
}

/// The same from wide sums.
fn gather_wide<const M: usize>(run: &mut [u64], sums: &[Total], room: usize, count: usize) {
    for i in 0..count {
        for c in 0..M {
            run[c * room + i] = sums[M * (i / SIDE) + c].lane(i % SIDE);
        }
    }
}

/// The memory of a run of numbers that are summed in eight bytes, wiped on drop.
struct Wide {
    unit: Unit,
    room: usize,
    own: bool,
    /// The numbers of one seed, and those of a group of seeds in cells.
    x: Rows<u64>,
    split: Vec<[Cell; GROUP]>,
    /// The sums modulo 2^n, slot by slot.
    sums: Vec<Total>,
    /// The sums modulo P of strings, and those of second forms.
    totals: Vec<u128>,
    ups: Vec<u64>,
    run: Vec<u64>,
}

impl Drop for Wide {
    fn drop(&mut self) {
        self.x.all.zeroize();
        self.split.zeroize();
        self.sums.zeroize();
        self.totals.zeroize();
        self.ups.zeroize();
        self.run.zeroize();
    }
}

/// Whether the pieces are strings of eight bytes.
fn strings(unit: Unit) -> bool {
    matches!(unit, Unit::Prime | Unit::Down)
}

impl Wide {
    fn new(unit: Unit, slots: usize, m: usize, room: usize, own: bool) -> Wide {
        let cells = room / SIDE;
        Wide {
            unit,
            room,
            own,
            x: Rows { all: vec![0; room], first: 0, size: unit.bytes(1) },
            split: vec![[Cell::default(); GROUP]; (slots > 0) as usize * cells],
            sums: vec![Total::default(); slots * m * cells],
            totals: vec![0; strings(unit) as usize * 2 * room],
            ups: vec![0; (unit == Unit::Up) as usize * 2 * room],
            run: vec![0; m * room],
        }
    }

    fn clear(&mut self) {
        self.sums.fill(Total::default());
        self.totals.fill(0);
        self.ups.fill(0);
    }

    /// Adds the first count numbers to the sums modulo P, and turns strings into their second forms where these are
    /// drawn. The run starts at block at.
    fn second(&mut self, keys: &Keys, key: &Kappa, at: usize, count: usize, primes: &Primes, set: Set) {
        if self.unit == Unit::Up {
            add_up(&mut self.ups, &self.x.all[..count], primes.of(set));
        } else if self.unit == Unit::Prime {
            mend(keys, key, 4 * at, &mut self.x.all[..count]);
            add_strings(&mut self.totals, &self.x.all[..count], primes.of(set), self.own);
        } else if self.unit == Unit::Down {
            mend(keys, key, 4 * at, &mut self.x.all[..count]);
            add_strings(&mut self.totals, &self.x.all[..count], primes.of(set), self.own);
            down(&mut self.x.all[..count]);
        }
    }

    /// Writes the numbers into the cells of seed g, if there are cells.
    fn part(&mut self, g: usize, count: usize) {
        if !self.split.is_empty() {
            kernels::split(&mut self.split, g, &self.x.all, count);
        }
    }

    /// Reads the group of held sets from number first on. The run starts at block span.0 and has span.1 blocks.
    fn read(
        &mut self,
        from: &Seeds,
        keys: &Keys,
        streams: &[Kappa],
        reader: &mut Reader,
        span: (usize, usize),
    ) {
        let count = 16 / self.x.size * span.1;
        for g in 0..GROUP.min(from.held.len() - from.first) {
            let at = from.held[from.first + g];
            reader.pour(&streams[at], span.0, span.1, &mut self.x);
            self.second(keys, &streams[at], span.0, count, &from.primes, keys.sets[at]);
            self.part(g, count);
        }
    }

    /// Reduces the weighted sums of strings after each SPAN sets.
    fn lower(&mut self, first: usize, count: usize) {
        if strings(self.unit) && (first + GROUP).is_multiple_of(SPAN) {
            lower(&mut self.totals[..count]);
        }
    }

    /// Adds the numbers of the group times their weights, slot by slot.
    fn weigh<const M: usize>(&mut self, weights: &mut [Weights], from: &Seeds, sets: &[Set], count: usize) {
        let len = M * (self.room / SIDE);
        for s in 0..weights.len() {
            let w = weights[s].group(sets, &from.held, from.first);
            kernels::wide::<M>(&mut self.sums[s * len..(s + 1) * len], &self.split, &w, count);
        }
    }

    /// Copies the sums of count places from place at on into the wires.
    fn put<const M: usize>(&mut self, to: &mut Wires, at: usize, count: usize) {
        let (room, len) = (self.room, M * (self.room / SIDE));
        for s in 0..to.rings.len() {
            gather_wide::<M>(&mut self.run, &self.sums[s * len..(s + 1) * len], room, count);
            to.next[s + 1] = spread(&mut to.rings[s], to.next[s + 1], &self.run, (M, room), at, count);
        }
        join_strings(&self.totals, &mut self.run);
        join_up(&self.ups, &mut self.run);
        to.next[0] = spread(&mut to.primes, to.next[0], &self.run, (1, room), at, count);
    }
}

/// The places of the held sets of a family, their weights modulo P and q, and the first set of the present group.
struct Seeds {
    held: Vec<usize>,
    primes: Primes,
    first: usize,
}

/// The wires that a region and its copies fill.
struct Wires {
    /// The wires modulo 2^n, slot by slot, and those modulo P.
    rings: Vec<Vec<Part<u64>>>,
    primes: Vec<Part<u64>>,
    /// The wires modulo q of small pieces.
    residues: Vec<Part<u32>>,
    /// The first wire that is not full, modulo P and then slot by slot.
    next: Vec<usize>,
}

/// A region with its copies.
struct Task {
    seeds: Seeds,
    weights: Vec<Weights>,
    wires: Wires,
}

impl Task {
    /// Sums a run over all groups of sets.
    fn narrow_run<T: Number, const M: usize, const W: usize>(
        &mut self,
        at: &mut Narrow<T>,
        sets: &[Set],
        streams: &[Kappa],
        reader: &mut Reader,
        span: (usize, usize),
    ) {
        at.clear();
        for group in 0..self.seeds.held.len().div_ceil(GROUP) {
            self.seeds.first = GROUP * group;
            at.read(&self.seeds, sets, streams, reader, span);
            at.weigh::<M, W>(&mut self.weights, &self.seeds, sets, 16 / at.x.size * span.1);
        }
    }

    fn narrow<T: Number, const M: usize, const W: usize>(
        &mut self,
        keys: &Keys,
        region: &Region,
        streams: &[Kappa],
        reader: &mut Reader,
    ) {
        let (each, slots) = (16 / region.unit.bytes(1), self.weights.len());
        let (blocks, chunk) = (region.len.div_ceil(each), narrow_chunk(reader, slots));
        let room = BLOCK * (each * blocks.min(chunk)).div_ceil(BLOCK);
        let (mut at, mut from) = (Narrow::<T>::new(region.unit, slots, M, room), 0);
        while from < blocks {
            let to = run_end(chunk, region, from, blocks);
            self.narrow_run::<T, M, W>(
                &mut at,
                &keys.sets,
                streams,
                reader,
                (region.start + from, to - from),
            );
            at.put::<M, W>(&mut self.wires, each * from, each * (to - from));
            from = to;
        }
    }

    /// Sums a run over all groups of sets.
    fn wide_run<const M: usize>(
        &mut self,
        at: &mut Wide,
        keys: &Keys,
        streams: &[Kappa],
        reader: &mut Reader,
        span: (usize, usize),
    ) {
        let count = 16 / at.x.size * span.1;
        at.clear();
        for group in 0..self.seeds.held.len().div_ceil(GROUP) {
            self.seeds.first = GROUP * group;
            at.read(&self.seeds, keys, streams, reader, span);
            at.lower(GROUP * group, count);
            at.weigh::<M>(&mut self.weights, &self.seeds, &keys.sets, count);
        }
    }

    fn wide<const M: usize>(
        &mut self,
        keys: &Keys,
        region: &Region,
        streams: &[Kappa],
        reader: &mut Reader,
        own: bool,
    ) {
        let (size, slots) = (region.unit.bytes(1), self.weights.len());
        let (each, chunk) = (16 / size, wide_chunk(reader, size, slots));
        let blocks = region.len.div_ceil(each);
        let room = BLOCK * (each * blocks.min(chunk)).div_ceil(BLOCK);
        let (mut at, mut from) = (Wide::new(region.unit, slots, M, room, own), 0);
        while from < blocks {
            let to = run_end(chunk, region, from, blocks);
            self.wide_run::<M>(&mut at, keys, streams, reader, (region.start + from, to - from));
            at.put::<M>(&mut self.wires, each * from, each * (to - from));
            from = to;
        }
    }

    /// Fills the wires, with sums of width bytes.
    fn fill(
        &mut self,
        keys: &Keys,
        region: &Region,
        streams: &[Kappa],
        reader: &mut Reader,
        width: usize,
        own: bool,
    ) {
        match (width, keys.terms.small().m) {
            (2, 2) => self.narrow::<u16, 2, 64>(keys, region, streams, reader),
            (2, 4) => self.narrow::<u16, 4, 32>(keys, region, streams, reader),
            (2, _) => self.narrow::<u16, 8, 16>(keys, region, streams, reader),
            (4, 2) => self.narrow::<u32, 2, 32>(keys, region, streams, reader),
            (4, 4) => self.narrow::<u32, 4, 16>(keys, region, streams, reader),
            (4, _) => self.narrow::<u32, 8, 8>(keys, region, streams, reader),
            (_, 2) => self.wide::<2>(keys, region, streams, reader, own),
            (_, 4) => self.wide::<4>(keys, region, streams, reader, own),
            _ => self.wide::<8>(keys, region, streams, reader, own),
        }
    }
}

/// Reduces each sum modulo P.
fn lower(totals: &mut [u128]) {
    for i in 0..totals.len() {
        totals[i] = reduce(totals[i]) as u128;
    }
}

/// The residues of these sums.
fn join_strings(totals: &[u128], out: &mut [u64]) {
    for i in 0..totals.len() {
        out[i] = reduce(totals[i]);
    }
}

/// The second forms of strings: 2^41 r / P for their residues r, rounded down.
fn down(x: &mut [u64]) {
    for i in 0..x.len() {
        x[i] = prime::down(prime::reduce(x[i] as u128));
    }
}

/// Adds the weight times the residue next to P r / 2^17, which is (P >> 17) r + (r >> 16), in halves of the weights.
fn add_up<T: Number>(halves: &mut [u64], x: &[T], weight: u64) {
    let (scaled, room) = (prime::mul(weight, prime::P >> 17), halves.len() / 2);
    let (low, high) = halves.split_at_mut(room);
    let (a, b) = ([scaled & gr::mask(24), scaled >> 24], [weight & gr::mask(24), weight >> 24]);
    for i in 0..x.len() {
        let r = x[i].wide() & gr::mask(17);
        let (first, second) = (r.wrapping_mul(a[0]), r.wrapping_mul(a[1]));
        low[i] = low[i].wrapping_add(first).wrapping_add((r >> 16).wrapping_mul(b[0]));
        high[i] = high[i].wrapping_add(second).wrapping_add((r >> 16).wrapping_mul(b[1]));
    }
}

/// Adds the low 26 bits of each number times the weight modulo P to the first half, and times that modulo q to the second.
fn add_small<T: Number>(both: &mut [u128], x: &[T], over_p: u64, over_q: u32) {
    let room = both.len() / 2;
    for i in 0..x.len() {
        let r = x[i].wide() & gr::mask(26);
        both[i] = both[i].wrapping_add((r as u128).wrapping_mul(over_p as u128));
        both[room + i] = both[room + i].wrapping_add(r.wrapping_mul(over_q as u64) as u128);
    }
}

/// The residues from these halves.
fn join_up(halves: &[u64], out: &mut [u64]) {
    let room = halves.len() / 2;
    for i in 0..room {
        out[i] = prime::reduce(((halves[room + i] as u128) << 24).wrapping_add(halves[i] as u128));
    }
}

/// The residues modulo P and modulo q of sums of small pieces.
fn join_small(both: &[u128], over_p: &mut [u64], over_q: &mut [u32]) {
    let room = over_q.len();
    for i in 0..room {
        let high = ring::mul(fq::reduce_word((both[room + i] >> 32) as u64), 4193792);
        over_p[i] = prime::reduce(both[i]);
        over_q[i] = ring::add(high, ring::reduce(both[room + i] as u32 as u64));
    }
}

/// Whether a string is refused.
fn refused(x: &[u64]) -> bool {
    let mut over = 0;
    for i in 0..x.len() {
        over |= x[i] & !x[i].wrapping_sub(prime::ROOM);
    }
    ct::open(over >> 63) == 1
}

/// Puts spares in the place of refused strings. The first string starts at string number at of four bytes.
pub fn mend(keys: &Keys, key: &Kappa, at: usize, x: &mut [u64]) {
    for i in 0..if refused(x) { x.len() } else { 0 } {
        if !prime::fits(x[i]) {
            x[i] = long::spare_wide(keys.terms.long, key, at + 2 * i);
        }
    }
}

/// Adds the strings times the weight to the first half, and the strings to the second half at a holder that knows them.
pub fn add_strings(totals: &mut [u128], x: &[u64], weight: u64, own: bool) {
    let room = totals.len() / 2;
    for i in 0..x.len() {
        totals[i] = totals[i].wrapping_add((x[i] as u128).wrapping_mul(weight as u128));
    }
    for i in 0..own as usize * x.len() {
        totals[room + i] = totals[room + i].wrapping_add(x[i] as u128);
    }
}

/// Planes of numbers as elements of the check ring.
fn elements(e: Small, n: usize, count: usize, mut all: Vec<u64>) -> Vec<Lam> {
    let (z, mut out) = (Lam::powers(e, n), Vec::with_capacity(count));
    lifts::cut(&mut all, n);
    for i in 0..count {
        out.push(Lam::pack(&z, &all, 256 * count, 256 * i, n));
    }
    all.zeroize();
    out
}

/// Planes of numbers as values modulo 2^n, or as elements of the check ring.
fn of_numbers(plan: &Plan, wire: usize, mut all: Vec<u64>) -> Data {
    match plan.nodes[wire].ring {
        Ring::L(n) => Data::L(elements(plan.terms.small(), n, plan.nodes[wire].count, all)),
        Ring::Z(n) => {
            lifts::cut(&mut all, plan.held(n));
            Data::Wide(all)
        }
        _ => Data::Wide(all),
    }
}

/// The places of the held sets of the family of a region.
fn held(keys: &Keys, region: &Region) -> Vec<usize> {
    let mut out = Vec::with_capacity(keys.sets.len());
    for i in 0..keys.sets.len() {
        if region.family.holds(keys.sets[i]) {
            out.push(i);
        }
    }
    out
}

/// Region r and its copies, if they have wires modulo 2^n.
fn copies(plan: &Plan, r: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for c in r..if plan.regions[r].unit == Unit::Prime { r } else { plan.regions.len() } {
        if c == r || plan.regions[c].copy == Some(r) {
            out.push(c);
        }
    }
    out
}

/// The wires modulo P. For small pieces the form modulo P comes first among the second forms.
fn prime_parts(plan: &Plan, wires: &[usize], unit: Unit, own: bool) -> Vec<Part<u64>> {
    match unit {
        Unit::Up => parts(plan, wires, true, 1, false),
        Unit::Small => {
            let mut out = parts(plan, wires, true, 1, false);
            out.truncate(1);
            out
        }
        Unit::Prime | Unit::Down => parts(plan, wires, false, 1, own),
        _ => Vec::new(),
    }
}

/// The wire modulo q of small pieces.
fn residue_parts(plan: &Plan, wires: &[usize], unit: Unit) -> Vec<Part<u32>> {
    if unit == Unit::Small {
        let mut out = parts(plan, wires, true, 1, false);
        out.swap_remove(0);
        out
    } else {
        Vec::new()
    }
}

/// The weights at the slots of these regions.
fn weights(keys: &Keys, regions: &[Region], these: &[usize]) -> Vec<Weights> {
    let mut out = Vec::new();
    for i in 0..these.len() {
        out.push(Weights::new(keys, regions[these[i]].slot));
    }
    out
}

/// The wires modulo 2^n of these regions.
fn ring_parts(
    plan: &Plan,
    wires: &[Vec<usize>],
    these: &[usize],
    second: bool,
    m: usize,
) -> Vec<Vec<Part<u64>>> {
    let mut out = Vec::new();
    for i in 0..these.len() {
        out.push(parts(plan, &wires[these[i]], second, m, false));
    }
    out
}

fn task(keys: &Keys, plan: &Plan, r: usize, wires: &[Vec<usize>], own: bool) -> Task {
    let (unit, all, m) = (plan.regions[r].unit, copies(plan, r), keys.terms.small().m);
    let (weights, rings) =
        (weights(keys, &plan.regions, &all), ring_parts(plan, wires, &all, unit == Unit::Down, m));
    let (primes, residues) = (prime_parts(plan, &wires[r], unit, own), residue_parts(plan, &wires[r], unit));
    let seeds = Seeds { held: held(keys, &plan.regions[r]), primes: Primes::new(keys), first: 0 };
    Task { seeds, weights, wires: Wires { rings, primes, residues, next: vec![0; all.len() + 1] } }
}

/// The bytes in which numbers are summed.
fn width(plan: &Plan, unit: Unit) -> usize {
    let held = if unit == Unit::Small { 17 } else { plan.held(1) };
    let least = if held > 32 { 8 } else { 2 + 2 * (held > 16) as usize };
    unit.bytes(1).max(least)
}

/// Moves full parts of numbers into the store.
fn keep_numbers(plan: &Plan, mut parts: Vec<Part<u64>>, store: &mut Store) {
    while let Some(p) = parts.pop() {
        store.points[p.wire] = of_numbers(plan, p.wire, p.points);
    }
}

/// The same for all slots.
fn keep_rings(plan: &Plan, mut rings: Vec<Vec<Part<u64>>>, store: &mut Store) {
    while let Some(all) = rings.pop() {
        keep_numbers(plan, all, store);
    }
}

/// Moves full parts of residues modulo P into the store.
fn keep_primes(plan: &Plan, mut parts: Vec<Part<u64>>, store: &mut Store) {
    while let Some(p) = parts.pop() {
        store.points[p.wire] = of_primes(plan.nodes[p.wire].ring, p.points);
        if !p.values.is_empty() {
            store.values[p.wire] = of_primes(plan.nodes[p.wire].ring, p.values);
        }
    }
}

/// Moves full parts of residues modulo q into the store.
fn keep_small(mut parts: Vec<Part<u32>>, store: &mut Store) {
    while let Some(p) = parts.pop() {
        store.points[p.wire] = Data::Residues(p.points);
    }
}

/// Draws region r with its copies.
pub fn draw(
    keys: &Keys,
    plan: &Plan,
    (r, wires): (usize, &[Vec<usize>]),
    streams: &[Kappa],
    reader: &mut Reader,
    store: &mut Store,
) {
    let (region, own) = (&plan.regions[r], super::knows(keys, &plan.regions[r]));
    let mut task = task(keys, plan, r, wires, own);
    task.fill(keys, region, streams, reader, width(plan, region.unit), own);
    keep_rings(plan, task.wires.rings, store);
    keep_primes(plan, task.wires.primes, store);
    keep_small(task.wires.residues, store);
}
