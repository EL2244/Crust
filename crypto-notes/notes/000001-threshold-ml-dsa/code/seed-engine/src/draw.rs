//! Points and values of all wires that come from one stream of the seeds.
mod kernels;
mod large;
mod numbers;
mod short;
mod tens;

use crate::Set;
use crate::ext;
use crate::ext::Sink;
use crate::fp;
use crate::fq;
use crate::fq::F;
use crate::hash::Digest;
use crate::k;
use crate::k::K;
use crate::keys::Keys;
use crate::lanes;
use crate::long;
use crate::long::Kappa;
use crate::long::Reader;
use crate::long::Strings;
use crate::prime;
use crate::program::Family;
use crate::program::Op;
use crate::program::Plan;
use crate::program::Region;
use crate::program::Ring;
use crate::program::Unit;
use crate::program::Use;
use crate::program::Wire;
use crate::store::Data;
use crate::store::Store;
use mldsa::Q;
use mldsa::ring;
use zeroize::Zeroize;

/// A held set, with the weights of its pieces in this holder's points.
#[derive(Clone, Copy)]
struct Held {
    /// Its place among the seeds.
    at: usize,
    set: Set,
    small: u8,
    residue: u32,
    short: u32,
}

/// The held sets, in an order in which the weights in E change seldom, and then mostly in one bit: the weight with the
/// rank r is r xor r / 2.
fn order(keys: &Keys, slot: usize) -> Vec<Held> {
    let (e, n) = (keys.terms.small(), keys.terms.n);
    let (mut small, mut residue, mut by_weight) = (vec![[0u8; 256]; n], vec![0; n], vec![Vec::new(); 256]);
    let mut short = vec![0; n];
    for u in 0..n {
        short[u] = fp::phi_at(1 << u, keys.me, slot);
        let ratio = e.phi_at(1 << u, keys.me, keys.terms.slot(slot));
        for a in 0..1 << e.m {
            small[u][a] = e.mul(a as u8, ratio);
        }
        residue[u] = fq::phi_at(1 << u, keys.me, slot);
    }
    for at in 0..keys.sets.len() {
        let mut held = Held { at, set: keys.sets[at], small: 1, residue: 1, short: 1 };
        let mut left = held.set;
        while left != 0 {
            let u = left.trailing_zeros() as usize;
            held.small = small[u][held.small as usize];
            held.residue = ring::mul(held.residue, residue[u]);
            held.short = fp::mul(held.short, short[u]);
            left &= left - 1;
        }
        by_weight[held.small as usize].push(held);
    }
    let mut out = Vec::with_capacity(keys.sets.len());
    for r in 0..256 {
        out.extend_from_slice(&by_weight[r ^ (r >> 1)]);
    }
    out
}

/// Words that start at a line of the cache, and are wiped on drop.
struct Room {
    words: Vec<u64>,
    first: usize,
}

impl Drop for Room {
    fn drop(&mut self) {
        self.words.zeroize();
    }
}

impl Room {
    fn new(len: usize) -> Room {
        let words = vec![0; len + 8];
        Room { first: ext::to_line(&words) % 8, words }
    }

    #[inline(always)]
    fn part(&mut self, at: usize, len: usize) -> &mut [u64] {
        &mut self.words[self.first + at..self.first + at + len]
    }
}

/// The sum of the pieces of all sets so far.
struct Sum(Room);

impl Sink for Sum {
    #[inline(always)]
    fn take(&mut self, at: usize, bytes: &[u8]) {
        let sum = self.0.part(2 * at, bytes.len() / 8);
        for w in 0..sum.len() {
            sum[w] ^= lanes::word(bytes, w);
        }
    }
}

/// The end of the run that starts at block from of a region.
fn run_end(chunk: usize, region: &Region, from: usize, blocks: usize) -> usize {
    let end = from + chunk - (region.start + from) % chunk;
    if end < blocks { end } else { blocks }
}

/// A wire of a region, while its planes are filled.
struct Part<T> {
    wire: usize,
    /// Its first word or string in the region, and their number.
    at: usize,
    len: usize,
    /// The planes of its points.
    points: Vec<T>,
    /// Its values, or nothing.
    values: Vec<T>,
}

/// Those of the wires of one region that take its pieces, or their second forms, in the order of their places.
fn parts<T: Copy + Default>(
    plan: &Plan,
    wires: &[usize],
    second: bool,
    planes: usize,
    own: bool,
) -> Vec<Part<T>> {
    let mut out = Vec::new();
    for i in 0..wires.len() {
        let wire = wires[i];
        if let Op::Drawn(_, at) | Op::Second(_, at) = plan.nodes[wire].op
            && matches!(plan.nodes[wire].op, Op::Second(..)) == second
        {
            let count = plan.nodes[wire].count;
            let len = match plan.nodes[wire].ring {
                Ring::Bit => count.div_ceil(64),
                Ring::K => 4 * count,
                Ring::F => fq::DEGREE * count,
                Ring::L(_) => 256 * count,
                Ring::Six => 6 * count,
                Ring::P26 => fp::DEGREE * count,
                Ring::Large6 => 6 * count,
                _ => count,
            };
            let (points, values) = (vec![T::default(); planes * len], vec![T::default(); own as usize * len]);
            out.push(Part { wire, at, len, points, values });
        }
    }
    out
}

/// Copies a run of count places from place from of the region on into the parts from number next on, and gives the
/// first part that is not full. The run has planes of room places each, and the plane of values after them.
fn spread<T: Copy>(
    parts: &mut [Part<T>],
    mut next: usize,
    run: &[T],
    (planes, room): (usize, usize),
    from: usize,
    count: usize,
) -> usize {
    let mut i = next;
    while i < parts.len() && parts[i].at < from + count {
        let part = &mut parts[i];
        let first = if part.at > from { part.at } else { from };
        let end = if part.at + part.len < from + count { part.at + part.len } else { from + count };
        for c in 0..planes {
            let source = &run[c * room + first - from..][..end - first];
            part.points[c * part.len + first - part.at..][..end - first].copy_from_slice(source);
        }
        if !part.values.is_empty() {
            let source = &run[planes * room + first - from..][..end - first];
            part.values[first - part.at..end - part.at].copy_from_slice(source);
        }
        i += 1;
        if end == part.at + part.len {
            next = i;
        }
    }
    next
}

/// Fills the parts of a region of words. The sum of all pieces so far joins plane c whenever bit c of the weight
/// changes, and it is the value at the end.
fn words(
    m: usize,
    reader: &mut Reader,
    streams: &[Kappa],
    region: &Region,
    held: &[Held],
    parts: &mut [Part<u64>],
) {
    let (len, blocks, chunk) = (region.len, region.len.div_ceil(2), reader.chunk(false));
    let room = if len < 2 * chunk { 2 * blocks } else { 2 * chunk };
    let (mut run, mut sum, mut from, mut next) = (vec![0u64; (m + 1) * room], Sum(Room::new(room)), 0, 0);
    while from < blocks {
        let to = run_end(chunk, region, from, blocks);
        sum.0.words.fill(0);
        run.fill(0);
        for i in 0..held.len() {
            reader.pour(&streams[held[i].at], region.start + from, to - from, &mut sum);
            let then = if i + 1 < held.len() { held[i + 1].small as usize } else { 1 << m };
            for c in 0..m + 1 {
                if ((held[i].small as usize ^ then) >> c) & 1 == 1 {
                    let (plane, sum) = (&mut run[c * room..(c + 1) * room], sum.0.part(0, room));
                    for w in 0..room {
                        plane[w] ^= sum[w];
                    }
                }
            }
        }
        next = spread(parts, next, &run, (m, room), 2 * from, 2 * (to - from));
        from = to;
    }
    run.zeroize();
}

/// The low 23 bits of both strings of a word.
const BOTH: u64 = 0x007f_ffff_007f_ffff;
/// Bit 23 of a string plus 2^23 - q is set exactly if the string is refused.
const GAP: u64 = 0x0000_1fff_0000_1fff;
const OVER: u64 = 0x0080_0000_0080_0000;
/// The words whose marks fit one word.
const RUN: usize = 128;
/// The sets whose products under 2^46 are added before a reduction.
const SPAN: usize = if cfg!(test) { 5 } else { 1 << 17 };
const _: () = assert!((SPAN as u64) < u64::MAX / (Q as u64 * Q as u64));

/// Sums for the first and for the second string of each word.
struct Pair {
    low: Room,
    high: Room,
}

impl Pair {
    fn new(len: usize) -> Pair {
        Pair { low: Room::new(len), high: Room::new(len) }
    }

    fn add(&mut self, string: usize, x: u64) {
        if string.is_multiple_of(2) {
            let sum = self.low.part(string / 2, 1);
            sum[0] = sum[0].wrapping_add(x);
        } else {
            let sum = self.high.part(string / 2, 1);
            sum[0] = sum[0].wrapping_add(x);
        }
    }
}

/// Sums of pieces times weights, for the first and the second string of each word, and plain sums if OWN is set.
struct Sums<const OWN: bool> {
    weighed: Pair,
    plain: Pair,
    weight: u32,
    /// The refused strings of the last run, which are left out of the sums.
    refused: Vec<usize>,
}

impl<const OWN: bool> Sums<OWN> {
    fn new(room: usize) -> Sums<OWN> {
        Sums {
            weighed: Pair::new(room),
            plain: Pair::new(OWN as usize * room),
            weight: 0,
            refused: Vec::new(),
        }
    }

    fn add(&mut self, string: usize, x: u64) {
        self.weighed.add(string, x.wrapping_mul(self.weight as u64));
        if OWN {
            self.plain.add(string, x);
        }
    }

    /// Adds up to RUN words from word at on.
    #[inline(always)]
    fn run(&mut self, at: usize, bytes: &[u8]) {
        let (n, weight, mut over) = (bytes.len() / 8, self.weight as u64, 0u64);
        let (low, high) = (self.weighed.low.part(at, n), self.weighed.high.part(at, n));
        for w in 0..n {
            let both = lanes::word(bytes, w) & BOTH;
            over |= both.wrapping_add(GAP);
            low[w] = low[w].wrapping_add((both as u32 as u64).wrapping_mul(weight));
            high[w] = high[w].wrapping_add((both >> 32).wrapping_mul(weight));
        }
        if OWN {
            let (low, high) = (self.plain.low.part(at, n), self.plain.high.part(at, n));
            for w in 0..n {
                let both = lanes::word(bytes, w) & BOTH;
                low[w] = low[w].wrapping_add(both as u32 as u64);
                high[w] = high[w].wrapping_add(both >> 32);
            }
        }
        if ct::open(over & OVER != 0) {
            self.mend(at, bytes);
        }
    }

    /// Takes the refused strings out again. The mark of a string moves down one bit for each eight words.
    #[cold]
    fn mend(&mut self, at: usize, bytes: &[u8]) {
        let mut over = 0;
        for w in 0..bytes.len() / 8 {
            over |= ((lanes::word(bytes, w) & BOTH).wrapping_add(GAP) & OVER) >> ((w / 8) % 16);
        }
        over = ct::open(over);
        while over != 0 {
            let bit = over.trailing_zeros() as usize;
            let (first, half) = (8 * (23 - bit % 32), bit / 32);
            let end = if first + 8 < bytes.len() / 8 { first + 8 } else { bytes.len() / 8 };
            for w in first..end {
                let x = ((lanes::word(bytes, w) & BOTH) >> (32 * half)) as u32;
                if ct::open(x >= Q) {
                    self.add(2 * (at + w) + half, (x as u64).wrapping_neg());
                    self.refused.push(2 * (at + w) + half);
                }
            }
            over &= over - 1;
        }
    }
}

impl<const OWN: bool> Sink for Sums<OWN> {
    #[inline(always)]
    fn take(&mut self, at: usize, bytes: &[u8]) {
        let mut done = 0;
        while done + RUN < bytes.len() / 8 {
            self.run(2 * at + done, &bytes[8 * done..8 * (done + RUN)]);
            done += RUN;
        }
        self.run(2 * at + done, &bytes[8 * done..]);
    }
}

/// x mod q, with 2^32 = 4193792 modulo q.
fn reduce(x: u64) -> u32 {
    ring::reduce((ring::reduce(x >> 32) as u64).wrapping_mul(4193792).wrapping_add(x as u32 as u64))
}

impl<const OWN: bool> Strings for Sums<OWN> {
    const SHORT: bool = false;

    fn refused(&self) -> &[usize] {
        &self.refused
    }

    fn replace(&mut self, i: usize, x: u32) {
        self.add(self.refused[i], x as u64);
    }
}

/// Adds the sums for count words into a plane of residues, and clears them.
fn fold(plane: &mut [u32], sums: &mut Pair, count: usize) {
    let (plane, low, high) = (&mut plane[..2 * count], sums.low.part(0, count), sums.high.part(0, count));
    for w in 0..count {
        plane[2 * w] = ring::add(plane[2 * w], reduce(low[w]));
        plane[2 * w + 1] = ring::add(plane[2 * w + 1], reduce(high[w]));
        (low[w], high[w]) = (0, 0);
    }
}

/// Fills the parts of a region of strings.
fn strings<const OWN: bool>(
    reader: &mut Reader,
    streams: &[Kappa],
    region: &Region,
    held: &[Held],
    parts: &mut [Part<u32>],
) {
    let (blocks, chunk) = (region.len.div_ceil(4), reader.chunk(true));
    let room = if blocks < chunk { 2 * blocks } else { 2 * chunk };
    let mut sums = Sums::<OWN>::new(room);
    let (mut run, mut from, mut next) = (vec![0u32; 4 * room], 0, 0);
    while from < blocks {
        let to = run_end(chunk, region, from, blocks);
        run.fill(0);
        for i in 0..held.len() {
            sums.weight = held[i].residue;
            sums.refused.clear();
            reader.pour_strings(&streams[held[i].at], region.start + from, to - from, &mut sums);
            if (i + 1) % SPAN == 0 || i + 1 == held.len() {
                fold(&mut run, &mut sums.weighed, 2 * (to - from));
                if OWN {
                    fold(&mut run[2 * room..], &mut sums.plain, 2 * (to - from));
                }
            }
        }
        next = spread(parts, next, &run, (1, 2 * room), 4 * from, 4 * (to - from));
        from = to;
    }
    run.zeroize();
}

/// Planes of words as bits with zeros past the last lane, or as elements of K.
fn of_words(z: &[K; 8], ring: Ring, count: usize, mut all: Vec<u64>, planes: usize) -> Data {
    let len = all.len() / planes;
    if ring == Ring::Bit {
        if !count.is_multiple_of(64) {
            for c in 0..planes {
                all[(c + 1) * len - 1] &= (1 << (count % 64)) - 1;
            }
        }
        return Data::Words(all);
    }
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(k::pack(z, planes, &all, len, 4 * i));
    }
    all.zeroize();
    Data::K(out)
}

/// Residues as they are, or as elements of a check ring.
fn of_residues(ring: Ring, count: usize, mut all: Vec<u32>) -> Data {
    if ring == Ring::Residue || ring == Ring::Short {
        return Data::Residues(all);
    }
    if ring == Ring::P26 {
        let out = fp::elements(&all);
        all.zeroize();
        return Data::P(out);
    }
    let mut out = vec![F::ZERO; count];
    for i in 0..count {
        out[i].0.copy_from_slice(&all[fq::DEGREE * i..][..fq::DEGREE]);
    }
    all.zeroize();
    Data::F(out)
}

/// Residues modulo P as they are, or as whole elements.
fn of_primes(ring: Ring, mut all: Vec<u64>) -> Data {
    if ring != Ring::Six {
        return Data::Wide(all);
    }
    let out = prime::elements(&all);
    all.zeroize();
    Data::Six(out)
}

/// Sets the points of each wire that is drawn from this stream, and its values if this holder knows them. A point is
/// the sum of phi_U(me) times the piece of U over the held sets U of the family, and a value the sum of these pieces.
pub(crate) fn draw(keys: &Keys, plan: &Plan, stream: Use, rid: &Digest, store: &mut Store) {
    draw_among(keys, plan, stream, (0, 0, plan.regions.len()), rid, store)
}

/// The same for the regions of one name whose numbers lie in a range.
pub(crate) fn draw_among(
    keys: &Keys,
    plan: &Plan,
    stream: Use,
    (name, from, to): (usize, usize, usize),
    rid: &Digest,
    store: &mut Store,
) {
    ct::wiped!(1 << 15, {
        let mut these = vec![false; plan.regions.len()];
        for r in from..to {
            these[r] = plan.regions[r].stream == stream && plan.regions[r].name.0 == name;
        }
        draw_all(keys, plan, stream, &these, rid, store)
    })
}

/// The sources of a step outside all batches.
pub struct Outside {
    store: Store,
}

impl Outside {
    /// The points of a vector over K.
    pub fn k(&self, w: Wire) -> &[K] {
        self.store.point(w).k()
    }

    /// The points of a vector over F.
    pub fn f(&self, w: Wire) -> &[F] {
        self.store.point(w).f()
    }

    /// The points of residues modulo P.
    pub fn p(&self, w: Wire) -> &[u64] {
        self.store.point(w).wide()
    }

    /// The values over K that this holder knows, or nothing.
    pub fn known_k(&self, w: Wire) -> &[K] {
        self.store.value(w).k()
    }

    /// The values over F that this holder knows, or nothing.
    pub fn known_f(&self, w: Wire) -> &[F] {
        self.store.value(w).f()
    }

    /// The residues modulo P that this holder knows, or nothing.
    pub fn known_p(&self, w: Wire) -> &[u64] {
        self.store.value(w).wide()
    }
}

/// Draws the sources of a plan from Program::outside. A name serves one step, since it fixes all values. It panics on keys
/// that the plan does not serve: other terms, another kind of family, plain keys under guards, or sealed keys under
/// lean guards beside values modulo 2^n or P.
pub fn outside(keys: &Keys, plan: &Plan, name: &Digest) -> Outside {
    let (mut points, mut values) =
        (Vec::with_capacity(plan.nodes.len()), Vec::with_capacity(plan.nodes.len()));
    for _ in 0..plan.nodes.len() {
        points.push(Data::None);
        values.push(Data::None);
    }
    let mut store = Store { points, values, publics: Vec::new(), handed: Vec::new(), stars: Vec::new() };
    assert!(plan.serves(keys));
    draw(keys, plan, Use::Release, name, &mut store);
    Outside { store }
}

fn draw_all(keys: &Keys, plan: &Plan, stream: Use, these: &[bool], rid: &Digest, store: &mut Store) {
    let mut streams = long::keys(&keys.seeds, &keys.sets, stream, &keys.name, rid);
    let (mut reader, mut wires) = (Reader::new(keys.terms.long), vec![Vec::new(); these.len()]);
    for wire in 0..plan.nodes.len() {
        if let Op::Drawn(r, _) | Op::Second(r, _) = plan.nodes[wire].op
            && these[r]
        {
            wires[r].push(wire);
        }
    }
    let (short, mut rest) = (short::regions(plan, these), these.to_vec());
    if let Some(regions) = &short {
        short::draw(keys, plan, regions, &wires, &streams, &mut reader, store);
        for i in 0..regions.0.len() {
            rest[regions.0[i]] = false;
            wires[regions.0[i]].clear();
        }
    }
    for slot in 0..keys.terms.slots {
        let mut used = false;
        for r in 0..plan.regions.len() {
            used |= rest[r] && plan.regions[r].slot == slot && plain(&plan.regions[r]);
        }
        if used {
            draw_slot(keys, plan, &wires, slot, &streams, &mut reader, store);
        }
    }
    for r in 0..plan.regions.len() {
        if rest[r] && plan.regions[r].unit == Unit::Large {
            large::draw(keys, plan, (r, &wires[r]), &streams, &mut reader, store);
        } else if rest[r] && !plain(&plan.regions[r]) && plan.regions[r].copy.is_none() {
            numbers::draw(keys, plan, (r, &wires), &streams, &mut reader, store);
        }
    }
    streams.zeroize();
}

/// Whether a region holds words, or strings of four bytes or ten bits.
fn plain(region: &Region) -> bool {
    matches!(region.unit, Unit::Word | Unit::String | Unit::Short)
}

/// Whether this holder knows the values of a region.
fn knows(keys: &Keys, region: &Region) -> bool {
    match region.family {
        Family::All => false,
        Family::Known(owner, _) => owner == keys.me,
        Family::One(u) => (u >> keys.me) & 1 == 0,
    }
}

/// Moves full parts of residues into the store.
fn keep_residues(plan: &Plan, mut parts: Vec<Part<u32>>, own: bool, store: &mut Store) {
    while let Some(p) = parts.pop() {
        let (ring, count) = (plan.nodes[p.wire].ring, plan.nodes[p.wire].count);
        store.points[p.wire] = of_residues(ring, count, p.points);
        if own {
            store.values[p.wire] = of_residues(ring, count, p.values);
        }
    }
}

/// Moves full parts of words into the store.
fn keep_words(plan: &Plan, mut parts: Vec<Part<u64>>, own: bool, store: &mut Store) {
    let e = plan.terms.small();
    let z = K::powers(e);
    while let Some(p) = parts.pop() {
        let (ring, count) = (plan.nodes[p.wire].ring, plan.nodes[p.wire].count);
        store.points[p.wire] = of_words(&z, ring, count, p.points, e.m);
        if own {
            store.values[p.wire] = of_words(&z, ring, count, p.values, 1);
        }
    }
}

/// The held sets of a family.
fn family(all: &[Held], region: &Region) -> Vec<Held> {
    let mut held = Vec::with_capacity(all.len());
    for i in 0..all.len() {
        if region.family.holds(all[i].set) {
            held.push(all[i]);
        }
    }
    held
}

/// Fills the parts of a region of strings of either kind.
fn any_strings(
    reader: &mut Reader,
    streams: &[Kappa],
    region: &Region,
    held: &[Held],
    own: bool,
    parts: &mut [Part<u32>],
) {
    if region.unit == Unit::Short {
        tens::strings(reader, streams, region, held, own, parts);
    } else if own {
        strings::<true>(reader, streams, region, held, parts);
    } else {
        strings::<false>(reader, streams, region, held, parts);
    }
}

fn draw_slot(
    keys: &Keys,
    plan: &Plan,
    wires: &[Vec<usize>],
    slot: usize,
    streams: &[Kappa],
    reader: &mut Reader,
    store: &mut Store,
) {
    let (m, all) = (keys.terms.small().m, order(keys, slot));
    for r in 0..plan.regions.len() {
        let region = &plan.regions[r];
        if !wires[r].is_empty() && region.slot == slot && plain(region) {
            let (held, own) = (family(&all, region), knows(keys, region));
            if region.unit != Unit::Word {
                let mut parts = parts(plan, &wires[r], false, 1, own);
                any_strings(reader, streams, region, &held, own, &mut parts);
                keep_residues(plan, parts, own, store);
            } else {
                let mut parts = parts(plan, &wires[r], false, m, own);
                words(m, reader, streams, region, &held, &mut parts);
                keep_words(plan, parts, own, store);
            }
        }
    }
}

#[cfg(test)]
mod tests;
