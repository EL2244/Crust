//! What a holder rebuilds from its seeds, its share and descriptions: its parts of the wires that accounts read.
use crate::Abort;
use crate::Share;
use crate::ahead::Ahead;
use crate::batch;
use crate::batch::DESCRIBED;
use crate::batch::Layout;
use crate::draw;
use crate::items::Source;
use crate::list;
use crate::story::Item;
use crate::story::Quarrel;
use frazil::draw::Modulus;
use frazil::profile::CIRCLE;
use frazil::profile::GAMMA;
use frazil::profile::PLACES;
use frazil::sources;
use frazil::sources::Want;
use moulin_core::fips;
use moulin_core::pick;
use seed_engine::Set;
use seed_engine::firm::Data;
use seed_engine::firm::mirror::Mirror;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::large;
use seed_engine::large::Six;
use seed_engine::pieces::Pieces;
use seed_engine::program::members;
use seed_engine::small::Small;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The seeds whose products are added before a reduction.
const SPAN: usize = if cfg!(any(test, feature = "lab")) { 2 } else { MOST };
const MOST: usize = 1 << 14;
const _: () = assert!((MOST as u128 + 1) < u128::MAX / (25 * large::P as u128 * large::P as u128));
#[cfg(not(lean))]
const _: () = assert!(SPAN >= 1 && SPAN <= MOST);

/// Whole values of several batches, each with the number of its source.
#[derive(Default)]
pub struct Wants {
    pub k: Vec<(usize, Want)>,
    pub p: Vec<(usize, Want)>,
}

fn of(all: &[(usize, Want)], source: usize) -> (Vec<usize>, Vec<Want>) {
    let (mut places, mut wants) = (Vec::new(), Vec::new());
    for i in 0..all.len() {
        if all[i].0 == source {
            places.push(i);
            wants.push(all[i].1);
        }
    }
    (places, wants)
}

impl Wants {
    /// Writes the points of those of source number b.
    fn pass(&self, keys: &Keys, (b, rid): (usize, &Digest), over_k: &mut [K], over_p: &mut [Six]) {
        let (k, p) = (of(&self.k, b), of(&self.p, b));
        if k.0.len() + p.0.len() > 0 {
            let drawn = sources::expand(keys, rid, &k.1, &p.1);
            for i in 0..k.0.len() {
                over_k[k.0[i]] = drawn.k[i];
            }
            for i in 0..p.0.len() {
                over_p[p.0[i]] = drawn.p[i];
            }
        }
    }

    /// Their points, in one pass for each batch.
    pub fn expand(&self, keys: &Keys, sources: &[Source]) -> (Zeroizing<Vec<K>>, Zeroizing<Vec<Six>>) {
        let mut k = Zeroizing::new(vec![K::ZERO; self.k.len()]);
        let mut p = Zeroizing::new(vec![Six::default(); self.p.len()]);
        for b in 0..sources.len() {
            self.pass(keys, (b, &sources[b].rid), &mut k, &mut p);
        }
        (k, p)
    }
}

/// The places of the items of a source in a list, and their indices.
fn among(items: &[Item], source: usize) -> (Vec<usize>, Vec<usize>) {
    let (mut places, mut indices) = (Vec::new(), Vec::new());
    for i in 0..items.len() {
        if items[i].0 == source {
            places.push(i);
            indices.push(items[i].1);
        }
    }
    (places, indices)
}

/// Adds the parts that source number b gives.
fn add_numbers(
    (share, keys): (&Share, &Keys),
    (b, source): (usize, &Source),
    (attempts, kits): (&[Item], &[Item]),
    hashes: &[[u8; 48]],
    out: &mut [u64],
) {
    let (p, these, those) = (&share.group().profile, among(attempts, b), among(kits, b));
    let drawn = draw::items(keys, p, (&source.rid, source.slots), &these.1, &those.1);
    for i in 0..these.0.len() {
        let c = fips::ball(&hashes[these.0[i]]);
        let part = list::form(&c, &pick::self_product(&c), &drawn.0[i].u, &share.points().2[..GAMMA]);
        out[these.0[i]] = large::add(out[these.0[i]], part);
    }
    for i in 0..those.0.len() {
        out[those.0[i]] = large::add(out[those.0[i]], drawn.1[i].mask);
    }
}

/// The parts of T(c) plus the mask, for attempts with their kits and the hashes of their challenges.
pub fn numbers(
    (share, keys): (&Share, &Keys),
    sources: &[Source],
    (attempts, kits): (&[Item], &[Item]),
    hashes: &[[u8; 48]],
) -> Zeroizing<Vec<u64>> {
    let mut out = Zeroizing::new(vec![0; attempts.len()]);
    for b in 0..sources.len() {
        add_numbers((share, keys), (b, &sources[b]), (attempts, kits), hashes, &mut out);
    }
    out
}

/// The public part of the same, from e_u and e_o.
pub fn number_told(hash: &[u8; 48], u: &[u32], o: u32) -> u64 {
    let (m, c, mut scaled) = (Modulus::new(large::P), fips::ball(hash), Vec::with_capacity(u.len()));
    for i in 0..u.len() {
        scaled.push(m.scaled(u[i] as u64, 1 << 17));
    }
    large::add(list::form(&c, &[], &scaled, &[]), m.scaled(o as u64, 1 << CIRCLE))
}

/// The image in K of the point in the first lane of planes of bits.
fn image(z: &[K; 8], planes: &[u64]) -> K {
    let mut point = Zeroizing::new(0u8);
    for c in 0..planes.len() {
        *point |= ((planes[c] & 1) as u8) << c;
    }
    list::embed(z, *point)
}

/// Writes the parts that source number b gives.
fn put_verdicts(
    (share, keys): (&Share, &Keys),
    (b, source): (usize, &Source),
    (kits, cells): (&[Item], &[usize]),
    z: &[K; 8],
    out: &mut [K],
) -> Result<(), Abort> {
    let (these, mut runs) = (among(kits, b), Vec::new());
    if these.0.is_empty() {
        return Ok(());
    }
    let (layout, plan) = Layout::new(&share.group().profile, &keys.terms, source)?;
    for i in 0..these.0.len() {
        let wire = layout.kits[source.slot(these.1[i])].verdicts[cells[these.0[i]]];
        runs.push((wire, these.1[i] / source.slots, 1));
    }
    let Some(drawn) = Mirror::holder(plan).runs(keys, &[source.rid], &runs) else {
        return Err(Abort::Order);
    };
    for i in 0..drawn.len() {
        out[these.0[i]] = image(z, drawn[i].words());
    }
    Ok(())
}

/// The parts of one verdict bit of each kit, as images in K.
pub fn verdicts(
    (share, keys): (&Share, &Keys),
    sources: &[Source],
    kits: &[Item],
    cells: &[usize],
) -> Result<Zeroizing<Vec<K>>, Abort> {
    let (z, mut out) = (K::powers(keys.terms.small()), Zeroizing::new(vec![K::ZERO; kits.len()]));
    let mut result = Ok(());
    for b in 0..sources.len() {
        if result.is_ok() {
            result = put_verdicts((share, keys), (b, &sources[b]), (kits, cells), &z, &mut out);
        }
    }
    result?;
    Ok(out)
}

/// The public part of (x_1, 2 x_2), from a description.
pub fn nonce_told(m: usize, described: &[u8]) -> Result<Zeroizing<Vec<u64>>, Abort> {
    let mut zeros = Vec::new();
    for i in 0..11usize {
        zeros.push(vec![0; m * PLACES[(i > 4) as usize]]);
    }
    batch::nonce(m, described, &zeros)
}

/// Whether memory holds this nonce with this description.
fn knows(memory: Option<&Ahead>, rid: &Digest, attempt: usize, text: &[u8]) -> bool {
    match memory {
        Some(ahead) => ahead.source.rid == *rid && ahead.describes(attempt, text),
        None => false,
    }
}

/// Moves the planes of a run of lanes to rho.
fn take_run(drawn: &mut Data, rho: &mut Vec<Vec<u64>>) {
    if let Data::Wide(x) = drawn {
        rho.push(core::mem::take(x));
    }
}

/// A nonce from its description and the eleven runs from place from on.
fn formed(m: usize, text: &[u8], drawn: &mut [Data], from: usize) -> Result<Zeroizing<Vec<u64>>, Abort> {
    let mut rho = Vec::with_capacity(11);
    for i in 0..11 {
        take_run(&mut drawn[from + i], &mut rho);
    }
    let out = batch::nonce(m, text, &rho);
    rho.zeroize();
    out
}

/// A nonce from memory.
fn recalled(memory: Option<&Ahead>, attempt: usize) -> Result<Zeroizing<Vec<u64>>, Abort> {
    match memory {
        Some(ahead) => ahead.nonce(attempt),
        None => Err(Abort::Order),
    }
}

/// x - y, place by place.
pub fn subtract(x: &mut [u64], y: &[u64]) {
    for k in 0..x.len() {
        x[k] = x[k].wrapping_sub(y[k]);
    }
}

/// A nonce less its public part.
fn part(
    (m, text): (usize, &[u8]),
    (memory, attempt, known): (Option<&Ahead>, usize, bool),
    drawn: &mut [Data],
    from: usize,
) -> Result<Zeroizing<Vec<u64>>, Abort> {
    let mut whole = if known { recalled(memory, attempt)? } else { formed(m, text, drawn, from)? };
    subtract(&mut whole, &nonce_told(m, text)?);
    Ok(whole)
}

/// The parts of (x_1, 2 x_2) of these attempts, from their descriptions in a row. A nonce comes from memory if its batch
/// and its description are equal.
pub fn nonces(
    (share, keys): (&Share, &Keys),
    source: &Source,
    (attempts, described): (&[usize], &[u8]),
    memory: Option<&Ahead>,
) -> Result<Vec<Zeroizing<Vec<u64>>>, Abort> {
    let (layout, plan) = Layout::new(&share.group().profile, &keys.terms, source)?;
    let (mut runs, mut out, m) = (Vec::new(), Vec::with_capacity(attempts.len()), keys.terms.small().m);
    if described.len() != DESCRIBED * attempts.len() {
        return Err(Abort::Malformed);
    }
    let mut known = Vec::with_capacity(attempts.len());
    for i in 0..attempts.len() {
        known.push(knows(memory, &source.rid, attempts[i], &described[DESCRIBED * i..DESCRIBED * (i + 1)]));
        if !known[i] {
            runs.extend_from_slice(&layout.reads(source, attempts[i]));
        }
    }
    let Some(mut drawn) = Mirror::holder(plan).runs(keys, &[source.rid], &runs) else {
        return Err(Abort::Order);
    };
    let (mut from, mut fault) = (0, None);
    for i in 0..attempts.len() {
        if fault.is_none() {
            let text = &described[DESCRIBED * i..DESCRIBED * (i + 1)];
            match part((m, text), (memory, attempts[i], known[i]), &mut drawn, from) {
                Ok(x) => out.push(x),
                Err(why) => fault = Some(why),
            }
            from += 11 * !known[i] as usize;
        }
    }
    match fault {
        Some(why) => Err(why),
        None => Ok(out),
    }
}

/// Appends the runs of the masks of signer number a with each later one, and notes their places.
fn pair_up(all: &[usize], a: usize, runs: &mut Vec<(usize, usize)>, place: &mut [usize]) {
    for b in a + 1..all.len() {
        (place[32 * all[a] + all[b]], place[32 * all[b] + all[a]]) = (runs.len(), runs.len());
        runs.push((Quarrel::mask(all[a], all[b], 0).block, 5));
    }
}

/// For each prover j and holder u the factors of u in the weight of a set at j, in E and modulo P.
fn factors(keys: &Keys, provers: &[usize]) -> Vec<(u8, u64)> {
    let (e, me, mut out) = (keys.terms.small(), keys.me, Vec::new());
    for i in 0..provers.len() * keys.terms.n {
        let (j, u) = (provers[i / keys.terms.n], i % keys.terms.n);
        let under = large::inverse(large::sub(j as u64, u as u64));
        let small = if u == j { 0 } else { e.phi_at(1 << u, me, j as u8 + 1) };
        out.push((small, large::mul(large::sub(me as u64, u as u64), under)));
    }
    out
}

/// Mends and reduces the six strings of a mask modulo P.
fn mend(pieces: &Pieces, at: usize, block: usize, x: &mut [u64]) {
    sources::mend(pieces, at, block, x, large::ROOM);
    for c in 0..x.len() {
        x[c] = large::reduce(x[c] as u128);
    }
}

/// The other signers whose masks with j take a piece of this set.
fn outside(signers: Set, set: Set, j: usize) -> Vec<usize> {
    if (set >> j) & 1 == 0 { members(signers & !set & !(1 << j)) } else { Vec::new() }
}

/// The weights of a set with these members.
fn weights(e: Small, factors: &[(u8, u64)], inside: &[usize]) -> (u8, u64) {
    let (mut small, mut weight) = (1, 1);
    for u in 0..inside.len() {
        let factor = factors[inside[u]];
        small = e.mul(small, factor.0);
        weight = large::mul(weight, factor.1);
    }
    (small, weight)
}

/// Adds or subtracts six residues.
#[inline(always)]
fn add_six(p: &mut [u64; 6], x: &[u64], add: bool) {
    for c in 0..6 {
        let term = if add { x[c] } else { large::P.wrapping_sub(x[c]) };
        p[c] = p[c].wrapping_add(term);
    }
}

/// Adds the pieces of the masks of j with these others.
fn add_pieces((words, place): (&[u64], &[usize]), j: usize, others: &[usize], k: &mut K, p: &mut [u64; 6]) {
    for o in 0..others.len() {
        let x = &words[10 * place[32 * j + others[o]]..][..10];
        *k = k.plus(&K([x[0], x[1], x[2], x[3]]));
        add_six(p, &x[4..], j < others[o]);
    }
}

/// Adds k to the planes of the bits of a public weight.
fn add_planes(planes: &mut [K], m: usize, small: u8, k: &K) {
    for c in 0..m {
        if (small >> c) & 1 == 1 {
            planes[c] = planes[c].plus(k);
        }
    }
}

fn add_sums(sums: &mut [u128], p: &[u64; 6], weight: u64) {
    for c in 0..6 {
        sums[c] = sums[c].wrapping_add((p[c] as u128).wrapping_mul(weight as u128));
    }
}

/// The sums of the masks of sketches, for each prover.
struct Masks {
    e: Small,
    n: usize,
    signers: Set,
    runs: Vec<(usize, usize)>,
    /// The place of the run of each pair.
    place: Vec<usize>,
    factors: Vec<(u8, u64)>,
    words: Vec<u64>,
    planes: Vec<K>,
    sums: Vec<u128>,
}

impl Drop for Masks {
    fn drop(&mut self) {
        self.words.zeroize();
        self.planes.zeroize();
        self.sums.zeroize();
    }
}

impl Masks {
    fn new(keys: &Keys, signers: Set, provers: &[usize]) -> Masks {
        let (all, mut runs, mut place) = (members(signers), Vec::new(), vec![0; 32 * 32]);
        for a in 0..all.len() {
            pair_up(&all, a, &mut runs, &mut place);
        }
        let (factors, words) = (factors(keys, provers), vec![0; 10 * runs.len()]);
        let (planes, sums) = (vec![K::ZERO; 8 * provers.len()], vec![0; 6 * provers.len()]);
        Masks { e: keys.terms.small(), n: keys.terms.n, signers, runs, place, factors, words, planes, sums }
    }

    /// Adds what a set gives to prover j, which has the place i.
    fn add(&mut self, (set, inside): (Set, &[usize]), (i, j): (usize, usize)) {
        let (mut k, mut p) = (Zeroizing::new(K::ZERO), Zeroizing::new([0u64; 6]));
        let others = outside(self.signers, set, j);
        let (small, weight) = weights(self.e, &self.factors[i * self.n..], inside);
        add_pieces((&self.words, &self.place), j, &others, &mut k, &mut p);
        add_planes(&mut self.planes[8 * i..8 * (i + 1)], self.e.m, small, &k);
        add_sums(&mut self.sums[6 * i..6 * (i + 1)], &p, weight);
    }

    /// Adds the pieces of set number at.
    fn add_set(&mut self, pieces: &mut Pieces, at: usize, provers: &[usize]) {
        let set = pieces.sets()[at];
        let inside = members(set);
        pieces.read(at, &self.runs, &mut self.words);
        for r in 0..self.runs.len() {
            mend(pieces, at, self.runs[r].0 + 2, &mut self.words[10 * r + 4..10 * (r + 1)]);
        }
        for i in 0..provers.len() {
            self.add((set, &inside), (i, provers[i]));
        }
        for i in 0..if (at + 1).is_multiple_of(SPAN) { self.sums.len() } else { 0 } {
            self.sums[i] = large::reduce_long(self.sums[i]) as u128;
        }
    }

    /// The sum modulo P of the prover with the place i.
    fn over_p(&self, i: usize) -> Six {
        let mut out = Six::default();
        for c in 0..6 {
            out.0[c] = large::reduce_long(self.sums[6 * i + c]);
        }
        out
    }
}

/// For each prover j the sum of the masks of its sketches, with the sign of each pair, as a wire that is read at j.
pub fn masks(
    keys: &Keys,
    q: &Quarrel,
    signers: Set,
    provers: &[usize],
) -> (Zeroizing<Vec<K>>, Zeroizing<Vec<Six>>) {
    let (mut all, mut pieces) =
        (Masks::new(keys, signers, provers), Pieces::new(keys, &sources::name(&q.masks())));
    for at in 0..pieces.sets().len() {
        all.add_set(&mut pieces, at, provers);
    }
    let (z, count) = (K::powers(all.e), provers.len());
    let (mut k, mut p) =
        (Zeroizing::new(Vec::with_capacity(count)), Zeroizing::new(Vec::with_capacity(count)));
    for i in 0..count {
        k.push(K::dot(&z, &all.planes[8 * i..8 * (i + 1)]));
        p.push(all.over_p(i));
    }
    (k, p)
}
