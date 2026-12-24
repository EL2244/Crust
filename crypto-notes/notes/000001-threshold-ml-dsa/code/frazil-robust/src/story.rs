//! The public side of a list, which signers and the coordinator write alike: items, digests, open elements, pads,
//! tags, weights and sketches.
use crate::Abort;
use crate::Group;
use crate::Profile;
use crate::items::Source;
use crate::items::Told;
use crate::letter::Reader;
use frazil::items::MOST;
use frazil::profile::MOST_POSITIONS;
use frazil::sources::Want;
use mldsa::Stream;
use seed_engine::Set;
use seed_engine::firm::tally::Birth;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::large;
use seed_engine::large::Six;
use seed_engine::program::Ring;
use seed_engine::wire;
use zeroize::Zeroize;

/// The uses of pads.
pub const COIN: u8 = 0;
pub const KEYS: u8 = 1;
pub const KEEPERS: u8 = 2;
pub const BODY: u8 = 3;
pub const MASK: u8 = 4;
/// Bytes of a tag, and the kind of that on a chain. Those on keys have the kinds 0 and 1.
pub const TAG: usize = 16;
pub const CHAIN: u8 = 2;

/// The rings of sketches, and the bytes of a sketch in each.
pub const RINGS: [Ring; 2] = [Ring::K, Ring::Large6];
pub const SKETCH_BYTES: [usize; 2] = [32, Six::BYTES];
/// Bytes of a masked position in a case.
const POSITION: usize = 53;

/// An item: the number of its source in the story, and its index.
pub type Item = (usize, usize);

/// A position, with the public terms of its items.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Position {
    pub attempt: Item,
    pub kit: Item,
    /// e_u.
    pub shown: Vec<u32>,
    pub told: Told,
}

/// A message after List: its digest, the positions that it masks and those whose bodies it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub d: Digest,
    pub masked: usize,
    pub released: usize,
}

/// A list so far.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Story {
    pub signers: Set,
    pub sources: Vec<Source>,
    pub coin: Item,
    pub positions: Vec<Position>,
    /// d_1, and the reported coin.
    pub first: Digest,
    pub shown: Vec<u8>,
    pub steps: Vec<Step>,
    /// The hash of the challenge of each masked position, and the reported number of each released one.
    pub hashes: Vec<[u8; 48]>,
    pub numbers: Vec<u64>,
}

/// Open elements under one stream of pads for each pair. For keepers, end is the first position after their Release.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bunch {
    pub d: Digest,
    pub kind: u8,
    pub position: usize,
    pub end: usize,
    pub count: usize,
}

/// Values for all open elements, in the order of their bunches, over K and modulo P.
#[derive(Clone, Default)]
pub struct Open {
    pub k: Vec<K>,
    pub p: Vec<Six>,
}

impl Drop for Open {
    fn drop(&mut self) {
        self.k.zeroize();
        self.p.zeroize();
    }
}

/// What names a dispute: the digest of the last message, the height and the digest of all open elements.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Quarrel {
    pub d: Digest,
    pub height: usize,
    pub dl: Digest,
}

/// A tag.
pub fn tag(d: &Digest, position: usize, j: usize, kind: u8, key: &[u8]) -> [u8; TAG] {
    let mut out = [0; TAG];
    hash::oracle("frazil-robust/tag", &[d, &[position as u8, j as u8, kind], key]).squeeze(&mut out);
    out
}

/// The stream of pads of a pair.
pub fn pads(
    layer: &Key,
    kid: &Digest,
    (d, kind, position): (&Digest, u8, usize),
    j: usize,
    l: usize,
) -> Stream {
    let ends = if j < l { [j as u8, l as u8] } else { [l as u8, j as u8] };
    hash::prf(layer, "frazil/pad", &[kid, d, &[kind, position as u8], &ends])
}

/// The weights of (Z1), one for each bundle.
pub fn bundle_weights(group: &Group, d: &Digest, position: usize, late: &[u8]) -> Vec<F> {
    let (mut s, mut out) =
        (hash::oracle("frazil-robust/sums", &[&[1], d, &[position as u8], late]), Vec::new());
    for _ in 0..group.profile.bundles() {
        out.push(F::draw(&mut s));
    }
    out
}

/// W_s for each lane, from the values or points of all places.
pub fn lane_sums(group: &Group, weights: &[F], places: &[u32]) -> Vec<F> {
    let (lanes, mut out) = (group.profile.lanes(), vec![F::ZERO; group.profile.lanes()]);
    for i in 0..places.len() {
        out[i % lanes] = out[i % lanes].plus(&weights[i / lanes].scale(places[i]));
    }
    out
}

impl Step {
    /// Appends its open elements, after these counts of masked and released positions.
    fn bunches(&self, p: &Profile, (masked, released): (usize, usize), height: usize, out: &mut Vec<Bunch>) {
        let (d, end) = (self.d, released + self.released);
        if released == 0 && end > 0 {
            out.push(Bunch { d, kind: KEYS, position: 0, end: 0, count: p.t });
        }
        if end > released {
            out.push(Bunch { d, kind: KEEPERS, position: released, end, count: p.f + 1 });
        }
        for position in released..end.min(height) {
            out.push(Bunch { d, kind: BODY, position, end: 0, count: p.t });
        }
        for position in masked..masked + self.masked {
            out.push(Bunch { d, kind: MASK, position, end: 0, count: 1 });
        }
    }
}

impl Story {
    /// An empty story.
    pub fn new(signers: Set) -> Story {
        let (sources, positions, shown, steps) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (hashes, numbers) = (Vec::new(), Vec::new());
        Story { signers, sources, coin: (0, 0), positions, first: [0; 64], shown, steps, hashes, numbers }
    }

    /// The digest of the last message.
    pub fn d(&self) -> Digest {
        if self.steps.is_empty() { self.first } else { self.steps[self.steps.len() - 1].d }
    }

    /// The digest under which the body of a position was sent.
    pub fn sent_under(&self, position: usize) -> Option<Digest> {
        let (mut end, mut out) = (0, None);
        for s in 0..self.steps.len() {
            end += self.steps[s].released;
            if out.is_none() && position < end {
                out = Some(self.steps[s].d);
            }
        }
        out
    }

    /// The number of a source, which joins the story if it is new.
    pub fn source(&mut self, source: &Source) -> usize {
        let mut at = 0;
        while at < self.sources.len() && self.sources[at].rid != source.rid {
            at += 1;
        }
        if at == self.sources.len() {
            self.sources.push(source.clone());
        }
        at
    }

    /// The open elements of one signer at a height.
    pub fn bunches(&self, group: &Group, height: usize) -> Vec<Bunch> {
        let (mut masked, mut released, mut out) = (0, 0, Vec::new());
        out.push(Bunch { d: self.first, kind: COIN, position: 0, end: 0, count: 2 });
        for s in 0..self.steps.len() {
            self.steps[s].bunches(&group.profile, (masked, released), height, &mut out);
            masked += self.steps[s].masked;
            released += self.steps[s].released;
        }
        out
    }

    /// The case of a dispute less its first byte: all that a holder reads.
    pub fn encode(&self, q: &Quarrel) -> Vec<u8> {
        let mut out = self.signers.to_le_bytes().to_vec();
        out.extend_from_slice(&q.d);
        out.extend_from_slice(&q.dl);
        let counts = [q.height, self.sources.len(), self.steps.len(), self.coin.0, self.coin.1];
        for i in 0..counts.len() {
            out.push(counts[i] as u8);
        }
        for i in 0..self.sources.len() {
            out.extend_from_slice(&self.sources[i].birth.encode());
        }
        for s in 0..self.steps.len() {
            out.extend_from_slice(&[self.steps[s].masked as u8, self.steps[s].released as u8]);
        }
        for i in 0..self.hashes.len() {
            let (attempt, kit) = (self.positions[i].attempt, self.positions[i].kit);
            out.extend_from_slice(&[
                attempt.0 as u8,
                attempt.1 as u8,
                kit.0 as u8,
                kit.1 as u8,
                (kit.1 >> 8) as u8,
            ]);
            out.extend_from_slice(&self.hashes[i]);
        }
        wire::put_wide(&mut out, &self.numbers, 49);
        out
    }

    /// Takes the next source, and tells whether its preparers hold the signers.
    fn take_source(&mut self, group: &Group, b: &[u8], r: &mut Reader) -> Result<bool, Abort> {
        let source = Source::new(group, Birth::decode(&group.kid, &group.setup, r.take(b, Source::BYTES)?)?)?;
        let among = self.signers & !source.preparers() == 0;
        self.sources.push(source);
        Ok(among)
    }

    /// The same for count sources, up to the first refusal.
    fn take_sources(&mut self, group: &Group, b: &[u8], r: &mut Reader, count: usize) -> Result<bool, Abort> {
        let (mut good, mut fault) = (true, None);
        for _ in 0..count {
            if fault.is_none() {
                match self.take_source(group, b, r) {
                    Ok(among) => good &= among,
                    Err(why) => fault = Some(why),
                }
            }
        }
        match fault {
            Some(why) => Err(why),
            None => Ok(good),
        }
    }

    /// Takes the counts of all steps. It gives the masked and the released positions, and whether the counts fit.
    fn take_steps(&mut self, b: &[u8]) -> (usize, usize, bool) {
        let (mut all, mut waits, mut good) = (0, 0, true);
        for s in 0..b.len() / 2 {
            let (masked, released) = (b[2 * s] as usize, b[2 * s + 1] as usize);
            good &= (released == waits) & (masked + released > 0);
            all += masked;
            waits = masked;
            self.steps.push(Step { d: [0; 64], masked, released });
        }
        (all, all - waits, good)
    }

    /// Takes a position with the hash of its challenge, and tells whether the sources have its items.
    fn take_position(&mut self, b: &[u8]) -> bool {
        let (attempt, kit) =
            ((b[0] as usize, b[1] as usize), (b[2] as usize, b[3] as usize + 256 * b[4] as usize));
        let (mut hash, sources) = ([0; 48], self.sources.len());
        hash.copy_from_slice(&b[5..]);
        let first = attempt.0 < sources && attempt.1 < self.sources[attempt.0].order.attempts;
        let second = kit.0 < sources && kit.1 < self.sources[kit.0].order.kits;
        self.positions.push(Position { attempt, kit, shown: Vec::new(), told: Told::default() });
        self.hashes.push(hash);
        first & second
    }

    /// The same for all positions.
    fn take_positions(&mut self, b: &[u8]) -> bool {
        let mut good = true;
        for i in 0..b.len() / POSITION {
            good &= self.take_position(&b[POSITION * i..POSITION * (i + 1)]);
        }
        good
    }

    /// Whether the sources have the coin.
    fn has_coin(&self) -> bool {
        let (at, index) = self.coin;
        at < self.sources.len() && index < self.sources[at].order.coins.min(MOST[2])
    }

    /// From these bytes, with no digest of a step and no public term.
    pub fn decode(group: &Group, b: &[u8]) -> Result<(Story, Quarrel), Abort> {
        let (p, mut r) = (&group.profile, Reader(0));
        let (signers, d, dl) = (r.number(b, 4)? as Set, r.digest(b)?, r.digest(b)?);
        let (height, sources, steps) = (r.number(b, 1)?, r.number(b, 1)?, r.number(b, 1)?);
        let (coin, mut out) = ((r.number(b, 1)?, r.number(b, 1)?), Story::new(signers));
        out.coin = coin;
        let sizes = (signers.count_ones() as usize == p.t) & (sources <= 2 * MOST_POSITIONS + 1);
        let among = out.take_sources(group, b, &mut r, sources)?;
        let (masked, released, counts) = out.take_steps(r.take(b, 2 * steps)?);
        let within = (masked <= MOST_POSITIONS) & (height <= released);
        let good = sizes & among & counts & within & out.has_coin();
        let items = out.take_positions(r.take(b, POSITION * masked * good as usize)?);
        if !good || !items {
            return Err(Abort::Order);
        }
        out.numbers = large::take(r.rest(b), released)?;
        Ok((out, Quarrel { d, height, dl }))
    }
}

/// Whether elements of this kind lie modulo P.
pub fn over_p(kind: u8) -> bool {
    kind == KEEPERS || kind == MASK
}

/// The counts of open elements over K and modulo P.
pub fn counts(bunches: &[Bunch]) -> [usize; 2] {
    let mut out = [0; 2];
    for i in 0..bunches.len() {
        out[over_p(bunches[i].kind) as usize] += bunches[i].count;
    }
    out
}

/// No element of any use.
pub fn unsent() -> [Open; 5] {
    [Open::default(), Open::default(), Open::default(), Open::default(), Open::default()]
}

impl Open {
    /// Appends the elements of a bunch that went out in the clear, after at earlier ones of its kind.
    pub fn add(&mut self, sent: &Open, b: &Bunch, at: usize) {
        if over_p(b.kind) {
            self.p.extend_from_slice(&sent.p[at..at + b.count]);
        } else {
            self.k.extend_from_slice(&sent.k);
        }
    }

    /// Appends the next value of a stream, for an element of this kind.
    fn draw(&mut self, kind: u8, s: &mut Stream) {
        match kind {
            KEEPERS => self.p.push(Six::draw(s)),
            MASK => self.p.push(Six::embed(large::draw(s))),
            _ => self.k.push(K::draw(s)),
        }
    }

    /// The same for all elements of a bunch.
    fn fill(&mut self, b: &Bunch, mut s: Stream) {
        for _ in 0..b.count {
            self.draw(b.kind, &mut s);
        }
    }

    /// The pads of a pair on all these elements. The caller wipes the stack.
    pub fn pads(layer: &Key, kid: &Digest, bunches: &[Bunch], j: usize, l: usize) -> Open {
        let sizes = counts(bunches);
        let mut out = Open { k: Vec::with_capacity(sizes[0]), p: Vec::with_capacity(sizes[1]) };
        for i in 0..bunches.len() {
            let b = &bunches[i];
            out.fill(b, pads(layer, kid, (&b.d, b.kind, b.position), j, l));
        }
        out
    }

    /// The sums under weights.
    pub fn under(&self, weights: &Open) -> (K, Six) {
        let mut p = Six::default();
        for i in 0..self.p.len() {
            p = p.plus(&self.p[i].times(&weights.p[i]));
        }
        (K::dot(&self.k, &weights.k), p)
    }

    /// Appends all values.
    pub fn put(&self, out: &mut Vec<u8>) {
        for i in 0..self.k.len() {
            self.k[i].encode(out);
        }
        for i in 0..self.p.len() {
            self.p[i].encode(out);
        }
    }
}

impl Quarrel {
    /// The weights, one for each open element.
    pub fn weights(&self, counts: [usize; 2]) -> Open {
        let mut s = hash::oracle("frazil-robust/weights", &[&self.d, &[self.height as u8], &self.dl]);
        let mut out = Open::default();
        for _ in 0..counts[0] {
            out.k.push(K::draw(&mut s));
        }
        for _ in 0..counts[1] {
            out.p.push(Six::draw(&mut s));
        }
        out
    }

    /// The name that stands for rid in the stream of the masks of sketches.
    pub fn masks(&self) -> Digest {
        hash::digest("frazil-robust/sketch", &[&self.d, &[self.height as u8], &self.dl])
    }

    /// The mask of a pair in slot 0, over K (ring 0) or modulo P (ring 1).
    pub fn mask(j: usize, l: usize, ring: usize) -> Want {
        let (low, high) = if j < l { (j, l) } else { (l, j) };
        Want { block: 5 * (32 * low + high) + 2 * ring, slot: 0, owner: 1 << j | 1 << l }
    }

    /// The parts of this digest that a party reads, all of them under the rule.
    pub fn seen(&self, count: usize, whole: bool) -> (Quarrel, usize) {
        if whole { (*self, count) } else { (Quarrel { d: [0; 64], height: 0, dl: self.dl }, 0) }
    }

    /// The digest on which the ends j < l sign a sketch in a ring with this count of elements.
    pub fn digest(&self, kid: &Digest, (j, l): (usize, usize), ring: usize, count: usize) -> Digest {
        let (head, tail) = ([j as u8, l as u8, ring as u8], [self.height as u8]);
        let count = (count as u16).to_le_bytes();
        hash::digest("frazil-robust/pair", &[kid, &head, &self.d, &tail, &self.dl, &count])
    }
}
