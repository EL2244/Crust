//! The values that the signers deal in round 1, all over B at degree d = f, on groups of a + 1.
//!
//! Parts. Each dealer deals three parts: its owned bits, 5 G plain sharings in G groups of five, and W whole ones. For P
//! drawn bits and E drawn elements of L, G = ceil(P / (5 (T - d))) and W = ceil(51 E / (T - d)). A unit is one run of the
//! wedge dealing, or five runs in the plain part, and a part has ceil(count / w) units for w = C(s, a - 1) and the count
//! of bits, groups or sharings. Units go to calls, which share U. Owned units fill calls of up to 64, and U lists the
//! s = T - d - 2 places after the dealer in cyclic order. Drawn units have T turns. Turn r of a part with Q units takes
//! Q // T units, and one more if r < Q mod T, in calls of up to 12 plain or 64 whole units. Its U begins at the place r,
//! in the whole part at r + Q mod T for the Q of the plain part, and lists s places in cyclic order, where the next place
//! stands in for a dealer among them. Calls follow parts, then turns. In a call of n units after m units of its part,
//! coordinate J of unit l has the number m w + J n + l, and numbers from the count on serve nothing. Run e of unit l
//! lies in lane e n + l.
//!
//! Streams. Stream(dealt-deal; key of G, G, pid | dealer) holds, call by call, five planes of one bit for each lane.
//!
//! The message holds, call by call and coordinate by coordinate of the listing, five planes of one bit for each lane.
//! Then follow the planes 1 to 4 of the values at 0, for the owned bits and then for each of the five members of the
//! groups, each plane in the count of its part. Zeros fill the last byte.
//!
//! Outputs. For o < T - d and dealers at the points x, whole value o W + n is the sum of x^o times sharing n. Drawn bit
//! (5 o + c) G + n sums member e of group n over the dealers and the e for which x^o y^e has bit c.
//!
//! Slices. What j reads of a dealer is its part plus the planes 1 to 4. A coordinate is open to j if j stands in U at an
//! index outside J, and in a drawn call also if j is the next place and the listing is not empty. A slice of owned bits
//! holds plane 0 at the open numbers, then the planes 1 to 4. For drawn values the coordinator forms the outputs on what
//! j reads of all other dealers. The slice of the drawn bits holds plane 0 at the open numbers of each row 5 o + c, then
//! the planes 1 to 4, and that of the whole values holds, plane by plane, the open numbers of each row o. Each slice
//! fills whole bytes.
use super::wire;
use super::wire::Wire;
use crate::Abort;
use crate::dealt::gf;
use crate::dealt::gf::Lanes;
use crate::dealt::gf::SMALL;
use crate::dealt::groups::Groups;
use crate::dealt::wedge::Wedge;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::stream::Four;
use pingo::stream::LANES;
use pingo::stream::Label;
use pingo::stream::WORDS;
use zeroize::Zeroizing;

const OWN: usize = 0;
const PLAIN: usize = 1;
const WHOLE: usize = 2;
/// Runs of a unit, and the most units of a call, for each part.
const MEMBERS: [usize; 3] = [1, SMALL, 1];
const MOST: [usize; 3] = [64, 12, 64];

/// Units that share U.
struct Call {
    part: usize,
    /// The first place of U, in a drawn part.
    turn: usize,
    units: usize,
    /// The number of its first value, and its first bit in a stream.
    first: usize,
    at: usize,
}

impl Call {
    fn lanes(&self) -> usize {
        MEMBERS[self.part] * self.units
    }
}

/// What the row and the layout fix.
pub struct Shape {
    t: usize,
    d: usize,
    a: usize,
    /// Owned bits of a signer, drawn bits and whole values in B.
    values: [usize; 3],
    /// Bits, groups and sharings that a dealer deals.
    counts: [usize; 3],
    sharings: usize,
    listed: usize,
    /// For each index in U, the coordinates that it reads, each with its place in the listing.
    reads: Vec<Vec<(usize, usize, bool)>>,
    calls: Vec<Call>,
    bits: usize,
}

/// One value for each sharing of a dealer: the owned bits, the five members of the groups, and the whole sharings.
struct Dealt(Vec<Wire>);

/// A dealer's message as all may read it.
pub struct Listed {
    listing: Vec<Vec<Lanes>>,
    off: Dealt,
}

/// Outputs by row.
struct Mixed {
    plain: Vec<Wire>,
    whole: Vec<Wire>,
}

/// A signer's points.
pub struct Points {
    /// Of the bits of each owner.
    pub owned: Vec<Wire>,
    /// Of the drawn bits.
    pub plain: Wire,
    /// Of the whole values.
    pub whole: Wire,
}

/// Spans of numbers, each with its first number and its length.
type Spans = Vec<(usize, usize)>;

fn total(spans: &Spans) -> usize {
    let mut out = 0;
    for i in 0..spans.len() {
        out += spans[i].1;
    }
    out
}

impl Shape {
    /// For T signers, f, a and the counts of owned bits, drawn bits and whole values.
    pub fn new(t: usize, d: usize, a: usize, values: [usize; 3]) -> Shape {
        let counts = [values[OWN], values[PLAIN].div_ceil(SMALL * (t - d)), values[WHOLE].div_ceil(t - d)];
        let (reads, calls) = (Vec::new(), Vec::new());
        let mut s = Shape { t, d, a, values, counts, sharings: 0, listed: 0, reads, calls, bits: 0 };
        let one = s.wedge(OWN, 0, 0);
        (s.sharings, s.listed) = (one.sharings(), one.listed());
        for i in 0..t - d - 2 {
            s.reads.push(one.reads(i + 1));
        }
        let mut shift = 0;
        for part in 0..3 {
            let (units, turns) = (counts[part].div_ceil(s.sharings), if part == OWN { 1 } else { t });
            let mut done = 0;
            for r in 0..turns {
                let mut left = units / turns + usize::from(r < units % turns);
                while left > 0 {
                    let (here, turn) = (left.min(MOST[part]), (r + shift) % t);
                    s.calls.push(Call { part, turn, units: here, first: done * s.sharings, at: s.bits });
                    s.bits += SMALL * MEMBERS[part] * here;
                    done += here;
                    left -= here;
                }
            }
            shift = units % turns;
        }
        s
    }

    /// U for a dealer in a turn of a part.
    fn readers(&self, part: usize, turn: usize, dealer: usize) -> Vec<usize> {
        let (s, first) = (self.t - self.d - 2, if part == OWN { dealer + 1 } else { turn });
        let mut u = Vec::with_capacity(s);
        for i in 0..s {
            let place = (first + i) % self.t;
            u.push(if place == dealer { (first + s) % self.t } else { place });
        }
        u
    }

    fn wedge(&self, part: usize, turn: usize, dealer: usize) -> Wedge<Lanes> {
        Wedge::new(self.t, dealer, self.d, self.a, &self.readers(part, turn, dealer))
    }

    fn zero(&self) -> Dealt {
        let mut out = Vec::with_capacity(7);
        for part in 0..3 {
            for _ in 0..MEMBERS[part] {
                out.push(Wire::zero(self.counts[part].div_ceil(64)));
            }
        }
        Dealt(out)
    }

    /// The span of coordinate J of a call, cut at the count of its part.
    fn span(&self, call: &Call, coordinate: usize) -> (usize, usize) {
        let from = call.first + coordinate * call.units;
        (from, call.units.min(self.counts[call.part].saturating_sub(from)))
    }

    /// Adds the lanes of a coordinate to the values of its numbers.
    fn scatter(&self, call: &Call, coordinate: usize, x: &Lanes, to: &mut Dealt) {
        let (from, count) = self.span(call, coordinate);
        for e in 0..MEMBERS[call.part] {
            let wire = &mut to.0[[0, 1, 6][call.part] + e];
            let words = wire.words();
            for c in 0..SMALL {
                let field = (x[c] >> (e * call.units)) & wire::low(count);
                wire::add(&mut wire.0[c * words..(c + 1) * words], from, field);
            }
        }
    }

    fn scatter_all(&self, call: &Call, x: &[Lanes], to: &mut Dealt) {
        for coordinate in 0..x.len() {
            self.scatter(call, coordinate, &x[coordinate], to);
        }
    }

    /// The numbers of a part that are open to j. dealer counts in the owned part only.
    fn open(&self, part: usize, dealer: usize, j: usize) -> Spans {
        let mut out = Vec::new();
        for m in 0..self.calls.len() {
            let call = &self.calls[m];
            let next = (call.turn + self.t - self.d - 2) % self.t;
            if call.part == part && part != OWN && j == next {
                for coordinate in 0..if self.listed > 0 { self.sharings } else { 0 } {
                    out.push(self.span(call, coordinate));
                }
            } else if call.part == part {
                let u = self.readers(part, call.turn, if part == OWN { dealer } else { next });
                for i in 0..u.len() {
                    for n in 0..if u[i] == j { self.reads[i].len() } else { 0 } {
                        out.push(self.span(call, self.reads[i][n].0));
                    }
                }
            }
        }
        out
    }

    /// The same in each row of a drawn part, cut at the count of values.
    fn open_rows(&self, part: usize, j: usize) -> Spans {
        let (row, mut out) = (self.open(part, 0, j), Vec::new());
        for r in 0..MEMBERS[part] * (self.t - self.d) {
            for i in 0..row.len() {
                let from = r * self.counts[part] + row[i].0;
                out.push((from, row[i].1.min(self.values[part].saturating_sub(from))));
            }
        }
        out
    }

    /// The open numbers of the slices of j: one list for each owner, then those of both drawn parts.
    fn slices(&self, j: usize) -> Vec<Spans> {
        let mut out = Vec::with_capacity(self.t + 2);
        for i in 0..self.t {
            out.push(if i == j { Vec::new() } else { self.open(OWN, i, j) });
        }
        out.push(self.open_rows(PLAIN, j));
        out.push(self.open_rows(WHOLE, j));
        out
    }

    /// Bits of a slice.
    fn slice_bits(&self, part: usize, open: &Spans) -> usize {
        if part == WHOLE { SMALL * total(open) } else { total(open) + 4 * self.values[part] }
    }

    fn pack(&self, part: usize, open: &Spans, x: &Wire, out: &mut Vec<u8>) {
        let bits = self.slice_bits(part, open);
        let (mut s, mut at) = (vec![0u64; bits.div_ceil(64)], 0);
        for c in 0..SMALL {
            if c == 0 || part == WHOLE {
                for i in 0..open.len() {
                    wire::add_span(&mut s, at, x.plane(c), open[i].0, open[i].1);
                    at += open[i].1;
                }
            } else {
                wire::add_span(&mut s, at, x.plane(c), 0, self.values[part]);
                at += self.values[part];
            }
        }
        wire::put(&s, bits, out);
    }

    /// Adds a slice to points.
    fn unpack(&self, part: usize, open: &Spans, bytes: &[u8], x: &mut Wire) -> Result<(), Abort> {
        let (s, words, mut at) = (wire::take(bytes, self.slice_bits(part, open))?, x.words(), 0);
        for c in 0..SMALL {
            let plane = &mut x.0[c * words..(c + 1) * words];
            if c == 0 || part == WHOLE {
                for i in 0..open.len() {
                    wire::add_span(plane, open[i].0, &s, at, open[i].1);
                    at += open[i].1;
                }
            } else {
                wire::add_span(plane, 0, &s, at, self.values[part]);
                at += self.values[part];
            }
        }
        Ok(())
    }

    fn rows(&self) -> Mixed {
        let mut out = Mixed { plain: Vec::new(), whole: Vec::new() };
        for _ in 0..self.t - self.d {
            for _ in 0..SMALL {
                out.plain.push(Wire::zero(self.counts[PLAIN].div_ceil(64)));
            }
            out.whole.push(Wire::zero(self.counts[WHOLE].div_ceil(64)));
        }
        out
    }

    /// Adds the drawn parts of one dealer to the outputs.
    fn mix(&self, dealer: usize, x: &Dealt, to: &mut Mixed) {
        let mut power = 1;
        for o in 0..self.t - self.d {
            for e in 0..SMALL {
                for c in 0..SMALL {
                    if (gf::mul(power, 1 << e) >> c) & 1 == 1 {
                        to.plain[SMALL * o + c].add(&x.0[1 + e]);
                    }
                }
            }
            to.whole[o].add_scaled(&x.0[6], power);
            power = gf::mul(power, dealer as u8 + 1);
        }
    }

    /// The rows one after the other.
    fn joined(&self, part: usize, rows: &[Wire]) -> Wire {
        let mut out = Wire::zero((rows.len() * self.counts[part]).div_ceil(64));
        for r in 0..rows.len() {
            out.add_span(r * self.counts[part], &rows[r], 0, self.counts[part]);
        }
        out
    }

    fn message_bits(&self) -> usize {
        self.listed * self.bits + 4 * (self.counts[OWN] + SMALL * self.counts[PLAIN])
    }

    /// Bytes of a dealer's message.
    pub fn message_len(&self) -> usize {
        self.message_bits().div_ceil(8)
    }

    fn write(&self, listed: &Listed, out: &mut Vec<u8>) {
        let (mut s, mut at) = (vec![0u64; self.message_bits().div_ceil(64)], 0);
        for m in 0..self.calls.len() {
            let lanes = self.calls[m].lanes();
            for i in 0..self.listed * SMALL {
                wire::add(&mut s, at, listed.listing[m][i / SMALL][i % SMALL] & wire::low(lanes));
                at += lanes;
            }
        }
        for i in 0..6 {
            let count = self.counts[if i == 0 { OWN } else { PLAIN }];
            for c in 1..SMALL {
                wire::add_span(&mut s, at, listed.off.0[i].plane(c), 0, count);
                at += count;
            }
        }
        wire::put(&s, at, out);
    }

    /// Reads a dealer's message.
    pub fn read(&self, bytes: &[u8]) -> Result<Listed, Abort> {
        let (s, mut at) = (wire::take(bytes, self.message_bits())?, 0);
        let mut out = Listed { listing: Vec::with_capacity(self.calls.len()), off: self.zero() };
        for m in 0..self.calls.len() {
            let (lanes, mut listing) = (self.calls[m].lanes(), vec![[0u64; SMALL]; self.listed]);
            for i in 0..self.listed * SMALL {
                listing[i / SMALL][i % SMALL] = wire::word(&s, at) & wire::low(lanes);
                at += lanes;
            }
            out.listing.push(listing);
        }
        for i in 0..6 {
            let (count, words) = (self.counts[if i == 0 { OWN } else { PLAIN }], out.off.0[i].words());
            for c in 1..SMALL {
                wire::add_span(&mut out.off.0[i].0[c * words..(c + 1) * words], 0, &s, at, count);
                at += count;
            }
        }
        Ok(out)
    }

    /// What each place reads of a dealer, in the parts below a number.
    fn reads(&self, dealer: usize, listed: &Listed, parts: usize) -> Vec<Dealt> {
        let mut out = Vec::with_capacity(self.t);
        for _ in 0..self.t {
            let mut x = self.zero();
            for i in 0..6 {
                x.0[i].add(&listed.off.0[i]);
            }
            out.push(x);
        }
        for m in 0..self.calls.len() {
            let call = &self.calls[m];
            if call.part < parts {
                let u = self.readers(call.part, call.turn, dealer);
                for i in 0..u.len() {
                    for n in 0..self.reads[i].len() {
                        let (coordinate, place, _) = self.reads[i][n];
                        self.scatter(call, coordinate, &listed.listing[m][place], &mut out[u[i]]);
                    }
                }
            }
        }
        out
    }

    /// The slices of each place, from the messages of all dealers.
    pub fn relay(&self, listed: &[Listed]) -> Vec<Vec<u8>> {
        let (mut out, mut mixed, mut open) = (vec![Vec::new(); self.t], Vec::new(), Vec::new());
        for j in 0..self.t {
            mixed.push(self.rows());
            open.push(self.slices(j));
        }
        for i in 0..self.t {
            let reads = self.reads(i, &listed[i], 3);
            for j in 0..self.t {
                if j != i {
                    self.pack(OWN, &open[j][i], &reads[j].0[0], &mut out[j]);
                    self.mix(i, &reads[j], &mut mixed[j]);
                }
            }
        }
        for j in 0..self.t {
            self.pack(PLAIN, &open[j][self.t], &self.joined(PLAIN, &mixed[j].plain), &mut out[j]);
            self.pack(WHOLE, &open[j][self.t + 1], &self.joined(WHOLE, &mixed[j].whole), &mut out[j]);
        }
        out
    }

    /// The streams of a dealer on the listed sets of receivers, one after the other.
    fn streams(&self, keys: &Groups, pid: &Digest, dealer: usize, sets: &[u32]) -> Zeroizing<Vec<u64>> {
        let (words, mut input) = (self.bits.div_ceil(64), pid.to_vec());
        input.extend_from_slice(&number(keys.set[dealer]));
        let (on, mut four) = (Label::new("pingo/dealt-deal").on(&input), Four::idle());
        let mut out = Zeroizing::new(vec![0u64; sets.len() * words]);
        for from in (0..sets.len()).step_by(LANES) {
            let mut g = [0u32; LANES];
            for l in 0..LANES {
                g[l] = sets[(from + l).min(sets.len() - 1)] | 1 << dealer;
            }
            let seeds = [keys.seed(g[0]), keys.seed(g[1]), keys.seed(g[2]), keys.seed(g[3])];
            let names = [keys.parties(g[0]), keys.parties(g[1]), keys.parties(g[2]), keys.parties(g[3])];
            four.start(&on, seeds, names);
            for first in (0..words).step_by(WORDS) {
                let block = four.block();
                for l in 0..LANES.min(sets.len() - from) {
                    for w in 0..WORDS.min(words - first) {
                        out[(from + l) * words + first + w] = block[w][l];
                    }
                }
            }
        }
        out
    }

    /// The values of a call in each stream.
    fn values(&self, call: &Call, streams: &[u64]) -> Zeroizing<Vec<Lanes>> {
        let (words, lanes) = (self.bits.div_ceil(64), call.lanes());
        let mut out = Zeroizing::new(vec![[0u64; SMALL]; streams.len() / words]);
        for i in 0..out.len() {
            let s = &streams[i * words..(i + 1) * words];
            for c in 0..SMALL {
                out[i][c] = wire::word(s, call.at + c * lanes) & wire::low(lanes);
            }
        }
        out
    }

    /// The own dealing: listing, values at 0 and own points.
    fn deal(&self, keys: &Groups, pid: &Digest) -> (Vec<Vec<Lanes>>, Dealt, Dealt) {
        let (me, mut listing) = (keys.me, Vec::with_capacity(self.calls.len()));
        let streams = self.streams(keys, pid, me, &self.wedge(OWN, 0, me).sets());
        let (mut zero, mut own) = (self.zero(), self.zero());
        for m in 0..self.calls.len() {
            let call = &self.calls[m];
            let (wedge, w) = (self.wedge(call.part, call.turn, me), self.values(call, &streams));
            listing.push(wedge.list(&w));
            if call.part != WHOLE {
                self.scatter_all(call, &Zeroizing::new(wedge.value(None, &w)), &mut zero);
            }
            self.scatter_all(call, &Zeroizing::new(wedge.value(Some(me), &w)), &mut own);
        }
        (listing, zero, own)
    }

    /// The drafts on the dealing of another signer.
    fn drafts(&self, keys: &Groups, pid: &Digest, dealer: usize) -> Dealt {
        let streams = self.streams(keys, pid, dealer, &self.wedge(OWN, 0, dealer).sets_of(keys.me));
        let mut out = self.zero();
        for m in 0..self.calls.len() {
            let call = &self.calls[m];
            let (wedge, w) = (self.wedge(call.part, call.turn, dealer), self.values(call, &streams));
            self.scatter_all(call, &Zeroizing::new(wedge.draft(keys.me, &w)), &mut out);
        }
        out
    }

    /// Round 1: appends the message. It gives the points before the slices, the own bits, and the slice of these bits
    /// for each place. lie names bits that a test adds to the first owned and the first plain value.
    pub fn start(
        &self,
        keys: &Groups,
        pid: &Digest,
        lie: [u8; 2],
        out: &mut Vec<u8>,
    ) -> (Points, Zeroizing<Vec<u64>>, Vec<Vec<u8>>) {
        let (listing, mut off, mut own) = self.deal(keys, pid);
        let bits = Zeroizing::new(off.0[0].plane(0).to_vec());
        for i in 0..6 {
            let words = off.0[i].words();
            off.0[i].0[..words].fill(0);
            for c in 1..if i < 2 { SMALL } else { 0 } {
                off.0[i].0[c * words] ^= ((lie[i] >> c) & 1) as u64;
            }
            ct::open_slice(&off.0[i].0);
            own.0[i].add(&off.0[i]);
        }
        for m in 0..listing.len() {
            ct::open_slice(&listing[m]);
        }
        let listed = Listed { listing, off };
        self.write(&listed, out);
        let (reads, mut given) = (self.reads(keys.me, &listed, 1), vec![Vec::new(); self.t]);
        let (mut owned, mut mixed) = (Vec::with_capacity(self.t), self.rows());
        self.mix(keys.me, &own, &mut mixed);
        for j in 0..self.t {
            if j == keys.me {
                owned.push(own.0[0].copy());
            } else {
                self.pack(OWN, &self.open(OWN, keys.me, j), &reads[j].0[0], &mut given[j]);
                let drafts = self.drafts(keys, pid, j);
                self.mix(j, &drafts, &mut mixed);
                owned.push(drafts.0[0].copy());
            }
        }
        let (plain, whole) = (self.joined(PLAIN, &mixed.plain), self.joined(WHOLE, &mixed.whole));
        (Points { owned, plain, whole }, bits, given)
    }

    /// Adds the slices to the points of the place me, and gives the slice of each owner as it came.
    pub fn take(&self, me: usize, bytes: &[u8], points: &mut Points) -> Result<Vec<Vec<u8>>, Abort> {
        let (open, mut at, mut cuts) = (self.slices(me), 0, Vec::with_capacity(self.t + 3));
        for i in 0..self.t + 2 {
            cuts.push(at);
            at +=
                if i == me { 0 } else { self.slice_bits(i.saturating_sub(self.t - 1), &open[i]).div_ceil(8) };
        }
        cuts.push(at);
        if at != bytes.len() {
            return Err(Abort::Malformed);
        }
        let (mut taken, mut fine) = (Vec::with_capacity(self.t), true);
        for i in 0..self.t {
            taken.push(bytes[cuts[i]..cuts[i + 1]].to_vec());
            fine &= i == me || self.unpack(OWN, &open[i], &taken[i], &mut points.owned[i]).is_ok();
        }
        let t = self.t;
        self.unpack(PLAIN, &open[t], &bytes[cuts[t]..cuts[t + 1]], &mut points.plain)?;
        self.unpack(WHOLE, &open[t + 1], &bytes[cuts[t + 1]..], &mut points.whole)?;
        if fine { Ok(taken) } else { Err(Abort::Malformed) }
    }
}
