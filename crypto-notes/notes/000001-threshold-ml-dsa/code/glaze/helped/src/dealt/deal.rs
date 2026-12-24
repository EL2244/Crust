//! The deals of section 3.1 of proofs/pingo-wider-check.md, with their trees.
//!
//! A deal has the *label* pid (64 bytes), the dealer's party number (2), a byte for the use and the block (2, zero for a
//! deal of the pool). It holds sharings in F_p at the degree f and at most 64 sharings in B at the degree
//! T - 1 - floor((T - 1) / 2). For each field, with s = T - degree - 2, U lists the s places that follow the dealer in
//! cyclic order, and runs(count, s, a) gives the runs of wedge.rs: at a = 1 or a = s + 1 one run for each sharing, and
//! else n runs on sets of a receivers, then the runs for the rest at a - 1. Here n is count / C(s, a - 1) rounded down or
//! up, whichever lists fewer values in all, and up at a tie. Sharings are numbered run by run and then by coordinate,
//! and those from the count on serve nothing.
//!
//! A group of the dealer and a set B has one stream for each field: Stream("pingo/dealt-mask"; its seed, its parties,
//! label, a byte for the field, 0 for F_p and 1 for B, and a byte for the degree). In F_p the n-th word of 10 bytes that
//! lies below p is w_B for the n-th run of this size. In B bit n of the c-th word of 8 bytes, for c below 5, is bit c of
//! w_B for the n-th run of this size.
//!
//! The *listing* holds the listed values of all runs in order: those in F_p in 10 bytes each, then those in B in 5 bits
//! each, low bit first, with zero fill. The *part* of a member of U holds, in the same form, the listed values that it
//! reads, by the sharings below the count whose coordinate lacks its index. Let the *readers* be the longer list U. The
//! leaf of reader number i is H("pingo/dealt-part"; label, its place in 2 bytes, its part), a node is
//! H("pingo/dealt-node"; label, its position in 4 bytes, left, right) in a tree as in pingo, and the *root* is
//! H("pingo/dealt-root"; label, the top of the tree, or 64 zero bytes with no reader). A reader gets its part and then
//! its path of ceil(log2 of the count of readers) digests. The other places get nothing.
use super::fp;
use super::fp::Fp;
use super::gf::Lanes;
use super::gf::SMALL;
use super::groups::Groups;
use super::wedge::Cell;
use super::wedge::Wedge;
use super::wedge::choose;
use crate::Abort;
use pingo::hash;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::stream;
use pingo::stream::Four;
use pingo::stream::LANES;
use pingo::stream::Label;
use pingo::stream::WORDS;
use pingo::tree::depth;
use pingo::wire;
use pingo::wire::Reader;
use zeroize::Zeroize;
use zeroize::Zeroizing;

const DEAL: &str = "pingo/dealt-mask";

/// The values that count sharings list, on sets of at most a receivers.
fn cost(count: usize, s: usize, a: usize) -> usize {
    if count == 0 || a > s {
        return 0;
    }
    let n = first(count, s, a);
    n * choose(s, a) + cost(count.saturating_sub(n * choose(s, a - 1)), s, a - 1)
}

/// The count of runs on sets of exactly a receivers.
fn first(count: usize, s: usize, a: usize) -> usize {
    if a == 1 || a > s {
        return count;
    }
    let batch = choose(s, a - 1);
    let (down, rest) = (count / batch, count % batch);
    if rest > 0 && choose(s, a) <= cost(rest, s, a - 1) { down + 1 } else { down }
}

/// The runs for count sharings: pairs of a size of sets and a count of runs, from the size a down.
pub fn runs(count: usize, s: usize, a: usize) -> Vec<(usize, usize)> {
    let (mut out, mut left) = (Vec::new(), count);
    for size in (1..a + 1).rev() {
        let n = if left > 0 { first(left, s, size) } else { 0 };
        if n > 0 {
            out.push((size, n));
            left = left.saturating_sub(n * choose(s, size - 1));
        }
    }
    out
}

/// The sharings of a deal in one field.
struct Side<C: Cell> {
    count: usize,
    /// The input of its streams.
    input: Vec<u8>,
    /// U.
    readers: Vec<usize>,
    /// The shape of each size of runs, with the count of runs.
    runs: Vec<(Wedge<C>, usize)>,
}

impl<C: Cell> Side<C> {
    fn new(
        t: usize,
        dealer: usize,
        degree: usize,
        a: usize,
        count: usize,
        label: &[u8],
        field: u8,
    ) -> Side<C> {
        let s = t - degree - 2;
        let (mut readers, mut input) = (Vec::with_capacity(s), label.to_vec());
        for i in 0..if count > 0 { s } else { 0 } {
            readers.push((dealer + 1 + i) % t);
        }
        input.push(field);
        input.push(degree as u8);
        let (sizes, mut all) = (runs(count, s, a), Vec::new());
        for i in 0..sizes.len() {
            all.push((Wedge::new(t, dealer, degree, sizes[i].0, &readers), sizes[i].1));
        }
        Side { count, input, readers, runs: all }
    }

    /// All listed values.
    fn listed(&self) -> usize {
        let mut out = 0;
        for i in 0..self.runs.len() {
            out += self.runs[i].1 * self.runs[i].0.listed();
        }
        out
    }

    /// What a place reads: the sharing, the place in the listing and the sign.
    fn reads(&self, p: usize) -> Vec<(usize, usize, bool)> {
        let (mut out, mut sharing, mut listed) = (Vec::new(), 0, 0);
        for i in 0..self.runs.len() {
            let (wedge, reads) = (&self.runs[i].0, self.runs[i].0.reads(p));
            for _ in 0..self.runs[i].1 {
                for r in 0..reads.len() {
                    if sharing + reads[r].0 < self.count {
                        out.push((sharing + reads[r].0, listed + reads[r].1, reads[r].2));
                    }
                }
                sharing += wedge.sharings();
                listed += wedge.listed();
            }
        }
        out
    }
}

/// Starts the streams of up to four groups from a place of a list on. Lanes past the end repeat the last group.
fn start(four: &mut Four, on: &stream::Start, keys: &Groups, sets: &[u32], dealer: usize, from: usize) {
    let mut groups = [0u32; LANES];
    for l in 0..LANES {
        groups[l] = sets[(from + l).min(sets.len() - 1)] | 1 << dealer;
    }
    let seeds = [keys.seed(groups[0]), keys.seed(groups[1]), keys.seed(groups[2]), keys.seed(groups[3])];
    let mut parties = [0u64; LANES];
    for l in 0..LANES {
        let mut left = groups[l];
        while left != 0 {
            parties[l] |= 1 << keys.set[left.trailing_zeros() as usize];
            left &= left - 1;
        }
    }
    four.start(on, seeds, parties);
}

/// Reads count words of 80 bits from one lane into each place from at on, in steps. It says whether all lie below p.
fn cut(words: &[stream::Lanes], lane: usize, count: usize, out: &mut [Fp], at: usize, step: usize) -> bool {
    let mut fine = true;
    for n in 0..count {
        let (w, shift) = (80 * n / 64, 80 * n % 64);
        match Fp::of_word((words[w][lane] as u128 | (words[w + 1][lane] as u128) << 64) >> shift) {
            Some(x) => out[at + n * step] = x,
            None => fine = false,
        }
    }
    fine
}

/// Whether a test asks for the second read.
#[cfg(not(test))]
fn slow() -> bool {
    false
}
#[cfg(test)]
use tests::slow;

/// The values in F_p of the listed sets for count runs, run by run.
fn residues(keys: &Groups, input: &[u8], dealer: usize, sets: &[u32], count: usize) -> Zeroizing<Vec<Fp>> {
    let (on, mut four) = (Label::new(DEAL).on(input), Four::idle());
    let blocks = (80 * count / 64 + 2).div_ceil(WORDS);
    let mut words = Zeroizing::new(vec![[0u64; LANES]; blocks * WORDS]);
    let mut out = Zeroizing::new(vec![Fp::ZERO; count * sets.len()]);
    for from in (0..sets.len()).step_by(LANES) {
        start(&mut four, &on, keys, sets, dealer, from);
        for b in 0..blocks {
            words[b * WORDS..(b + 1) * WORDS].copy_from_slice(four.block());
        }
        for l in 0..LANES.min(sets.len() - from) {
            if slow() || !cut(&words, l, count, &mut out, from + l, sets.len()) {
                let group = sets[from + l] | 1 << dealer;
                let mut s = stream::one(DEAL, keys.seed(group), keys.parties(group), input);
                for n in 0..count {
                    out[from + l + n * sets.len()] = Fp::draw(&mut s);
                }
            }
        }
    }
    out
}

/// The values in B of the listed sets, with one lane for each run.
fn lanes(keys: &Groups, input: &[u8], dealer: usize, sets: &[u32]) -> Zeroizing<Vec<Lanes>> {
    let (on, mut four) = (Label::new(DEAL).on(input), Four::idle());
    let mut out = Zeroizing::new(vec![Lanes::ZERO; sets.len()]);
    for from in (0..sets.len()).step_by(LANES) {
        start(&mut four, &on, keys, sets, dealer, from);
        let block = four.block();
        for l in 0..LANES.min(sets.len() - from) {
            for c in 0..SMALL {
                out[from + l][c] = block[c][l];
            }
        }
    }
    out
}

/// Appends the first count lanes, lane by lane and then cell by cell.
fn spread(cells: &[Lanes], count: usize, out: &mut Vec<u8>) {
    for n in 0..count {
        for j in 0..cells.len() {
            let mut x = 0;
            for c in 0..SMALL {
                x |= (((cells[j][c] >> n) & 1) as u8) << c;
            }
            out.push(x);
        }
    }
}

/// Appends values of five bits.
fn pack(values: &[u8], out: &mut Vec<u8>) {
    let at = out.len();
    out.resize(at + (SMALL * values.len()).div_ceil(8), 0);
    for i in 0..values.len() {
        let (byte, wide) = (at + SMALL * i / 8, (values[i] as u16) << (SMALL * i % 8));
        out[byte] |= wide as u8;
        if SMALL * i % 8 + SMALL > 8 {
            out[byte + 1] |= (wide >> 8) as u8;
        }
    }
}

/// The value number i of five bits.
fn take(bytes: &[u8], i: usize) -> u8 {
    let (byte, shift) = (SMALL * i / 8, SMALL * i % 8);
    let high = if shift + SMALL > 8 { bytes[byte + 1] as u16 } else { 0 };
    ((bytes[byte] as u16 | high << 8) >> shift) as u8 & 31
}

/// Reads count residues.
fn read_residues(r: &mut Reader, count: usize) -> Result<Vec<Fp>, Abort> {
    let bytes = r.take(fp::BYTES * count)?;
    let (mut out, mut fine) = (Vec::with_capacity(count), true);
    for i in 0..count {
        let mut w = [0u8; fp::BYTES];
        w.copy_from_slice(&bytes[fp::BYTES * i..fp::BYTES * (i + 1)]);
        match Fp::decode(&w) {
            Some(x) => out.push(x),
            None => fine = false,
        }
    }
    if fine { Ok(out) } else { Err(Abort::Malformed) }
}

/// Reads count values of five bits.
fn read_small(r: &mut Reader, count: usize) -> Result<Vec<u32>, Abort> {
    wire::unpack(r.take((SMALL * count).div_ceil(8))?, SMALL as u32, count)
}

/// The public shape of a deal.
pub struct Deal {
    /// pid, the dealer's party, the use and the block.
    pub label: Vec<u8>,
    /// The dealer's place.
    pub dealer: usize,
    /// The sharings in F_p.
    pub residues: usize,
    /// The sharings in B.
    pub small: usize,
    t: usize,
    prime: Side<Fp>,
    binary: Side<Lanes>,
}

/// What the dealer computes.
pub struct Made {
    /// The listing.
    pub listing: Vec<u8>,
    /// The root.
    pub root: Digest,
    /// The values at 0 in F_p.
    pub zero: Vec<Fp>,
    /// Its own points in F_p.
    pub own: Vec<Fp>,
    /// Its own points in B.
    pub own_small: Vec<u8>,
}

/// What a receiver computes with no message.
pub struct Drafts {
    me: usize,
    points: Points,
}

/// A receiver's points.
pub struct Points {
    /// In F_p.
    pub residues: Vec<Fp>,
    /// In B.
    pub small: Vec<u8>,
}

impl Drop for Made {
    fn drop(&mut self) {
        self.listing.zeroize();
        self.zero.zeroize();
        self.own.zeroize();
        self.own_small.zeroize();
    }
}

impl Drop for Points {
    fn drop(&mut self) {
        self.residues.zeroize();
        self.small.zeroize();
    }
}

/// Appends values, of which the source is then wiped, up to a count in all.
fn append(out: &mut Vec<Fp>, mut more: Vec<Fp>, count: usize) {
    let room = more.len().min(count - out.len());
    out.extend_from_slice(&more[..room]);
    more.zeroize();
}

impl Deal {
    /// For t places, f, the size a, the pool, the dealer, the use, the block and the counts. It panics unless
    /// 2 f + 1 <= t <= 31, 1 <= a <= f, the dealer is a place and small is at most 64.
    pub fn new(
        t: usize,
        f: usize,
        a: usize,
        pid: &Digest,
        dealer: usize,
        party: usize,
        purpose: u8,
        block: usize,
        residues: usize,
        small: usize,
    ) -> Deal {
        assert!(2 * f < t && t <= 31 && 1 <= a && a <= f && dealer < t && small <= 64);
        let mut label = pid.to_vec();
        label.extend_from_slice(&number(party));
        label.push(purpose);
        label.extend_from_slice(&number(block));
        let half = (t - 1) / 2;
        let prime = Side::new(t, dealer, f, a, residues, &label, 0);
        let binary = Side::new(t, dealer, t - 1 - half, a.min(half), small, &label, 1);
        Deal { label, dealer, residues, small, t, prime, binary }
    }

    /// The longer list U.
    fn readers(&self) -> &[usize] {
        if self.prime.readers.len() >= self.binary.readers.len() {
            &self.prime.readers
        } else {
            &self.binary.readers
        }
    }

    /// The number of a place among the readers.
    fn reader(&self, p: usize) -> Option<usize> {
        let i = (p + self.t - self.dealer - 1) % self.t;
        if p < self.t && i < self.readers().len() { Some(i) } else { None }
    }

    /// Bytes of the listing.
    pub fn listing_len(&self) -> usize {
        fp::BYTES * self.prime.listed() + (SMALL * self.binary.listed()).div_ceil(8)
    }

    /// Bytes of the part and path of a place.
    pub fn part_len(&self, receiver: usize) -> usize {
        if self.reader(receiver).is_none() {
            return 0;
        }
        let (prime, binary) = (self.prime.reads(receiver).len(), self.binary.reads(receiver).len());
        fp::BYTES * prime + (SMALL * binary).div_ceil(8) + 64 * depth(self.readers().len())
    }

    /// The part of a place, from a listing of the right length. It reads no value.
    fn part(&self, p: usize, listing: &[u8]) -> Vec<u8> {
        let (prime, binary) = (self.prime.reads(p), self.binary.reads(p));
        let path = 64 * depth(self.readers().len());
        let mut out = Vec::with_capacity(fp::BYTES * prime.len() + binary.len() + path);
        for r in 0..prime.len() {
            out.extend_from_slice(&listing[fp::BYTES * prime[r].1..fp::BYTES * (prime[r].1 + 1)]);
        }
        let (tail, mut values) =
            (&listing[fp::BYTES * self.prime.listed()..], Vec::with_capacity(binary.len()));
        for r in 0..binary.len() {
            values.push(take(tail, binary[r].1));
        }
        pack(&values, &mut out);
        values.zeroize();
        out
    }

    fn leaf(&self, p: usize, part: &[u8]) -> Digest {
        hash::digest("pingo/dealt-part", &[&self.label, &number(p), part])
    }

    fn node(&self, at: usize, left: &Digest, right: &Digest) -> Digest {
        hash::digest("pingo/dealt-node", &[&self.label, &(at as u32).to_le_bytes(), left, right])
    }

    fn top(&self, top: &Digest) -> Digest {
        hash::digest("pingo/dealt-root", &[&self.label, top])
    }

    /// The parts of the readers in order, and all nodes by position.
    fn tree(&self, listing: &[u8]) -> (Vec<Vec<u8>>, Vec<Digest>) {
        let readers = self.readers();
        let width = 1 << depth(readers.len());
        let (mut parts, mut nodes) = (Vec::with_capacity(readers.len()), vec![[0u8; 64]; 2 * width]);
        for i in 0..readers.len() {
            parts.push(self.part(readers[i], listing));
            nodes[width + i] = self.leaf(readers[i], &parts[i]);
        }
        for at in (1..width).rev() {
            nodes[at] = self.node(at, &nodes[2 * at], &nodes[2 * at + 1]);
        }
        (parts, nodes)
    }

    /// The dealer's side. It panics if the keys are those of another place.
    pub fn make(&self, keys: &Groups) -> Made {
        assert!(keys.me == self.dealer && keys.t() == self.t);
        let mut out = Made {
            listing: Vec::with_capacity(self.listing_len()),
            root: [0; 64],
            zero: Vec::with_capacity(self.residues),
            own: Vec::with_capacity(self.residues),
            own_small: Vec::new(),
        };
        for i in 0..self.prime.runs.len() {
            let (wedge, count) = (&self.prime.runs[i].0, self.prime.runs[i].1);
            let w = residues(keys, &self.prime.input, self.dealer, &wedge.sets(), count);
            let listed = Zeroizing::new(wedge.list(&w));
            for j in 0..listed.len() {
                listed[j].encode(&mut out.listing);
            }
            let mut both = wedge.values(&[None, Some(self.dealer)], &w);
            append(&mut out.own, both.swap_remove(1), self.residues);
            append(&mut out.zero, both.swap_remove(0), self.residues);
        }
        let mut listed = Zeroizing::new(Vec::with_capacity(self.binary.listed()));
        out.own_small.reserve_exact(self.room());
        for i in 0..self.binary.runs.len() {
            let (wedge, count) = (&self.binary.runs[i].0, self.binary.runs[i].1);
            let w = lanes(keys, &self.binary.input, self.dealer, &wedge.sets());
            spread(&Zeroizing::new(wedge.list(&w)), count, &mut listed);
            spread(&Zeroizing::new(wedge.value(Some(self.dealer), &w)), count, &mut out.own_small);
        }
        out.own_small.truncate(self.small);
        pack(&listed, &mut out.listing);
        // A listing is uniform and independent of the values at 0, so it may show before it is sent.
        ct::open_slice(&out.listing);
        out.root = self.top(&self.tree(&out.listing).1[1]);
        out
    }

    /// All sharings of the runs in B.
    fn room(&self) -> usize {
        let mut out = 0;
        for i in 0..self.binary.runs.len() {
            out += self.binary.runs[i].1 * self.binary.runs[i].0.sharings();
        }
        out
    }

    /// The coordinator's side: the root of a listing, and the part with its path for each place.
    pub fn parts(&self, listing: &[u8]) -> Result<(Digest, Vec<Vec<u8>>), Abort> {
        let mut r = Reader::new(listing);
        read_residues(&mut r, self.prime.listed())?;
        read_small(&mut r, self.binary.listed())?;
        r.done()?;
        let ((parts, nodes), mut out) = (self.tree(listing), vec![Vec::new(); self.t]);
        for i in 0..parts.len() {
            let (to, mut at) = (self.readers()[i], nodes.len() / 2 + i);
            out[to].extend_from_slice(&parts[i]);
            while at > 1 {
                out[to].extend_from_slice(&nodes[at ^ 1]);
                at /= 2;
            }
        }
        Ok((self.top(&nodes[1]), out))
    }

    /// A receiver's drafts. It panics if the keys are those of the dealer.
    pub fn drafts(&self, keys: &Groups) -> Drafts {
        assert!(keys.me != self.dealer && keys.t() == self.t);
        let me = keys.me;
        let mut points =
            Points { residues: Vec::with_capacity(self.residues), small: Vec::with_capacity(self.room()) };
        for i in 0..self.prime.runs.len() {
            let (wedge, count) = (&self.prime.runs[i].0, self.prime.runs[i].1);
            let w = residues(keys, &self.prime.input, self.dealer, &wedge.sets_of(me), count);
            append(&mut points.residues, wedge.draft(me, &w), self.residues);
        }
        for i in 0..self.binary.runs.len() {
            let (wedge, count) = (&self.binary.runs[i].0, self.binary.runs[i].1);
            let w = lanes(keys, &self.binary.input, self.dealer, &wedge.sets_of(me));
            spread(&Zeroizing::new(wedge.draft(me, &w)), count, &mut points.small);
        }
        points.small.truncate(self.small);
        Drafts { me, points }
    }

    /// Whether a part and the path after it give the root, at the place of reader number i.
    fn rooted(&self, p: usize, i: usize, root: &Digest, part: &[u8]) -> bool {
        let steps = depth(self.readers().len());
        let cut = part.len() - 64 * steps;
        let (mut h, mut at, mut other) = (self.leaf(p, &part[..cut]), (1 << steps) + i, [0u8; 64]);
        for step in 0..steps {
            other.copy_from_slice(&part[cut + 64 * step..cut + 64 * (step + 1)]);
            h = if at % 2 == 0 { self.node(at / 2, &h, &other) } else { self.node(at / 2, &other, &h) };
            at /= 2;
        }
        self.top(&h) == *root
    }

    /// (T1), and the points: each draft less its part. The drafts must be those of this deal.
    pub fn points(&self, drafts: Drafts, root: &Digest, part: &[u8]) -> Result<Points, Abort> {
        let (me, mut out) = (drafts.me, drafts.points);
        if out.residues.len() != self.residues || out.small.len() != self.small {
            return Err(Abort::Refused);
        }
        if part.len() != self.part_len(me) {
            return Err(Abort::Malformed);
        }
        let Some(i) = self.reader(me) else { return Ok(out) };
        let (prime, binary, mut r) = (self.prime.reads(me), self.binary.reads(me), Reader::new(part));
        let (values, small) = (read_residues(&mut r, prime.len())?, read_small(&mut r, binary.len())?);
        if !self.rooted(me, i, root, part) {
            return Err(Abort::Test);
        }
        for x in 0..prime.len() {
            let (j, minus) = (prime[x].0, prime[x].2);
            out.residues[j] = if minus { out.residues[j] + values[x] } else { out.residues[j] - values[x] };
        }
        for x in 0..binary.len() {
            out.small[binary[x].0] ^= small[x] as u8;
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests;
