//! The audit of some attempts of a batch: openings, sums and the tests of the coordinator.
use crate::Abort;
use crate::Profile;
use crate::commit::At;
use crate::letter::Reader;
use frazil::profile::BOTH;
use frazil::profile::PLACES;
use mldsa::Stream;
use seed_engine::Set;
use seed_engine::firm::Data;
use seed_engine::firm::fit;
use seed_engine::fq::DEGREE;
use seed_engine::fq::F;
use seed_engine::gr;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Terms;
use seed_engine::program::Ring;
use seed_engine::program::members;
use seed_engine::wire;
use zeroize::Zeroize;

/// The sums on each part.
pub const SUMS: usize = 64;
/// The most attempts of an audit.
pub const MOST: usize = 8;

/// Bytes that name the audited set among count attempts, one bit for each.
pub fn set_bytes(count: usize) -> usize {
    count.div_ceil(8)
}

/// The bytes of a set.
pub fn put_set(count: usize, set: &[usize]) -> Vec<u8> {
    let mut out = vec![0; set_bytes(count)];
    for i in 0..set.len() {
        out[set[i] / 8] |= 1 << (set[i] % 8);
    }
    out
}

/// The set, rising. Malformed for another form, and for more than MOST attempts.
pub fn take_set(count: usize, b: &[u8]) -> Result<Vec<usize>, Abort> {
    let (bits, mut out) = (wire::take_bits(b, count)?, Vec::new());
    for i in 0..count {
        if (bits[i / 64] >> (i % 64)) & 1 == 1 {
            out.push(i);
        }
    }
    if out.len() <= MOST { Ok(out) } else { Err(Abort::Malformed) }
}

/// Whether the set holds an attempt.
pub fn has(set: &[usize], attempt: usize) -> bool {
    let mut out = false;
    for i in 0..set.len() {
        out |= set[i] == attempt;
    }
    out
}

/// The elements of K in these bytes.
pub fn elements(b: &[u8]) -> Vec<K> {
    let mut out = Vec::with_capacity(b.len() / 32);
    for i in 0..b.len() / 32 {
        out.push(K::decode(&b[32 * i..32 * i + 32]));
    }
    out
}

/// What a member opens in (A1).
pub struct Opening {
    /// The salt of its leaf.
    pub salt: [u8; 32],
    /// Its keys, in the order of At::keys_of.
    pub keys: Vec<K>,
    /// Its centres.
    pub centres: [Vec<u64>; 2],
    /// Its points of mu at 0.
    pub mask: Vec<u32>,
}

impl Opening {
    /// Its bytes at member j.
    pub fn bytes(p: &Profile, at: &At, j: usize) -> usize {
        32 * (1 + p.panels[1]) + wire::bytes(at.places(0, j), 17) + wire::bytes(PLACES[1], 16) + 3680
    }

    /// Appends the salt, the keys, the centres and the points.
    pub fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.salt);
        for i in 0..self.keys.len() {
            self.keys[i].encode(out);
        }
        wire::put_wide(out, &self.centres[0], 17);
        wire::put_wide(out, &self.centres[1], 16);
        wire::put_values(out, &self.mask, 23);
    }

    /// From its bytes.
    pub fn take(p: &Profile, at: &At, j: usize, b: &[u8]) -> Result<Opening, Abort> {
        let (mut r, mut salt, count) = (Reader(0), [0; 32], at.places(0, j));
        salt.copy_from_slice(r.take(b, 32)?);
        let keys = elements(r.take(b, 32 * p.panels[1])?);
        let first = wire::take_wide(r.take(b, wire::bytes(count, 17))?, count, 17)?;
        let second = wire::take_wide(r.take(b, wire::bytes(PLACES[1], 16))?, PLACES[1], 16)?;
        let mask = wire::take_residues(r.rest(b), PLACES[0])?;
        Ok(Opening { salt, keys, centres: [first, second], mask })
    }
}

/// The weights of (A2) for one attempt.
pub struct Weights {
    /// For each part SUMS rows of weights.
    x: [Vec<u32>; 2],
    mu: Vec<F>,
    keys: Vec<K>,
}

/// Points of the sums, or parts of them.
pub struct Sums {
    /// For each part the planes of SUMS points modulo 2^17. Those of the second part are twice the sums on x_2.
    pub x: [Vec<u64>; 2],
    /// The sum on mu.
    pub mu: F,
    /// The sum on all keys.
    pub keys: K,
}

impl Drop for Sums {
    fn drop(&mut self) {
        self.x.zeroize();
        self.mu.0.zeroize();
        self.keys.zeroize();
    }
}

/// The rows of weights of a part.
fn rows(s: &mut Stream, p: &Profile, part: usize) -> Vec<u32> {
    let mut bytes = vec![0; wire::bytes(SUMS * PLACES[part], p.ring(part))];
    s.squeeze(&mut bytes);
    wire::take_values(&bytes, SUMS * PLACES[part], p.ring(part)).unwrap_or_default()
}

/// The sum under one row of weights, modulo 2^32.
#[inline(always)]
fn dot(w: &[u32], x: &[u64]) -> u32 {
    let mut sum = 0u32;
    for i in 0..w.len() {
        sum = sum.wrapping_add(w[i].wrapping_mul(x[i] as u32));
    }
    sum
}

impl Weights {
    /// From the last digest of the run and the bytes of the request.
    pub fn new(p: &Profile, last: &Digest, attempt: usize, late: &[u8]) -> Weights {
        let index = (attempt as u16).to_le_bytes();
        let mut s = hash::oracle("frazil-robust/sums", &[&[0], last, &index, late]);
        let first = rows(&mut s, p, 0);
        let (x, mut mu, mut keys) = ([first, rows(&mut s, p, 1)], Vec::new(), Vec::new());
        for _ in 0..PLACES[0].div_ceil(DEGREE) {
            mu.push(F::draw(&mut s));
        }
        for _ in 0..p.panels[1] * (p.panels[1] + 1) / 2 {
            keys.push(K::draw(&mut s));
        }
        Weights { x, mu, keys }
    }

    /// The sums on one row of values of a part, not reduced.
    pub fn on(&self, part: usize, x: &[u64]) -> Vec<u64> {
        let mut out = vec![0u64; SUMS];
        for t in 0..SUMS {
            out[t] = dot(&self.x[part][PLACES[part] * t..][..PLACES[part]], x) as u64;
        }
        out
    }

    /// The sum on residues, eleven to an element.
    pub fn on_mu(&self, mask: &[u32]) -> F {
        let mut all = vec![F::ZERO; self.mu.len()];
        for i in 0..mask.len() {
            all[i / DEGREE].0[i % DEGREE] = mask[i];
        }
        let out = F::dot(&self.mu, &all);
        for i in 0..all.len() {
            all[i].0.zeroize();
        }
        out
    }

    /// The sum on keys in the order of At::keys.
    pub fn on_keys(&self, keys: &[K]) -> K {
        K::dot(&self.keys, keys)
    }

    /// Appends the sums on one plane of a part, modulo 2^17.
    fn plane(&self, part: usize, x: &[u64], out: &mut Vec<u64>) {
        let mut row = self.on(part, x);
        for t in 0..SUMS {
            out.push(row[t] & gr::mask(17));
        }
        row.zeroize();
    }

    /// The same on all planes.
    fn planes(&self, part: usize, x: &[u64]) -> Vec<u64> {
        let mut out = Vec::with_capacity(8 * SUMS);
        for c in 0..x.len() / BOTH {
            self.plane(part, &x[BOTH * c + PLACES[0] * part..], &mut out);
        }
        out
    }

    /// All sums, on planes of (x_1, 2 x_2), points of mu at 0 and points of all keys.
    pub fn sums(&self, x: &[u64], mask: &[u32], keys: &[K]) -> Sums {
        let (mu, keys) = (self.on_mu(mask), self.on_keys(keys));
        Sums { x: [self.planes(0, x), self.planes(1, x)], mu, keys }
    }
}

fn double(x: &mut [u64]) {
    for i in 0..x.len() {
        x[i] <<= 1;
    }
}

impl Sums {
    /// Bytes.
    pub fn bytes(p: &Profile) -> usize {
        wire::bytes(p.small().m * SUMS, 17) + wire::bytes(p.small().m * SUMS, 16) + 64
    }

    /// Appends the points in 17 bits, halves of those of the second part in 16, and both elements.
    pub fn put(&self, out: &mut Vec<u8>) {
        let mut half = self.x[1].clone();
        for i in 0..half.len() {
            half[i] >>= 1;
        }
        wire::put_wide(out, &self.x[0], 17);
        wire::put_wide(out, &half, 16);
        wire::put_f(out, &self.mu);
        self.keys.encode(out);
    }

    /// From its bytes.
    pub fn take(p: &Profile, b: &[u8]) -> Result<Sums, Abort> {
        let (mut r, count) = (Reader(0), p.small().m * SUMS);
        let first = wire::take_wide(r.take(b, wire::bytes(count, 17))?, count, 17)?;
        let mut second = wire::take_wide(r.take(b, wire::bytes(count, 16))?, count, 16)?;
        double(&mut second);
        let (mu, keys) = (wire::take_f(r.take(b, 32)?)?, K::decode(r.take(b, 32)?));
        let out = Sums { x: [first, second], mu, keys };
        r.end(b)?;
        Ok(out)
    }
}

/// The sum on all keys at 0, if the points of all senders fit.
pub fn fitted(terms: &Terms, senders: Set, sums: &[Sums]) -> Option<K> {
    let (mut first, mut second, mut mu, mut keys) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for j in 0..sums.len() {
        first.push(Data::Wide(sums[j].x[0].clone()));
        second.push(Data::Wide(sums[j].x[1].clone()));
        mu.push(Data::F(vec![sums[j].mu]));
        keys.push(Data::K(vec![sums[j].keys]));
    }
    let mut good = fit::fits(terms, Ring::Z(17), SUMS, senders, &first);
    good &= fit::fits(terms, Ring::Z(17), SUMS, senders, &second);
    good &= fit::fits(terms, Ring::F, 1, senders, &mu);
    good &= fit::fits(terms, Ring::K, 1, senders, &keys);
    if good { Some(fit::read(terms, Ring::K, 1, senders, &keys, fit::At::Slot(0)).k()[0]) } else { None }
}

/// Whether two rows of sums are equal in their low bits.
fn equal(a: &[u64], b: &[u64], bits: usize) -> bool {
    let mut good = true;
    for t in 0..SUMS {
        good &= a[t] & gr::mask(bits) == b[t];
    }
    good
}

/// Whether the centres of a part meet the points of its sums, if j sends this part.
fn meets_part(p: &Profile, (at, w): (&At, &Weights), (part, j): (usize, usize), x: (&[u64], &[u64])) -> bool {
    !at.sends(part, j) || equal(&w.on(part, x.0), &at.centres(p, part, j, x.1), p.ring(part))
}

/// Whether the centres and points that member j has opened meet its points of the sums.
pub fn meets(p: &Profile, (at, w): (&At, &Weights), j: usize, opened: &Opening, sums: &Sums) -> bool {
    let mut good = w.on_mu(&opened.mask) == sums.mu;
    good &= meets_part(p, (at, w), (0, j), (&opened.centres[0], &sums.x[0]));
    good & meets_part(p, (at, w), (1, j), (&opened.centres[1], &sums.x[1]))
}

/// The place among At::keys of key number i of the member with this rank.
fn place(count: usize, rank: usize, i: usize) -> usize {
    let other = if i <= rank { i.wrapping_sub(1) } else { i };
    let (a, b) = if other < rank { (other, rank) } else { (rank, other) };
    if i == 0 { rank } else { count + a * (2 * count - a - 1) / 2 + b - a - 1 }
}

/// Writes the claims of the member with rank r among count.
fn note(keys: &mut [K], claims: &[K], count: usize, r: usize) {
    for i in 0..count {
        keys[place(count, r, i)] = claims[i];
    }
}

/// Whether one of them differs from these keys.
fn differs(keys: &[K], claims: &[K], count: usize, r: usize) -> bool {
    let mut out = false;
    for i in 0..count {
        out |= claims[i] != keys[place(count, r, i)];
    }
    out
}

/// The keys that the members claim, in the order of At::keys, unless two ends differ.
pub fn claimed(opened: &[Opening]) -> Option<Vec<K>> {
    let count = opened.len();
    let (mut out, mut good) = (vec![K::ZERO; count * (count + 1) / 2], true);
    for r in 0..count {
        note(&mut out, &opened[r].keys, count, r);
    }
    for r in 0..count {
        good &= !differs(&out, &opened[r].keys, count, r);
    }
    if good { Some(out) } else { None }
}

/// The members whose claims differ from the true keys.
pub fn false_keys(at: &At, opened: &[Opening], keys: &[K]) -> Set {
    let (all, mut out) = (members(at.panels[1]), 0);
    for r in 0..all.len() {
        out |= (differs(keys, &opened[r].keys, all.len(), r) as Set) << all[r];
    }
    out
}
