//! Commit on keys that the seeds fix: centres, noise, pads, leaves and roots.
use crate::Abort;
use crate::Group;
use crate::Profile;
use crate::items;
use crate::items::Source;
use frazil::commit::OVER;
use frazil::commit::noise;
use frazil::profile::BOTH;
use frazil::profile::PLACES;
use frazil::sources::Want;
use frazil::view;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Stream;
use mldsa::ring;
use moulin_core::gauss;
use moulin_core::gauss::Short;
use moulin_core::hash::seeded;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::gr;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::program::members;
use seed_engine::wire;
use zeroize::Zeroizing;

/// An attempt of a batch, as Commit reads it.
#[derive(Clone, Copy)]
pub struct At {
    /// The name of the batch.
    pub rid: Digest,
    /// The index.
    pub index: usize,
    /// The slot of x.
    pub slot: usize,
    /// The panels of both parts. The second one holds the members.
    pub panels: [Set; 2],
}

/// The planes of a part among those of (x_1, 2 x_2).
fn planes(x: &[u64], part: usize) -> Zeroizing<Vec<u64>> {
    let mut y = Zeroizing::new(Vec::with_capacity(8 * PLACES[1]));
    for c in 0..x.len() / BOTH {
        y.extend_from_slice(&x[BOTH * c + PLACES[0] * part..][..PLACES[part]]);
    }
    y
}

/// The bytes of keys.
fn encoded(keys: &[K]) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(32 * keys.len()));
    for i in 0..keys.len() {
        keys[i].encode(&mut out);
    }
    out
}

/// A mu.
fn image(group: &Group, mu: &[u32]) -> Zeroizing<Vec<Poly>> {
    let (mut mask, mut out) = (Zeroizing::new(vec![[0; 256]; 5]), Zeroizing::new(vec![[0; 256]; 6]));
    mask.as_flattened_mut().copy_from_slice(mu);
    group.matrix().times(&mask, &mut out);
    out
}

/// count values of the noise of a part.
fn draw(p: &Profile, part: usize, count: usize, seed: &Digest) -> Short {
    let first = 4 * part as u64;
    let streams = [
        seeded(seed, b"", first),
        seeded(seed, b"", first + 1),
        seeded(seed, b"", first + 2),
        seeded(seed, b"", first + 3),
    ];
    gauss::sample(streams, noise(p, part, p.panels[part] - p.f), count)
}

/// (q a + e + 2^(n - 1)) / 2^n modulo q.
#[inline(always)]
fn rounded(a: u64, e: i64, n: usize) -> u32 {
    let centre = a.wrapping_mul(Q as u64) as i64;
    ring::reduce_signed(centre.wrapping_add(e).wrapping_add(1 << (n - 1)) >> n)
}

/// Appends count terms.
fn put_terms(
    (centres, drawn, wire): (&[u64], &[i64], &[u32]),
    (count, n, weight): (usize, usize, u32),
    out: &mut Vec<u32>,
) {
    for i in 0..count {
        out.push(ring::add(rounded(centres[i], drawn[i], n), ring::mul(weight, wire[i])));
    }
}

/// Adds or subtracts the next residues of a stream.
fn cover(s: &mut Stream, add: bool, pad: &mut [u32], x: &mut [u32]) {
    hash::residues(s, pad);
    for i in 0..x.len() {
        x[i] = if add { ring::add(x[i], pad[i]) } else { ring::sub(x[i], pad[i]) };
    }
}

/// The top digits of each residue.
fn tops(x: &mut [u32], digits: usize) {
    for i in 0..x.len() {
        x[i] = ((((x[i] as u64) << digits) as u128).wrapping_mul(OVER) >> 64) as u32;
    }
}

impl At {
    /// From the source of the batch.
    pub fn new(p: &Profile, source: &Source, index: usize) -> At {
        let panels = [source.panel(p, 0, index), source.panel(p, 1, index)];
        At { rid: source.rid, index, slot: source.slot(index), panels }
    }

    /// Whether holder j sends a part.
    pub fn sends(&self, part: usize, j: usize) -> bool {
        (self.panels[part] >> j) & 1 == 1
    }

    /// The places of a part at which holder j sends.
    pub fn places(&self, part: usize, j: usize) -> usize {
        PLACES[part] * self.sends(part, j) as usize
    }

    /// Bytes of the Commit of a member.
    pub fn bytes(&self, p: &Profile, j: usize) -> usize {
        wire::bytes(self.places(0, j), 23) + wire::bytes(PLACES[1], p.digits)
    }

    /// The keys of member j: its noise key, and then its term keys by the other member.
    pub fn keys_of(&self, j: usize) -> Vec<Want> {
        let (others, mut out) = (members(self.panels[1] & !(1 << j)), Vec::new());
        out.push(Want { block: items::noise_key(self.index, j), slot: 0, owner: 1 << j });
        for i in 0..others.len() {
            let (a, b) = if j < others[i] { (j, others[i]) } else { (others[i], j) };
            out.push(Want { block: items::term_key(self.index, a, b), slot: 0, owner: 1 << a | 1 << b });
        }
        out
    }

    /// All keys: the noise keys by member, and then the term keys by pair.
    pub fn keys(&self) -> Vec<Want> {
        let (all, mut out) = (members(self.panels[1]), Vec::new());
        for i in 0..all.len() {
            out.push(Want { block: items::noise_key(self.index, all[i]), slot: 0, owner: 1 << all[i] });
        }
        for i in 0..all.len() {
            self.pairs(&all, i, &mut out);
        }
        out
    }

    /// Appends the term keys of the member with rank i and each later one.
    fn pairs(&self, all: &[usize], i: usize, out: &mut Vec<Want>) {
        for k in i + 1..all.len() {
            let (block, owner) = (items::term_key(self.index, all[i], all[k]), 1 << all[i] | 1 << all[k]);
            out.push(Want { block, slot: 0, owner });
        }
    }

    /// pr(L_j k y) modulo 2^17, for planes y of points of x_1, and half of this for those of 2 x_2.
    pub fn centres(&self, p: &Profile, part: usize, j: usize, y: &[u64]) -> Zeroizing<Vec<u64>> {
        let e = p.small();
        let mut out =
            Zeroizing::new(gr::first(e, y, &gr::lagrange(e, self.panels[part], j, p.slot(self.slot))));
        for i in 0..out.len() {
            out[i] = (out[i].wrapping_mul(p.scale(part)) & gr::mask(p.ring(0))) >> part;
        }
        out
    }

    /// The centres of a part, from the planes of (x_1, 2 x_2). They are empty outside its panel.
    pub fn part(&self, p: &Profile, part: usize, j: usize, x: &[u64]) -> Zeroizing<Vec<u64>> {
        let y = planes(x, part);
        if self.sends(part, j) { self.centres(p, part, j, &y) } else { Zeroizing::new(Vec::new()) }
    }

    /// The terms of a part, before the pads.
    fn terms(
        &self,
        p: &Profile,
        (part, j): (usize, usize),
        (centres, wire): (&[u64], &[u32]),
        seed: &Digest,
    ) -> Zeroizing<Vec<u32>> {
        let count = self.places(part, j);
        let (drawn, mut out) = (draw(p, part, count, seed), Zeroizing::new(Vec::with_capacity(count)));
        let by = if count > 0 { fq::lagrange(self.panels[part], j) } else { 1 };
        let weight = if part == 0 { Q - by } else { by };
        put_terms((centres, &drawn, wire), (count, p.ring(part), weight), &mut out);
        out
    }

    /// Adds the pads of the members j and l to the terms of j, under the key of this pair.
    fn cover_both(
        &self,
        (j, l): (usize, usize),
        key: &[u8],
        pad: &mut [u32],
        (wide, narrow): (&mut [u32], &mut [u32]),
    ) {
        let (index, mut own) = ((self.index as u16).to_le_bytes(), Zeroizing::new([0; 32]));
        let ends = if j < l { [j as u8, l as u8] } else { [l as u8, j as u8] };
        own.copy_from_slice(key);
        let mut stream = hash::prf(&own, "frazil-robust/commit", &[&self.rid, &index, &ends]);
        let first = self.places(0, j) * self.sends(0, l) as usize;
        cover(&mut stream, j < l, &mut pad[..first], &mut wide[..first]);
        let second = self.places(1, j) * self.sends(1, l) as usize;
        cover(&mut stream, j < l, &mut pad[..second], &mut narrow[..second]);
    }

    /// The same with all other members.
    fn cover_all(&self, j: usize, keys: &[u8], wide: &mut [u32], narrow: &mut [u32]) {
        let (others, mut pad) = (members(self.panels[1] & !(1 << j)), Zeroizing::new(vec![0; PLACES[1]]));
        for o in 0..others.len() {
            self.cover_both((j, others[o]), &keys[32 * (o + 1)..32 * (o + 2)], &mut pad, (wide, narrow));
        }
    }

    /// The Commit of member j, from its centres, its points of mu at 0 and its keys in the order of keys_of.
    pub fn form(
        &self,
        group: &Group,
        j: usize,
        (first, second, mask): (&[u64], &[u64], &[u32]),
        keys: &[K],
    ) -> Zeroizing<Vec<u8>> {
        let (p, index, key) = (&group.profile, (self.index as u16).to_le_bytes(), encoded(keys));
        let seed =
            Zeroizing::new(hash::digest("frazil-robust/seed", &[&key[..32], &self.rid, &index, &[j as u8]]));
        let product = image(group, mask);
        let mut wide = self.terms(p, (0, j), (first, mask), &seed);
        let mut narrow = self.terms(p, (1, j), (second, product.as_flattened()), &seed);
        self.cover_all(j, &key, &mut wide, &mut narrow);
        tops(&mut narrow, p.digits);
        let mut out = Zeroizing::new(Vec::with_capacity(self.bytes(p, j) + 8));
        wire::put_values(&mut out, &wide, 23);
        wire::put_values(&mut out, &narrow, p.digits);
        out
    }

    /// The leaf of member j.
    pub fn leaf(&self, j: usize, salt: &[u8], message: &[u8]) -> Digest {
        let index = (self.index as u16).to_le_bytes();
        hash::digest("frazil-robust/leaf", &[&self.rid, &index, &[j as u8], salt, message])
    }

    /// The terms of both parts in a Commit.
    pub fn read(&self, p: &Profile, j: usize, b: &[u8]) -> Result<[Vec<u32>; 2], Abort> {
        if b.len() != self.bytes(p, j) {
            return Err(Abort::Malformed);
        }
        let (first, second) = b.split_at(wire::bytes(self.places(0, j), 23));
        Ok([wire::take_residues(first, self.places(0, j))?, wire::take_values(second, PLACES[1], p.digits)?])
    }
}

/// The root of the leaves of holder j.
pub fn root(rid: &Digest, j: usize, leaves: &[Digest]) -> Digest {
    hash::digest("frazil-robust/root", &[rid, &[j as u8], leaves.as_flattened()])
}

/// Adds the terms of one member.
fn add_terms(terms: &[Vec<u32>; 2], e: &mut [u32], digits: &mut [u32]) {
    for i in 0..terms[0].len() {
        e[i] = ring::add(e[i], terms[0][i]);
    }
    for i in 0..PLACES[1] {
        digits[i] += terms[1][i];
    }
}

/// Adds the middle of the range that each sum of digits names.
fn middle(p: &Profile, digits: &[u32], w: &mut [u32]) {
    for i in 0..w.len() {
        let twice = 2 * (digits[i] & ((1 << p.digits) - 1)) as u64 + p.panels[1] as u64;
        w[i] = ring::add(w[i], ring::reduce((Q as u64 * twice + (1 << p.digits)) >> (p.digits + 1)));
    }
}

/// The sum e and the commitment, from the terms of all members.
pub fn add(group: &Group, terms: &[[Vec<u32>; 2]]) -> (Vec<u32>, Vec<u16>) {
    let (mut e, mut digits) = (vec![0; PLACES[0]], vec![0; PLACES[1]]);
    for j in 0..terms.len() {
        add_terms(&terms[j], &mut e, &mut digits);
    }
    let mut w = view::times(group, &e);
    middle(&group.profile, &digits, &mut w);
    (e, view::phases(&w))
}
