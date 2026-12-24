//! The shared values of a pool, their places, and the pads under which they travel.
use super::Sizes;
use super::binary;
use super::binary::Big;
use super::fold::Basis;
use super::fold::POINTS;
use super::fold::ROWS_OF_A;
use super::fold::WIDE;
use super::powers::TOP;
use mldsa::keccak::Stream;
use pingo::Abort;
use pingo::engine::Parts;
use pingo::field::Fe;
use pingo::hash;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::names::KAPPA_SIZES;
use pingo::names::input;
use pingo::params::DIM;
use pingo::params::KAPPA;
use pingo::params::LEAF;
use pingo::params::SCORE_BITS;
use pingo::params::SIZES;
use pingo::seeds::BIT;
use pingo::seeds::Known;
use pingo::seeds::Points;
use pingo::seeds::Seeds;
use pingo::seeds::lagrange;
use pingo::stream;
use pingo::stream::Four;
use pingo::stream::LANES;
use pingo::stream::Label;
use pingo::stream::Start;
use pingo::wire::Reader;
use zeroize::Zeroize;
use zeroize::Zeroizing;

const KAPPA_MASK: &str = "pingo/kappa";
const EARLY: &str = "pingo/early";
const LATE: &str = "pingo/late";
const SERIES: &str = "pingo/helped-series";

/// Values modulo P, which are secret until they are sent.
pub type Values = Zeroizing<Vec<Fe>>;

/// Exactly count field values.
pub fn read(bytes: &[u8], count: usize) -> Result<Vec<Fe>, Abort> {
    let (mut r, mut out) = (Reader::new(bytes), Vec::with_capacity(count));
    if bytes.len() != 32 * count {
        return Err(Abort::Malformed);
    }
    for x in 0..count {
        out.push(Fe::ZERO);
        out[x] = r.field()?;
    }
    Ok(out)
}

/// Field values as they are sent, which opens them.
pub fn write(values: &[Fe]) -> Vec<u8> {
    let mut out = Vec::with_capacity(32 * values.len());
    for x in 0..values.len() {
        out.extend_from_slice(&values[x].encode());
    }
    ct::open_slice(&out);
    out
}

/// The stream of a label under the pair key with another place.
pub fn with(p: Parts, other: usize, label: &str, name: &[u8]) -> Stream {
    stream::one(label, &p.pairs[other], (1 << p.set[p.place]) | (1 << p.set[other]), name)
}

/// Adds pads that sum to zero over the first count places.
pub fn pad(p: Parts, count: usize, label: &str, name: &[u8], values: &mut [Fe]) {
    for other in 0..count {
        if other != p.place {
            let mut s = with(p, other, label, name);
            for x in 0..values.len() {
                let y = hash::field(&mut s);
                values[x] = if other > p.place { values[x] + y } else { values[x] - y };
            }
        }
    }
}

/// The next value of L in a stream.
pub fn big(s: &mut Stream) -> Big {
    let mut b = Zeroizing::new([0u8; 32]);
    s.squeeze(&mut b[..]);
    Big::decode(&b[..])
}

/// The same in L.
pub fn pad_big(p: Parts, count: usize, label: &str, name: &[u8], values: &mut [Big]) {
    for other in 0..count {
        if other != p.place {
            let mut s = with(p, other, label, name);
            for x in 0..values.len() {
                values[x] = values[x].plus(&big(&mut s));
            }
        }
    }
}

/// This holder's points of count values modulo P that are drawn over all sets.
pub fn common(p: Parts, label: &str, name: &[u8], count: usize) -> Values {
    let mut known = p.seeds.known(label, name, &[], count);
    Zeroizing::new(core::mem::take(&mut known.points.fields))
}

/// The kinds of places of deposits.
pub mod kind {
    /// Once for a pool.
    pub const POOL: u8 = 0;
    /// For a series.
    pub const SERIES: u8 = 1;
    /// For the attempts of a block.
    pub const BLOCK: u8 = 2;
}

/// The stream of hand pads between this holder and another place, of which one is a helper and one a signer.
fn hand(p: Parts, signers: usize, other: usize, label: &str, pid: &Digest, kind: u8, at: usize) -> Stream {
    let (helper, signer) = if p.place < signers { (other, p.place) } else { (p.place, other) };
    let mut name = input(pid, &[p.set[helper], p.set[signer]]);
    name.push(kind);
    name.extend_from_slice(&number(at));
    with(p, other, label, &name)
}

/// The places at the other end of this holder's hand pads.
fn ends(p: Parts, signers: usize) -> (usize, usize) {
    if p.place < signers { (signers, p.set.len()) } else { (0, signers) }
}

/// A helper adds its hand pads for all signers, and a signer takes off those of all helpers.
pub fn handed(p: Parts, signers: usize, pid: &Digest, kind: u8, at: usize, values: &mut [Fe]) {
    let (from, to) = ends(p, signers);
    for other in from..to {
        let mut s = hand(p, signers, other, "pingo/helped-hand-p", pid, kind, at);
        for x in 0..values.len() {
            let y = hash::field(&mut s);
            values[x] = if p.place < signers { values[x] - y } else { values[x] + y };
        }
    }
}

/// The same in L.
pub fn handed_big(p: Parts, signers: usize, pid: &Digest, kind: u8, at: usize, values: &mut [Big]) {
    let (from, to) = ends(p, signers);
    for other in from..to {
        let mut s = hand(p, signers, other, "pingo/helped-hand-l", pid, kind, at);
        for x in 0..values.len() {
            values[x] = values[x].plus(&big(&mut s));
        }
    }
}

/// The weight phi_U(j) modulo P of each held set at this holder's place, in halves of words.
fn weights(s: &Seeds) -> Vec<[u64; 8]> {
    let mut ratio = Vec::with_capacity(s.t);
    for u in 0..s.t {
        ratio.push(Fe::signed(u as i128 - s.me as i128) * Fe::small(u as u64 + 1).inverse());
    }
    let mut out = Vec::with_capacity(s.sets.len());
    for i in 0..s.sets.len() {
        let mut phi = Fe::ONE;
        for u in 0..s.t {
            if (s.sets[i] >> u) & 1 == 1 {
                phi = phi * ratio[u];
            }
        }
        let (words, mut halves) = (phi.words(), [0u64; 8]);
        for h in 0..8 {
            halves[h] = (words[h / 2] >> (32 * (h % 2))) & 0xffff_ffff;
        }
        out.push(halves);
    }
    out
}

/// What a holder keeps for a pool from its pass on: public weights, and its points of the blinds.
pub struct Held {
    pid: Digest,
    sizes: Sizes,
    /// The weights of the held sets, modulo P and over K.
    phi: Vec<[u64; 8]>,
    small: Vec<u8>,
    basis: Basis,
    /// lambda, and lambda' times the weight of the place.
    lambda: Fe,
    twin: Big,
    /// The points of the powers, 31 for each series, under the secret coin.
    pub powers: Values,
    #[cfg(feature = "lab")]
    off: u32,
}

impl Drop for Held {
    fn drop(&mut self) {
        self.lambda.zeroize();
        self.twin.zeroize();
    }
}

/// The sums of the series bits.
pub struct Bits {
    /// The sums of this signer, or zeros at a helper.
    pub own: [u16; SCORE_BITS],
    /// The points of the sums of each signer, or zeros if they were not asked for.
    points: Vec<Fe>,
}

impl Drop for Bits {
    fn drop(&mut self) {
        self.own.zeroize();
        self.points.zeroize();
    }
}

/// The screen and the factors of a series, in both fields.
pub struct Screens {
    /// a, then nu for each signer.
    pub prime: Values,
    /// Their twins.
    pub binary: Zeroizing<Vec<Big>>,
}

/// The point of lambda.
pub fn blind(p: Parts, pid: &Digest) -> Fe {
    common(p, "pingo/helped-blind-p", pid, 1)[0]
}

/// The point of the folding coin of a series.
pub fn coin(p: Parts, pid: &Digest, series: usize) -> Fe {
    common(p, "pingo/helped-first-coin", &input(pid, &[series]), 1)[0]
}

/// The masks of this signer's kappa.
pub fn kappa_known(p: Parts, pid: &Digest) -> Known {
    p.seeds.known(KAPPA_MASK, &input(pid, &[0, p.set[p.place]]), &KAPPA_SIZES, 0)
}

/// The masks of its leaves in a series.
pub fn early_known(p: Parts, pid: &Digest, series: usize) -> Known {
    p.seeds.known(EARLY, &input(pid, &[series, p.set[p.place]]), &SIZES[..LEAF], 0)
}

/// The masks of its later entries and of its folding.
pub fn late_known(p: Parts, pid: &Digest, series: usize, folds: usize) -> Known {
    p.seeds.known(LATE, &input(pid, &[series, p.set[p.place]]), &SIZES[LEAF..], folds)
}

/// The points of the masks of the kappa of signer a.
fn kappa_points(p: Parts, pid: &Digest, a: usize) -> Points {
    p.seeds.points(a, KAPPA_MASK, &input(pid, &[0, p.set[a]]), &KAPPA_SIZES, 0)
}

/// Those of its leaves in a series.
fn early_points(p: Parts, pid: &Digest, series: usize, a: usize) -> Points {
    p.seeds.points(a, EARLY, &input(pid, &[series, p.set[a]]), &SIZES[..LEAF], 0)
}

/// Those of its later entries and of its folding.
fn late_points(p: Parts, pid: &Digest, series: usize, a: usize, folds: usize) -> Points {
    p.seeds.points(a, LATE, &input(pid, &[series, p.set[a]]), &SIZES[LEAF..], folds)
}

/// The start of the streams of series bits.
fn series_start(pid: &Digest, series: usize) -> Start {
    Label::new(SERIES).on(&input(pid, &[series]))
}

/// Appends the sums for the rows that hold the direction.
fn add_rows(first: &[Fe], early: &[Fe], out: &mut Vec<Fe>) {
    for row in 0..ROWS_OF_A {
        let mut sum = Fe::ZERO;
        for column in 0..WIDE {
            if WIDE * row + column < DIM {
                sum = sum + first[column] * early[WIDE * row + column];
            }
        }
        out.push(sum);
    }
}

/// Appends the sum for G.
fn add_points(first: &[Fe], fields: &[Fe], out: &mut Vec<Fe>) {
    let mut sum = Fe::ZERO;
    for m in 0..POINTS {
        sum = sum + first[WIDE + m] * fields[m];
    }
    out.push(sum);
}

/// Appends each value times one.
fn add_times(one: Fe, values: &[Fe], out: &mut Vec<Fe>) {
    for x in 0..values.len() {
        out.push(one * values[x]);
    }
}

/// Appends the values for the masks of leaves, of later entries and of the folding.
fn add_masks(coin: bool, one: Fe, first: &[Fe], early: &[Fe], late: &[Fe], fields: &[Fe], out: &mut Vec<Fe>) {
    if coin {
        add_rows(first, early, out);
        add_times(one, &early[DIM..], out);
        add_times(one, late, out);
        add_points(first, fields, out);
        add_times(one, &fields[POINTS..], out);
    } else {
        add_times(one, early, out);
        add_times(one, late, out);
        add_times(one, fields, out);
    }
}

impl Held {
    /// For a pool on which this holder has passed.
    pub fn new(p: Parts, pid: &Digest, sizes: Sizes, powers: Values) -> Held {
        let small = binary::weights(p.seeds);
        let twin = binary::common(p.seeds, &small, "pingo/helped-blind-l", pid, 1)[0];
        Held {
            pid: *pid,
            sizes,
            phi: weights(p.seeds),
            basis: Basis::new(sizes.coin),
            lambda: blind(p, pid),
            twin: twin.scale(binary::lagrange(p.set.len(), p.place)),
            small,
            powers,
            #[cfg(feature = "lab")]
            off: 0,
        }
    }

    /// The bytes of its weights, polynomials and powers.
    pub fn stored(&self) -> usize {
        let lists = 64 * self.phi.capacity() + self.small.capacity();
        lists + self.basis.stored() + 32 * self.powers.capacity()
    }

    /// The polynomials of the first level.
    pub fn basis(&self) -> &Basis {
        &self.basis
    }

    /// The point of z lambda less that of lambda times a public value.
    pub fn gap(&self, series: usize, z: Fe) -> Fe {
        self.powers[(TOP + 1) * series + 1] - z * self.lambda
    }

    /// The sums of the series bits, with the points of all sums if asked. A set gives two bytes for each signer that it
    /// lacks.
    pub fn bits(&self, p: Parts, series: usize, points: bool) -> Bits {
        let (s, count) = (p.seeds, self.sizes.signers);
        let (on, mut four) = (series_start(&self.pid, series), Four::idle());
        let mut sums = Zeroizing::new(vec![[0u64; 8]; SCORE_BITS * count]);
        let mut out = Bits { own: [0; SCORE_BITS], points: Vec::with_capacity(SCORE_BITS * count) };
        for step in 0..s.sets.len().div_ceil(LANES) {
            let i = binary::lanes(s, LANES * step);
            binary::turn(s, &i, &on, &mut four);
            let block = four.block();
            for l in 0..LANES {
                for a in 0..count {
                    if LANES * step + l < s.sets.len() && (s.sets[i[l]] >> a) & 1 == 0 {
                        let x = block[a / 4][l] >> (16 * (a % 4));
                        if points {
                            add_bits(x, &self.phi[i[l]], &mut sums[SCORE_BITS * a..SCORE_BITS * (a + 1)]);
                        }
                        if a == p.place {
                            count_bits(x, &mut out.own);
                        }
                    }
                }
            }
        }
        for x in 0..sums.len() {
            let mut value = Fe::ZERO;
            for h in 0..8 {
                value = value * Fe::small(1 << 32) + Fe::small(sums[x][7 - h]);
            }
            out.points.push(value);
        }
        out
    }

    /// The values at the places of the pool: lambda, then lambda times each mask of each kappa, and lambda'.
    pub fn of_pool(&self, p: Parts) -> (Values, Zeroizing<Vec<Big>>) {
        let count = self.sizes.signers;
        let mut out = Zeroizing::new(Vec::with_capacity(1 + KAPPA * count));
        let one = lagrange(p.set.len())[p.place] * self.lambda;
        out.push(one);
        for a in 0..count {
            add_times(one, &kappa_points(p, &self.pid, a).ints, &mut out);
        }
        let mut twin = Zeroizing::new(vec![self.twin]);
        handed(p, count, &self.pid, kind::POOL, 0, &mut out);
        #[cfg(feature = "lab")]
        self.bare(p, kind::POOL, 0, &mut out);
        handed_big(p, count, &self.pid, kind::POOL, 0, &mut twin);
        (out, twin)
    }

    /// The screens and factors of a series.
    pub fn screens(&self, p: Parts, series: usize) -> Screens {
        let (name, count) = (input(&self.pid, &[series]), self.sizes.signers);
        let mut prime = Zeroizing::new(Vec::with_capacity(1 + count));
        let mut binary = Zeroizing::new(Vec::with_capacity(1 + count));
        prime.extend_from_slice(&common(p, "pingo/helped-screen-p", &name, 1));
        prime.extend_from_slice(&common(p, "pingo/helped-factor-p", &name, count));
        binary.extend_from_slice(&binary::common(p.seeds, &self.small, "pingo/helped-screen-l", &name, 1));
        binary.extend_from_slice(&binary::common(
            p.seeds,
            &self.small,
            "pingo/helped-factor-l",
            &name,
            count,
        ));
        #[cfg(feature = "lab")]
        self.thin(p, &mut prime);
        Screens { prime, binary }
    }

    /// Appends the values at the places of one signer's masks.
    fn weigh(&self, p: Parts, series: usize, a: usize, sums: &[Fe], first: &[Fe], out: &mut Vec<Fe>) {
        let early = early_points(p, &self.pid, series, a);
        let late = late_points(p, &self.pid, series, a, self.sizes.folds());
        let one = lagrange(p.set.len())[p.place] * self.lambda;
        add_masks(self.sizes.coin, one, first, &early.ints, &late.ints, &late.fields, out);
        add_times(one, sums, out);
    }

    /// The point of Y for the series bits, and those for the first attempts of a block.
    fn of_bits(&self, p: Parts, series: usize) -> Zeroizing<Vec<Big>> {
        binary::bits(p.seeds, &self.small, SERIES, &input(&self.pid, &[series]), self.sizes.signers, 1)
    }

    fn of_scores(&self, p: Parts, b: usize, attempts: usize) -> Zeroizing<Vec<Big>> {
        binary::bits(p.seeds, &self.small, BIT, &input(&self.pid, &[b]), self.sizes.signers, attempts)
    }

    /// The polynomials of the first level on the points of the powers, times a weight, or none in the plain form.
    fn first(&self, series: usize, weight: Fe) -> Values {
        if !self.sizes.coin {
            return Zeroizing::new(Vec::new());
        }
        let mut first = self.basis.at(&self.powers[(TOP + 1) * series..(TOP + 1) * (series + 1)]);
        for x in 0..first.len() {
            first[x] = weight * first[x];
        }
        first
    }

    /// The values at the places of a series: those of the masks of each signer and nu a for each signer, and in L
    /// lambda' Y and nu' a' for each signer.
    pub fn of_series(&self, p: Parts, series: usize, s: &Screens) -> (Values, Zeroizing<Vec<Big>>) {
        let (count, t) = (self.sizes.signers, p.set.len());
        let (weight, small) = (lagrange(t)[p.place], binary::lagrange(t, p.place));
        let first = self.first(series, weight);
        let bits = self.bits(p, series, true);
        let mut out = Zeroizing::new(Vec::with_capacity(self.sizes.of_series()));
        for a in 0..count {
            self.weigh(p, series, a, &bits.points[SCORE_BITS * a..SCORE_BITS * (a + 1)], &first, &mut out);
        }
        let y = self.of_bits(p, series);
        let mut twin = Zeroizing::new(Vec::with_capacity(1 + count));
        twin.push(self.twin.times(&y[0]));
        for a in 0..count {
            out.push(weight * s.prime[1 + a] * s.prime[0]);
            twin.push(s.binary[1 + a].times(&s.binary[0]).scale(small));
        }
        handed(p, count, &self.pid, kind::SERIES, series, &mut out);
        #[cfg(feature = "lab")]
        self.bare(p, kind::SERIES, series, &mut out);
        handed_big(p, count, &self.pid, kind::SERIES, series, &mut twin);
        (out, twin)
    }

    /// The values lambda' Y_k at the places of the first attempts of a block.
    pub fn of_block(&self, p: Parts, b: usize, attempts: usize) -> Zeroizing<Vec<Big>> {
        let (count, mut y) = (self.sizes.signers, self.of_scores(p, b, attempts));
        for k in 0..attempts {
            y[k] = self.twin.times(&y[k]);
        }
        handed_big(p, count, &self.pid, kind::BLOCK, b, &mut y);
        y
    }
}

/// Adds a weight to the sum of each bit that is set. A sum has under 2^14 terms of 32 bits.
fn add_bits(x: u64, phi: &[u64; 8], sums: &mut [[u64; 8]]) {
    for l in 0..SCORE_BITS {
        let set = core::hint::black_box((x >> l) & 1).wrapping_neg();
        for h in 0..8 {
            sums[l][h] = sums[l][h].wrapping_add(set & phi[h]);
        }
    }
}

/// Counts the bits that are set.
fn count_bits(x: u64, sums: &mut [u16; SCORE_BITS]) {
    for l in 0..SCORE_BITS {
        sums[l] = sums[l].wrapping_add(((x >> l) & 1) as u16);
    }
}

#[cfg(feature = "lab")]
impl Held {
    /// With some rules left out.
    pub fn without(mut self, off: u32) -> Held {
        self.off = off;
        self
    }

    /// Takes the hand pads modulo P back.
    fn bare(&self, p: Parts, kind: u8, at: usize, values: &mut [Fe]) {
        if self.off & super::lab::HAND != 0 {
            let mut pads = vec![Fe::ZERO; values.len()];
            handed(p, self.sizes.signers, &self.pid, kind, at, &mut pads);
            values.iter_mut().zip(pads).for_each(|(x, y)| *x = *x - y);
        }
    }

    /// No screen, no factors, or the factors of the first series.
    fn thin(&self, p: Parts, prime: &mut [Fe]) {
        if self.off & super::lab::SCREEN != 0 {
            prime[0] = Fe::ZERO;
        }
        if self.off & super::lab::FACTORS != 0 {
            prime[1..].fill(Fe::ONE);
        }
        if self.off & super::lab::SERIES_IN_FACTORS != 0 {
            let name = input(&self.pid, &[0]);
            prime[1..].copy_from_slice(&common(p, "pingo/helped-factor-p", &name, self.sizes.signers));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pingo::params;

    /// Each kind, number, pool and pair has pads of its own in each field, and both ends of a pair read the same.
    #[test]
    fn hand_pads_serve_one_place() {
        let (set, d) = ([1, 2, 3, 0, 4], params::derive(&params::row(5, 5, 3).unwrap()));
        let pads = |place: usize, live: usize, pid: u8, kind, at| {
            let seeds = Seeds::new(&set, 2, place, vec![[0; 32]; 6]).unwrap();
            let p = Parts { d: &d, set: &set, place, seeds: &seeds, pairs: &[[7; 32]; 5] };
            let (mut x, mut y) = (hand(p, 3, live, "pingo/test", &[pid; 64], kind, at), [0; 32]);
            x.squeeze(&mut y);
            let (mut prime, mut binary) = ([Fe::ZERO], [Big::ZERO]);
            handed(p, 3, &[pid; 64], kind, at, &mut prime);
            handed_big(p, 3, &[pid; 64], kind, at, &mut binary);
            [y, prime[0].encode(), binary[0].encode()]
        };
        let mut seen = std::collections::BTreeSet::new();
        for (pid, kind, at) in [(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 1, 1), (0, 2, 1), (0, 2, 256), (1, 0, 0)]
        {
            for (helper, signer) in [(3, 0), (3, 1), (4, 0)] {
                let (there, here) =
                    (pads(helper, signer, pid, kind, at), pads(signer, helper, pid, kind, at));
                assert!(there[0] == here[0] && seen.insert(here[0]));
            }
            (0..5)
                .flat_map(|p| pads(p, 4 - p, pid, kind, at)[1..].to_vec())
                .for_each(|x| assert!(seen.insert(x)));
        }
        assert_eq!([kind::POOL, kind::SERIES, kind::BLOCK], [0, 1, 2]);
    }
}
