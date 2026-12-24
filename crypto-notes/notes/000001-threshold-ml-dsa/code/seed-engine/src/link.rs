//! The link between bits and residues. The run calls these steps around the rounds of the plan's link.
mod powers;
#[cfg(test)]
mod tests;
#[cfg(feature = "firm")]
pub mod trace;
mod tree;

use crate::Abort;
use crate::ext::Sink;
use crate::fp;
use crate::fp::P;
use crate::fq::F;
use crate::hash;
use crate::hash::Digest;
use crate::k::K;
use crate::k::Wide;
use crate::k::scale_add;
use crate::k::square_into;
use crate::keys::Long;
use crate::long::PAGE;
use crate::long::Reader;
use crate::program::Dealer;
use crate::program::Factors;
use crate::program::Link;
use crate::program::MODULI;
use crate::program::Numbers;
use crate::program::Place;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::SHORT_SUMS;
use crate::program::Wire;
use crate::rule;
use crate::small::Small;
use crate::store::Data;
use crate::store::Store;
use mldsa::Q;
use mldsa::keccak::Stream;
use mldsa::ring;
use powers::Chain;
use powers::LANES;
use powers::Row;
use powers::Tables;
use zeroize::Zeroize;

/// 1 / q modulo 2^64.
const Q_INVERSE: u64 = 1732267787797143553;
/// 1 / p modulo 2^64.
const P_INVERSE: u64 = 7497942008412795221;
/// Words of numbers whose bases are formed together.
const RUN: usize = 64;
/// The most sums of a modulus.
const MOST: usize = SHORT_SUMS;
/// 2^40 modulo q.
const HIGH: u64 = (1 << 40) % Q as u64;

/// What the second coin gives.
struct Powers {
    /// The digest of its round.
    g: Digest,
    /// For each modulus: the inverses of w^chi_t, the tables, and the factors w^eta + 1 of the leaves of N_t and of k_t.
    inverses: Vec<Vec<K>>,
    tables: Vec<Tables>,
    fixed: Vec<[Vec<Row>; 2]>,
    /// The bases of each vector of numbers of this party, which its list and its rows both read.
    bases: Vec<Vec<Row>>,
    /// The number of the dealer whose leaves are formed.
    dealer: usize,
}

/// A party's state in the link.
pub struct State {
    /// The weights of each vector of ties, one vector for each sum.
    pub weights: Vec<Vec<Vec<u32>>>,
    /// The given factors, in the same form.
    pub factors: Vec<Vec<Vec<u32>>>,
    /// Rules that tests leave out.
    pub without: u64,
    /// A cheating dealer starts its tree on the root that its note gives, and carries the lie down. With true it also
    /// fits one part to a coin.
    #[cfg(any(test, feature = "lab"))]
    pub lie: Option<bool>,
    powers: Option<Powers>,
}

/// The larger preimage of x under gamma. The product divides by 1023.
pub fn preimage(x: u32) -> u32 {
    let b = x.wrapping_add(((x as u64).wrapping_mul(8396809) >> 33) as u32);
    b.wrapping_sub(b >> 23)
}

/// The weight of bit i in gamma.
pub fn gamma_weight(i: usize) -> u32 {
    if i < 10 { 1 << i } else { 1023 << (i - 10) }
}

fn link(plan: &Plan) -> &Link {
    match &plan.link {
        Some(link) => link,
        None => panic!("the plan has no link"),
    }
}

/// The public reply of a place.
fn reply<'a>(plan: &Plan, store: &'a Store, p: Place) -> &'a Data {
    match plan.steps[p.0].public {
        Some(public) => store.public(public),
        None => panic!("the place has no public reply"),
    }
}

/// The mask and the wire of an input.
fn wires(plan: &Plan, p: Place) -> (Wire, Wire) {
    match (plan.steps[p.0].mask, plan.steps[p.0].out) {
        (Some(mask), Some(out)) => (mask, out),
        _ => panic!("the place is no input"),
    }
}

/// The expansion of the opened coin with this number, 1 or 2.
fn coin(plan: &Plan, rid: &Digest, store: &Store, number: u8) -> Stream {
    let mut bytes = Vec::with_capacity(32);
    reply(plan, store, link(plan).coins[number as usize - 1]).k()[0].encode(&mut bytes);
    hash::oracle("seed-engine/coin", &[rid, &[number], &bytes])
}

/// BelowQ or BelowP on the long stream, in its Keccak form, under a public key.
struct Weights {
    reader: Reader,
    key: Digest,
    /// The next block of the stream, the bytes at hand and the first of them that is unread.
    next: usize,
    held: Held,
    at: usize,
}

struct Held(Vec<u8>);

impl Sink for Held {
    fn take(&mut self, at: usize, bytes: &[u8]) {
        self.0[16 * at..16 * at + bytes.len()].copy_from_slice(bytes);
    }
}

impl Weights {
    /// Blocks that are read at once. Their bytes are a multiple of six.
    const BLOCKS: usize = 24 * PAGE;

    /// Under the next 64 bytes of the expansion.
    fn new(coin: &mut Stream) -> Weights {
        let mut key = [0; 64];
        coin.squeeze(&mut key);
        let (held, at) = (Held(vec![0; 16 * Weights::BLOCKS]), 16 * Weights::BLOCKS);
        Weights { reader: Reader::new(Long::Keccak), key, next: 0, held, at }
    }

    fn values(&mut self, count: usize, short: bool) -> Vec<u32> {
        let (mut out, mut n) = (vec![0u32; count + 1], 0);
        while n < count {
            if self.at == self.held.0.len() {
                self.reader.pour(&self.key, self.next, Weights::BLOCKS, &mut self.held);
                (self.next, self.at) = (self.next + Weights::BLOCKS, 0);
            }
            let (held, width) = (&self.held.0[self.at..], if short { 2 } else { 3 });
            let here = if held.len() / width < count - n { held.len() / width } else { count - n };
            for i in 0..if short { here } else { 0 } {
                out[n] = held[2 * i] as u32 | (held[2 * i + 1] as u32 & 3) << 8;
                n += (out[n] < fp::MOD) as usize;
            }
            for i in 0..if short { 0 } else { here } {
                let b = &held[3 * i..3 * i + 3];
                let x = b[0] as u32 | (b[1] as u32) << 8 | (b[2] as u32 & 127) << 16;
                out[n] = x;
                n += (x < Q) as usize;
            }
            self.at += width * here;
        }
        out.truncate(count);
        out
    }
}

/// Packs the low bits of some numbers, number t from lane bits * t on.
fn lanes(numbers: &[u64], bits: usize) -> Data {
    let mut out = vec![0u64; (bits * numbers.len()).div_ceil(64)];
    for t in 0..numbers.len() {
        crate::wire::copy_bits(&mut out, bits * t, &numbers[t..t + 1], 0, bits);
    }
    Data::Words(out)
}

/// The rows of factors for lanes bits * t + i, where the first has base[t] and the others follow the weights.
fn fixed(bases: &[K], weights: &[u32]) -> Vec<Row> {
    let (chain, bits) = (Chain::new(weights), weights.len());
    let (mut rows, mut out) = (chain.room(), vec![[K::ZERO; LANES]; (bits * bases.len()).div_ceil(LANES)]);
    rows[0][..bases.len()].copy_from_slice(bases);
    chain.run(&mut rows);
    for t in 0..bases.len() {
        for i in 0..bits {
            if let Some(row) = chain.rows[i] {
                out[(bits * t + i) / LANES][(bits * t + i) % LANES] = rows[row][t];
            }
        }
    }
    out
}

/// The same for the weights 2^i.
fn doubled(bases: &[K], bits: usize) -> Vec<Row> {
    let mut out = vec![[K::ZERO; LANES]; (bits * bases.len()).div_ceil(LANES)];
    for t in 0..bases.len() {
        let mut power = bases[t];
        for i in 0..bits {
            out[(bits * t + i) / LANES][(bits * t + i) % LANES] = power.plus(&K::ONE);
            power = power.square();
        }
    }
    out
}

/// The wires of bits that the link adds to the leaves of a dealer, each with its modulus and its side of fixed.
fn added(d: &Dealer) -> Vec<(Wire, usize, usize)> {
    let mut out = Vec::with_capacity(4);
    for k in 0..d.sums.len() {
        out.push((d.sums[k].nu_bits, d.sums[k].modulus, 0));
        out.push((d.sums[k].quotients, d.sums[k].modulus, 1));
    }
    out
}

fn weights_of(n: &Numbers) -> Vec<u32> {
    let mut out = Vec::with_capacity(n.bits.len());
    for i in 0..n.bits.len() {
        out.push(n.bits[i].1);
    }
    out
}

/// The first word of the leaves of each vector of numbers of a dealer, then of each added wire, and of the end.
fn starts(plan: &Plan, d: &Dealer) -> Vec<usize> {
    let (mut out, mut at, more) = (Vec::with_capacity(d.numbers.len() + 5), 0, added(d));
    for l in 0..d.numbers.len() {
        out.push(at);
        at += plan.numbers[d.numbers[l]].count.div_ceil(LANES) * plan.numbers[d.numbers[l]].bits.len();
    }
    for j in 0..more.len() {
        out.push(at);
        at += plan.count(more[j].0).div_ceil(LANES);
    }
    out.push(at);
    out
}

/// All ones where the bit of a lane is set. The barrier keeps the compiler from turning a mask into a jump.
#[inline(always)]
fn masks(bits: u64, out: &mut [u64; LANES]) {
    for a in 0..LANES {
        out[a] = ((bits >> a) & 1).wrapping_neg();
    }
    core::hint::black_box(out);
}

/// Writes the leaves 1 + beta w of one word of bits.
fn put_leaves(out: &mut Row, factors: &Row, bits: u64) {
    let mut mask = [0u64; LANES];
    masks(bits, &mut mask);
    for a in 0..LANES {
        let (w, mask) = (&factors[a].0, mask[a]);
        out[a] = K([(w[0] & mask) ^ 1, w[1] & mask, w[2] & mask, w[3] & mask]);
    }
}

/// The leaves of this party.
impl tree::Leaves<Plan, Store> for Powers {
    fn words(&self, plan: &Plan) -> usize {
        let d = &link(plan).dealers[self.dealer];
        starts(plan, d)[d.numbers.len() + 2 * d.sums.len()]
    }

    fn pour<S: tree::Sink>(&self, plan: &Plan, store: &Store, sink: &mut S) {
        let d = &link(plan).dealers[self.dealer];
        let (at, mut leaves) = (starts(plan, d), [K::ONE; LANES]);
        for l in 0..d.numbers.len() {
            let n = &plan.numbers[d.numbers[l]];
            let (chain, words) = (Chain::new(&weights_of(n)), n.count.div_ceil(LANES));
            let mut rows = chain.room();
            for word in 0..words {
                rows[0] = self.bases[d.numbers[l]][word];
                chain.run(&mut rows);
                for i in 0..n.bits.len() {
                    match chain.rows[i] {
                        Some(row) => {
                            put_leaves(&mut leaves, &rows[row], store.value(n.bits[i].0).words()[word])
                        }
                        None => leaves = [K::ONE; LANES],
                    }
                    sink.word(at[l] + i * words + word, &leaves);
                }
            }
        }
        let more = added(d);
        for j in 0..more.len() {
            let (bits, factors) = (store.value(more[j].0).words(), &self.fixed[more[j].1][more[j].2]);
            for word in 0..bits.len() {
                put_leaves(&mut leaves, &factors[word], bits[word]);
                sink.word(at[d.numbers.len() + j] + word, &leaves);
            }
        }
    }
}

/// The four words of one element for each lane.
#[derive(Clone)]
#[repr(align(64))]
struct Low([[u64; LANES]; 4]);

/// The sum of eq(u, n) times factor times point over some leaves of one dealer, or the 2^k-th root of such a sum.
struct Last {
    /// eq on the low six bits of n times z^c: word i of the element of lane a stands at [c][i][a].
    low: Vec<Low>,
    /// eq on the next eight bits or fewer, and on the rest.
    middle: Vec<K>,
    high: Vec<K>,
    /// One sum for each slot.
    sum: Vec<Wide>,
}

impl Drop for Last {
    fn drop(&mut self) {
        self.sum.zeroize();
    }
}

/// The depth from which roots cost less than the squares that they save.
const DEEP: usize = if cfg!(test) { 13 } else { 16 };

fn squared(v: &mut Vec<K>) {
    let mut out = vec![K::ZERO; v.len()];
    square_into(&mut out, v);
    *v = out;
}

/// The sums for k = 0 to most. A leaf with the factor (g + 1)^(2^k) adds g + 1 times the roots of eq and of its point
/// to sum number k, so that no power of g is formed.
fn lasts(e: Small, slots: usize, u: &[K], most: usize) -> Vec<Last> {
    let (mut roots, cut, mut out) = (u.to_vec(), if u.len() < 14 { u.len() } else { 14 }, Vec::new());
    roots.extend_from_slice(&K::powers(e)[..e.m]);
    for _ in 0..(256 - most) % 256 {
        squared(&mut roots);
    }
    let (six, mut all) = (powers::eq(&roots[..6]), vec![K::ZERO; e.m * LANES]);
    let (mut middle, mut high) = (powers::eq(&roots[6..cut]), powers::eq(&roots[cut..u.len()]));
    for c in 0..e.m {
        scale_add(&mut all[c * LANES..(c + 1) * LANES], &six, &roots[u.len() + c]);
    }
    for k in 0..most + 1 {
        let mut low = vec![Low([[0; LANES]; 4]); e.m];
        for c in 0..e.m {
            for a in 0..LANES {
                for i in 0..4 {
                    low[c].0[i][a] = all[c * LANES + a].0[i];
                }
            }
        }
        out.push(Last { low, middle: middle.clone(), high: high.clone(), sum: vec![Wide::default(); slots] });
        if k < most {
            squared(&mut all);
            squared(&mut middle);
            squared(&mut high);
        }
    }
    out.reverse();
    out
}

/// The whole sum in a slot.
fn total(lasts: &[Last], slot: usize) -> K {
    let mut out = K::ZERO;
    for k in 0..lasts.len() {
        out = out.square().plus(&lasts[lasts.len() - 1 - k].sum[slot].reduce());
    }
    out
}

/// The greatest k of the weights 2^k, if all weights are powers of two.
fn plain(n: &Numbers) -> Option<usize> {
    let (mut all, mut good) = (0, true);
    for i in 0..n.bits.len() {
        good &= n.bits[i].1.is_power_of_two();
        all |= n.bits[i].1;
    }
    if good && all > 0 { Some(all.ilog2() as usize) } else { None }
}

impl Last {
    /// Adds the leaves of word number at, whose points stand at word w of each plane.
    fn add(&mut self, (m, slot): (usize, usize), at: usize, factors: &Row, planes: &[u64], w: usize) {
        let sum = match m {
            2 => weighed::<2>(&self.low, factors, planes, w),
            4 => weighed::<4>(&self.low, factors, planes, w),
            _ => weighed::<8>(&self.low, factors, planes, w),
        };
        self.sum[slot].add_product(&sum, &self.middle[at % 256].times(&self.high[at / 256]));
    }
}

/// The sum over 64 lanes of the factor times the entry of low times the point, which is a sum of masked entries.
fn weighed<const M: usize>(low: &[Low], factors: &Row, planes: &[u64], w: usize) -> K {
    let (words, mut mask, mut points) = (planes.len() / M, [[0u64; LANES]; M], [K::ZERO; LANES]);
    let low = &low[..M];
    for c in 0..M {
        masks(planes[c * words + w], &mut mask[c]);
    }
    for a in 0..LANES {
        let mut sum = [0u64; 4];
        for c in 0..M {
            for i in 0..4 {
                sum[i] ^= low[c].0[i][a] & mask[c][a];
            }
        }
        points[a] = K(sum);
    }
    K::dot(&points, factors)
}

impl State {
    /// Before round 1: a dealer enters the bits of its N_t.
    pub fn start(plan: &Plan, me: usize, store: &mut Store, without: u64) -> State {
        let dealers = &link(plan).dealers;
        for p in 0..dealers.len() {
            for k in 0..if dealers[p].owner == me { dealers[p].sums.len() } else { 0 } {
                let (sums, mut n) = (dealers[p].sums[k], [0u64; MOST]);
                let m = MODULI[sums.modulus];
                for t in 0..m.sums {
                    let nu = store.value(sums.nu).residues()[t];
                    n[t] = if sums.modulus == 0 { preimage(nu) } else { nu } as u64;
                }
                store.values[sums.nu_bits.0] = lanes(&n[..m.sums], m.bits);
                n.zeroize();
            }
        }
        State {
            weights: Vec::new(),
            factors: vec![Vec::new(); plan.factors.len()],
            without,
            #[cfg(any(test, feature = "lab"))]
            lie: None,
            powers: None,
        }
    }

    /// After the first coin: the weights of the ties.
    pub fn weigh(&mut self, plan: &Plan, rid: &Digest, store: &Store) {
        let mut keys = coin(plan, rid, store, 1);
        let mut r = [Weights::new(&mut keys), Weights::new(&mut keys)];
        for i in 0..plan.ties.len() {
            if rule::off(self.without, rule::TIE_WEIGHTS) {
                keys = coin(plan, rid, store, 1);
                r = [Weights::new(&mut keys), Weights::new(&mut keys)];
            }
            let (m, mut sums) = (plan.modulus(i), Vec::with_capacity(MOST));
            for _ in 0..MODULI[m].sums {
                sums.push(r[m].values(plan.tied(i), m == 1));
            }
            self.weights.push(sums);
        }
    }

    /// Whether given factors have the form that their numbers read.
    fn complete(&self, plan: &Plan) -> bool {
        let mut good = self.factors.len() >= plan.factors.len() && self.weights.len() == plan.ties.len();
        for slot in 0..plan.factors.len() {
            good &= slot < self.factors.len() && self.factors[slot].len() == MODULI[0].sums;
            for t in 0..MODULI[0].sums {
                good = good && self.factors[slot][t].len() == plan.factors[slot];
            }
        }
        good
    }

    /// The factors of the numbers of one word, with zeros past the last.
    fn exponents(&self, n: &Numbers, word: usize) -> [[u32; LANES]; MOST] {
        let (mut out, first) = ([[0u32; LANES]; MOST], word * LANES);
        let here = if n.count - first < LANES { n.count - first } else { LANES };
        for t in 0..MODULI[n.modulus].sums {
            match n.factors {
                Factors::Given(slot) => {
                    out[t][..here].copy_from_slice(&self.factors[slot][t][first..first + here])
                }
                Factors::Direct(tie, a) => {
                    out[t][..here].copy_from_slice(&self.weights[tie.0][t][first..first + here]);
                    for l in 0..if a != 1 { LANES } else { 0 } {
                        out[t][l] =
                            if n.modulus == 0 { ring::mul(out[t][l], a) } else { fp::mul(out[t][l], a) };
                    }
                }
            }
        }
        out
    }

    /// The bases of the words from first on. Each table serves all of them in turn, so that it stays in the cache.
    fn bases(&self, n: &Numbers, tables: &Tables, first: usize, out: &mut [Row]) {
        let (from, mut scaled) = (first * LANES, Vec::new());
        let end = if n.count - from < LANES * out.len() { n.count } else { from + LANES * out.len() };
        for t in 0..MODULI[n.modulus].sums {
            match n.factors {
                Factors::Given(slot) => tables.apply(t, &self.factors[slot][t][from..end], out),
                Factors::Direct(tie, 1) => tables.apply(t, &self.weights[tie.0][t][from..end], out),
                Factors::Direct(tie, a) => {
                    scaled.clear();
                    for l in from..end {
                        let x = self.weights[tie.0][t][l];
                        scaled.push(if n.modulus == 0 { ring::mul(x, a) } else { fp::mul(x, a) });
                    }
                    tables.apply(t, &scaled, out);
                }
            }
        }
    }

    /// The sums Z_t of a dealer under one modulus, as two words cut at bit 40.
    fn totals(&self, plan: &Plan, d: &Dealer, modulus: usize, store: &Store) -> [[u64; 2]; MOST] {
        let mut z = [[0u64; 2]; MOST];
        for l in 0..d.numbers.len() {
            let n = &plan.numbers[d.numbers[l]];
            for word in 0..if n.modulus == modulus { n.count.div_ceil(LANES) } else { 0 } {
                let (v, factors) = (numbers(n, store, word), self.exponents(n, word));
                for t in 0..MODULI[modulus].sums {
                    let sum = weighed_sum(z[t][0], &factors[t], &v);
                    z[t] = [sum & ((1 << 40) - 1), z[t][1].wrapping_add(sum >> 40)];
                }
            }
        }
        z
    }

    /// Before the round of the notes: a dealer hands in the e_t and enters the bits of the k_t. Order if a vector of
    /// factors is missing.
    pub fn sums(&mut self, plan: &Plan, me: usize, store: &mut Store) -> Result<(), Abort> {
        if !self.complete(plan) {
            return Err(Abort::Order);
        }
        let dealers = &link(plan).dealers;
        for p in 0..dealers.len() {
            let d = &dealers[p];
            for i in 0..if d.owner == me { d.sums.len() } else { 0 } {
                let (sums, m) = (d.sums[i], MODULI[d.sums[i].modulus]);
                let (mut z, mut e, mut k) =
                    (self.totals(plan, d, sums.modulus, store), vec![0u32; m.sums], [0u64; MOST]);
                for t in 0..m.sums {
                    let (nu, whole) = (store.value(sums.nu).residues()[t], z[t][1] << 40 | z[t][0]);
                    e[t] = if sums.modulus == 0 {
                        ring::sub(ring::reduce(z[t][1].wrapping_mul(HIGH).wrapping_add(z[t][0])), nu)
                    } else {
                        fp::sub(fp::reduce_word(whole), nu)
                    };
                    let low = whole.wrapping_sub(e[t] as u64).wrapping_sub(nu as u64);
                    k[t] =
                        low.wrapping_add(m.value as u64).wrapping_mul([Q_INVERSE, P_INVERSE][sums.modulus]);
                }
                store.values[sums.quotients.0] = lanes(&k[..m.sums], m.quotient);
                store.handed[sums.gaps.0] = Data::Residues(e);
                z.zeroize();
                k.zeroize();
            }
        }
        Ok(())
    }

    /// The powers that the second coin gives.
    fn expand(plan: &Plan, rid: &Digest, g: &Digest, store: &Store) -> Powers {
        let (mut s, mut gamma) = (coin(plan, rid, store, 2), Vec::new());
        let (mut inverses, mut tables, mut factors) = (Vec::new(), Vec::new(), Vec::new());
        for i in 0..23 {
            gamma.push(gamma_weight(i));
        }
        for m in 0..1 + plan.linked(Ring::P26).0 as usize {
            let (mut bases, mut over, mut scaled, mut count) = (Vec::new(), Vec::new(), Vec::new(), 0);
            for t in 0..MODULI[m].sums {
                let mut chi = K::draw(&mut s).0;
                while chi == [u64::MAX; 4] {
                    chi = K::draw(&mut s).0;
                }
                bases.push(K::GENERATOR.power(&chi));
                over.push(bases[t].inverse());
                scaled.push(short_power(&over[t], MODULI[m].value));
            }
            for l in 0..plan.numbers.len() {
                count += (plan.numbers[l].modulus == m) as usize * plan.numbers[l].count;
            }
            let first = if m == 0 { fixed(&over, &gamma) } else { doubled(&over, MODULI[m].bits) };
            factors.push([first, doubled(&scaled, MODULI[m].quotient)]);
            tables.push(Tables::new(&bases, MODULI[m].bits, count));
            inverses.push(over);
        }
        Powers {
            g: *g,
            inverses,
            tables,
            fixed: factors,
            bases: vec![Vec::new(); plan.numbers.len()],
            dealer: 0,
        }
    }

    fn coins(&self, g: &Digest, owner: usize) -> tree::Coins {
        tree::Coins::new(g, owner, !rule::off(self.without, rule::TREE_COINS))
    }

    /// After the second coin, with the digest g of its round: a dealer enters the values of its list.
    pub fn prove(&mut self, plan: &Plan, me: usize, rid: &Digest, g: &Digest, store: &mut Store) {
        let (mut powers, dealers) = (State::expand(plan, rid, g, store), &link(plan).dealers);
        for p in 0..dealers.len() {
            let d = &dealers[p];
            if d.owner == me {
                for l in 0..d.numbers.len() {
                    let n = &plan.numbers[d.numbers[l]];
                    let mut rows = vec![[K::ZERO; LANES]; n.count.div_ceil(LANES)];
                    for run in 0..rows.len().div_ceil(RUN) {
                        let end = if rows.len() < RUN * (run + 1) { rows.len() } else { RUN * (run + 1) };
                        self.bases(n, &powers.tables[n.modulus], RUN * run, &mut rows[RUN * run..end]);
                    }
                    powers.bases[d.numbers[l]] = rows;
                }
                let ((mask, out), mut coins) = (wires(plan, d.list), self.coins(g, me));
                #[cfg(any(test, feature = "lab"))]
                if let Some(fit) = self.lie {
                    coins.lie = Some((State::root(plan, d, &powers, store), fit));
                }
                powers.dealer = p;
                let list = tree::prove(&powers, plan, store, d.depth, store.value(mask).k(), &mut coins);
                store.values[out.0] = Data::K(list);
            }
        }
        self.powers = Some(powers);
    }

    /// w^y, from the note of a dealer.
    fn root(plan: &Plan, d: &Dealer, powers: &Powers, store: &Store) -> K {
        let mut out = K::ONE;
        for k in 0..d.sums.len() {
            let (e, m) = (reply(plan, store, d.sums[k].gaps).residues(), d.sums[k].modulus);
            for t in 0..e.len() {
                out = out.times(&short_power(&powers.inverses[m][t], MODULI[m].value - e[t]));
            }
        }
        out
    }

    /// Adds the leaves of all vectors of numbers that share the factors and weights of vector first, and notes them in
    /// done.
    fn add_shared(
        &self,
        plan: &Plan,
        first: usize,
        powers: &Powers,
        store: &Store,
        points: &[Vec<K>],
        sums: &mut [Vec<Last>],
        done: &mut [bool],
    ) {
        let (dealers, n, e) = (&link(plan).dealers, &plan.numbers[first], plan.terms.small());
        let (mut users, mut kept, mut rooted) = (Vec::new(), first, plain(n).is_some());
        for p in 0..dealers.len() {
            let mut at = 0;
            for l in 0..dealers[p].numbers.len() {
                let (number, other) = (dealers[p].numbers[l], &plan.numbers[dealers[p].numbers[l]]);
                if alike(n, other) {
                    users.push((p, number, at));
                    done[number] = true;
                    rooted &= dealers[p].depth >= DEEP;
                    if sums[p].is_empty() {
                        sums[p] = lasts(e, plan.terms.slots, &points[p], most(plan, &dealers[p]));
                    }
                    if !powers.bases[number].is_empty() {
                        kept = number;
                    }
                }
                at += other.count.div_ceil(LANES) * other.bits.len();
            }
        }
        let (chain, words) = (Chain::new(&weights_of(n)), n.count.div_ceil(LANES));
        let (mut rows, mut bases) =
            (chain.room(), vec![[K::ZERO; LANES]; if words < RUN { words } else { RUN }]);
        for run in 0..words.div_ceil(RUN) {
            let (from, here) = (RUN * run, if words - RUN * run < RUN { words - RUN * run } else { RUN });
            if powers.bases[kept].is_empty() {
                self.bases(n, &powers.tables[n.modulus], from, &mut bases[..here]);
            } else {
                bases[..here].copy_from_slice(&powers.bases[kept][from..from + here]);
            }
            for word in 0..if rooted { here } else { 0 } {
                for a in 0..LANES {
                    bases[word][a].0[0] ^= 1;
                }
            }
            for step in 0..if rooted { users.len() * n.bits.len() } else { 0 } {
                let ((p, l, at), i) = (users[step / n.bits.len()], step % n.bits.len());
                let (wire, sum) = (plan.numbers[l].bits[i].0, &mut sums[p][n.bits[i].1.ilog2() as usize]);
                let (planes, slot) = (store.point(wire).words(), plan.nodes[wire.0].slot);
                for word in 0..here {
                    sum.add((e.m, slot), at + i * words + from + word, &bases[word], planes, from + word);
                }
            }
            for word in from..if rooted { from } else { from + here } {
                rows[0] = bases[word - from];
                chain.run(&mut rows);
                for step in 0..users.len() * n.bits.len() {
                    let ((p, l, at), i) = (users[step / n.bits.len()], step % n.bits.len());
                    if let Some(row) = chain.rows[i] {
                        let wire = plan.numbers[l].bits[i].0;
                        let (planes, slot) = (store.point(wire).words(), plan.nodes[wire.0].slot);
                        sums[p][0].add((e.m, slot), at + i * words + word, &rows[row], planes, word);
                    }
                }
            }
        }
    }

    /// After the lists: the points of the given wires of each dealer's rows.
    pub fn rows(&mut self, plan: &Plan, store: &mut Store) {
        let powers = match self.powers.take() {
            Some(powers) => powers,
            None => panic!("prove comes first"),
        };
        let (dealers, e) = (&link(plan).dealers, plan.terms.small());
        let (mut sums, mut ends, mut points) = (Vec::new(), Vec::with_capacity(dealers.len()), Vec::new());
        for p in 0..dealers.len() {
            let d = &dealers[p];
            let (listed, own) = (reply(plan, store, d.list).k(), store.point(wires(plan, d.list).1).k());
            let root = State::root(plan, d, &powers, store);
            let claims = tree::follow(&root, d.depth, listed, own, &mut self.coins(&powers.g, d.owner));
            store.points[d.left.0] = Data::K(claims.left);
            store.points[d.right.0] = Data::K(claims.right);
            store.points[d.claims.0] = Data::K(claims.claims);
            sums.push(Vec::new());
            ends.push(claims.last);
            points.push(claims.u);
        }
        let mut done = vec![false; plan.numbers.len()];
        for p in 0..dealers.len() {
            let (d, more, at) = (&dealers[p], added(&dealers[p]), starts(plan, &dealers[p]));
            for l in 0..d.numbers.len() {
                if !done[d.numbers[l]] {
                    self.add_shared(plan, d.numbers[l], &powers, store, &points, &mut sums, &mut done);
                }
            }
            for j in 0..more.len() {
                let (planes, factors) = (store.point(more[j].0).words(), &powers.fixed[more[j].1][more[j].2]);
                for word in 0..planes.len() / e.m {
                    sums[p][0].add((e.m, 0), at[d.numbers.len() + j] + word, &factors[word], planes, word);
                }
            }
            let mut parts = Vec::with_capacity(plan.terms.slots);
            parts.push(ends[p].plus(&K::ONE).plus(&total(&sums[p], 0)));
            for s in 1..plan.terms.slots {
                parts.push(total(&sums[p], s));
            }
            store.points[d.last.0] = Data::K(parts);
            sums[p] = Vec::new();
        }
        ends.zeroize();
    }

    /// The points of the tested wire of the ties under a modulus, one for each of the first slots.
    pub fn gap(&self, plan: &Plan, store: &Store, modulus: usize, slots: usize) -> Data {
        let (dealers, mut out) = (&link(plan).dealers, vec![[0u32; fp::DEGREE]; plan.terms.slots]);
        let m = MODULI[modulus].value;
        for p in 0..dealers.len() {
            for k in 0..dealers[p].sums.len() {
                let sums = dealers[p].sums[k];
                let (nu, e) = (store.point(sums.nu).residues(), reply(plan, store, sums.gaps).residues());
                for t in 0..if sums.modulus == modulus { nu.len() } else { 0 } {
                    out[0][t] = modulo(m, out[0][t].wrapping_add(nu[t]).wrapping_add(e[t]) as u64);
                }
            }
        }
        for i in 0..plan.ties.len() {
            let mut at = 0;
            for k in 0..if plan.modulus(i) == modulus { plan.ties[i].len() } else { 0 } {
                let (side, slot) =
                    (store.point(plan.ties[i][k]).residues(), plan.nodes[plan.ties[i][k].0].slot);
                let to = if rule::off(self.without, rule::TIE_SLOTS) { 0 } else { slot };
                for t in 0..self.weights[i].len() {
                    let sum = inner(m, &self.weights[i][t][at..at + side.len()], side);
                    out[to][t] = modulo(m, out[to][t].wrapping_add(m).wrapping_sub(sum) as u64);
                }
                at += side.len();
            }
        }
        let (mut f, mut p) = (vec![F::ZERO; slots], vec![P::ZERO; slots]);
        for s in 0..slots {
            f[s].0.copy_from_slice(&out[s][..crate::fq::DEGREE]);
            p[s].0 = out[s];
        }
        out.zeroize();
        let (long, short) = (Data::F(f), Data::P(p));
        if modulus == 0 { long } else { short }
    }
}

/// Adds a weight where a mask is set.
#[inline(always)]
fn add_masked(v: &mut [u64; LANES], weight: u64, mask: &[u64; LANES]) {
    for a in 0..LANES {
        v[a] = v[a].wrapping_add(weight & mask[a]);
    }
}

/// The numbers of one word of lanes.
#[inline(always)]
fn numbers(n: &Numbers, store: &Store, word: usize) -> [u64; LANES] {
    let (mut v, mut mask) = ([0u64; LANES], [0u64; LANES]);
    for i in 0..n.bits.len() {
        masks(store.value(n.bits[i].0).words()[word], &mut mask);
        add_masked(&mut v, n.bits[i].1 as u64, &mask);
    }
    v
}

/// first plus the sum of factors times numbers.
#[inline(always)]
fn weighed_sum(first: u64, factors: &[u32; LANES], v: &[u64; LANES]) -> u64 {
    let mut sum = first;
    for a in 0..LANES {
        sum = sum.wrapping_add((factors[a] as u64).wrapping_mul(v[a] as u32 as u64));
    }
    sum
}

/// x to a public power under 2^23.
fn short_power(x: &K, e: u32) -> K {
    let mut out = K::ONE;
    for i in 0..23 {
        out = out.square();
        if (e >> (22 - i)) & 1 == 1 {
            out = out.times(x);
        }
    }
    out
}

/// x modulo q or p, for x under 2^52.
#[inline(always)]
fn modulo(m: u32, x: u64) -> u32 {
    if m == Q { ring::reduce(x) } else { fp::reduce_word(x) }
}

/// Whether two vectors of numbers have the same factors and weights.
fn alike(a: &Numbers, b: &Numbers) -> bool {
    a.factors == b.factors && weights_of(a) == weights_of(b)
}

/// The greatest root that the leaves of a dealer take.
fn most(plan: &Plan, d: &Dealer) -> usize {
    let mut out = 0;
    for l in 0..if d.depth >= DEEP { d.numbers.len() } else { 0 } {
        if let Some(k) = plain(&plan.numbers[d.numbers[l]])
            && k > out
        {
            out = k;
        }
    }
    out
}

/// The inner product modulo q or p. A run of 56 products and a residue stays under 2^52.
fn inner(m: u32, a: &[u32], b: &[u32]) -> u32 {
    let mut out = 0u32;
    for run in 0..a.len().div_ceil(56) {
        let (first, mut sum) = (56 * run, out as u64);
        let end = if a.len() - first < 56 { a.len() } else { first + 56 };
        for i in first..end {
            sum = sum.wrapping_add((a[i] as u64).wrapping_mul(b[i] as u64));
        }
        out = modulo(m, sum);
    }
    out
}
