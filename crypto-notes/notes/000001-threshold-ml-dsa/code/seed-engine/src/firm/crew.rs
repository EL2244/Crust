//! Keys as wires: the keys of pairs and for covers among a set of preparers, from the seeds.
use super::sweep::Logs;
use super::sweep::Table;
use crate::Abort;
use crate::Set;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::k::K;
use crate::keys::Keys;
use crate::keys::Terms;
use crate::lanes;
use crate::lanes::LANES;
use crate::lanes::States;
use crate::program::members;
use crate::small::Small;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a call on seeds overwrites.
const STACK: usize = 1 << 15;

/// A holder's keys k_B for one key and one set of preparers.
#[derive(Clone)]
pub struct Crew {
    /// The preparers.
    pub preparers: Set,
    /// The name of the key.
    pub kid: Digest,
    /// The name of the set-up, and the holder.
    pub(crate) setup: Digest,
    pub(crate) me: usize,
    /// The key with each other preparer, by its number.
    pub(crate) pairs: Vec<Key>,
    /// The sets with this holder that have a key for covers, and these keys.
    pub(crate) sets: Vec<Set>,
    pub(crate) covers: Vec<Key>,
    /// Whether a cheater signs values of keys that its seeds do not give.
    #[cfg(feature = "lab")]
    pub(crate) lies: bool,
}

impl Drop for Crew {
    fn drop(&mut self) {
        self.pairs.zeroize();
        self.covers.zeroize();
    }
}

/// The pieces F(k_U; firm-key; the digest of set-up and kid, U, B), 32 bytes each.
struct Pieces {
    start: [u64; 25],
    keyed: States,
    states: States,
    block: [u8; 136],
}

impl Pieces {
    fn new(keys: &Keys, kid: &Digest) -> Pieces {
        let mut block = [0u8; 136];
        block[..64].copy_from_slice(&hash::digest("seed-engine/firm-key-name", &[&keys.name, kid]));
        block[72..75].copy_from_slice(&[0, 1, 0x04]);
        block[135] = 0x80;
        let start = lanes::prefix("KMAC", "seed-engine/firm-key");
        Pieces { start, keyed: States::new(), states: States::new(), block }
    }

    /// Takes the seeds with these places.
    fn key(&mut self, keys: &Keys, these: &[usize]) {
        let mut key = [0u8; 136];
        key[..5].copy_from_slice(&lanes::KEY_HEAD);
        self.keyed.start(&self.start);
        for l in 0..these.len() {
            key[5..37].copy_from_slice(&keys.seeds[these[l]]);
            self.keyed.absorb(l, &key);
        }
        self.keyed.permute();
        for l in 0..these.len() {
            self.block[64..68].copy_from_slice(&keys.sets[these[l]].to_le_bytes());
            self.keyed.absorb(l, &self.block);
        }
        key.zeroize();
    }

    /// The pieces of the seed in one lane for these sets, or those of all seeds for one set.
    fn make(&mut self, from: Option<usize>, sets: &[Set], which: &[usize]) {
        for w in 0..25 {
            self.states.words[w] =
                if let Some(l) = from { [self.keyed.words[w][l]; LANES] } else { self.keyed.words[w] };
        }
        for l in 0..which.len() {
            self.states.words[8][l] ^= (sets[which[l]] as u64) << 32;
        }
        self.states.permute();
    }

    fn add(&self, l: usize, to: &mut K) {
        for w in 0..4 {
            to.0[w] ^= self.states.words[w][l];
        }
    }

    fn add_all(&self, which: &[usize], sum: &mut [K]) {
        for i in 0..which.len() {
            self.add(i, &mut sum[which[i]]);
        }
    }

    /// Adds the pieces of the seed in lane l to the sums of the sets with these numbers.
    fn spread(&mut self, l: usize, sets: &[Set], into: &[usize], sum: &mut [K]) {
        for k in 0..into.len().div_ceil(LANES) {
            let which = group(into, k);
            self.make(Some(l), sets, which);
            self.add_all(which, sum);
        }
    }
}

/// Group k of LANES entries.
fn group(all: &[usize], k: usize) -> &[usize] {
    &all[LANES * k..all.len().min(LANES * (k + 1))]
}

fn mark(holds: &mut [Vec<u64>], n: usize, set: Set, i: usize) {
    for u in 0..n {
        holds[u][i / 64] |= ((set as u64 >> u) & 1) << (i % 64);
    }
}

/// Bit i of the row of holder u tells whether set i holds it.
fn rows(n: usize, sets: &[Set]) -> Vec<Vec<u64>> {
    let mut holds = vec![vec![0u64; sets.len().div_ceil(64)]; n];
    for i in 0..sets.len() {
        mark(&mut holds, n, sets[i], i);
    }
    holds
}

fn places(count: usize) -> Vec<usize> {
    let mut all = Vec::with_capacity(count);
    for at in 0..count {
        all.push(at);
    }
    all
}

fn join(met: &mut [u64], row: &[u64]) {
    for w in 0..met.len() {
        met[w] |= row[w];
    }
}

/// Marks the sets that meet this one.
fn meet(holds: &[Vec<u64>], mut left: Set, met: &mut [u64]) {
    met.fill(0);
    while left != 0 {
        join(met, &holds[left.trailing_zeros() as usize]);
        left &= left - 1;
    }
}

fn open(free: u64, w: usize, count: usize) -> bool {
    free != 0 && 64 * w + (free.trailing_zeros() as usize) < count
}

fn free_in(mut free: u64, w: usize, count: usize, into: &mut Vec<usize>) {
    while open(free, w, count) {
        into.push(64 * w + free.trailing_zeros() as usize);
        free &= free - 1;
    }
}

/// Appends the numbers of the sets that have no mark.
fn free(met: &[u64], count: usize, into: &mut Vec<usize>) {
    for w in 0..met.len() {
        free_in(!met[w], w, count, into);
    }
}

/// The sets that want keys, with room for the search among them.
struct Wanted {
    holds: Vec<Vec<u64>>,
    met: Vec<u64>,
    into: Vec<usize>,
}

impl Wanted {
    /// Adds the pieces of the seeds with these places.
    fn add(&mut self, keys: &Keys, pieces: &mut Pieces, these: &[usize], sets: &[Set], sum: &mut [K]) {
        for l in 0..these.len() {
            meet(&self.holds, keys.sets[these[l]], &mut self.met);
            free(&self.met, sets.len(), &mut self.into);
            pieces.spread(l, sets, &self.into, sum);
            self.into.clear();
        }
    }

    fn add_all(&mut self, keys: &Keys, pieces: &mut Pieces, sets: &[Set], sum: &mut [K]) {
        let all = places(keys.sets.len());
        for first in 0..all.len().div_ceil(LANES) {
            let these = group(&all, first);
            pieces.key(keys, these);
            self.add(keys, pieces, these, sets, sum);
        }
    }
}

fn encoded(sum: &[K]) -> Vec<Key> {
    let mut out = vec![[0u8; 32]; sum.len()];
    for i in 0..sum.len() {
        out[i] = key(&sum[i]);
    }
    out
}

/// The keys of these sets, each of which holds this holder.
pub(crate) fn sums(keys: &Keys, kid: &Digest, sets: &[Set]) -> Vec<Key> {
    let (holds, met) = (rows(keys.terms.n, sets), vec![0u64; sets.len().div_ceil(64)]);
    let (mut pieces, mut sum) = (Pieces::new(keys, kid), Zeroizing::new(vec![K::ZERO; sets.len()]));
    Wanted { holds, met, into: Vec::new() }.add_all(keys, &mut pieces, sets, &mut sum);
    encoded(&sum)
}

/// The 32 bytes of an element.
pub(crate) fn key(x: &K) -> Key {
    let mut out = [0; 32];
    for w in 0..4 {
        out[8 * w..8 * w + 8].copy_from_slice(&x.0[w].to_le_bytes());
    }
    out
}

/// Whether the terms have 3f + 1 holders on f + 1 slots, and the set has 2f + 1 or more of them.
pub fn admits(terms: &Terms, set: Set) -> bool {
    let (n, f) = (terms.n, terms.f);
    terms.valid()
        && n == 3 * f + 1
        && terms.slots == f + 1
        && set >> n == 0
        && set.count_ones() as usize > 2 * f
}

/// The sets with this holder.
fn with(all: &[Set], me: usize) -> Vec<Set> {
    let mut out = Vec::new();
    for i in 0..all.len() {
        if (all[i] >> me) & 1 == 1 {
            out.push(all[i]);
        }
    }
    out
}

/// Appends the pairs of this holder and the others.
fn paired(me: usize, others: &[usize], asked: &mut Vec<Set>) {
    for i in 0..others.len() {
        asked.push(1 << me | 1 << others[i]);
    }
}

/// Moves the keys from number first on to the places of the others.
fn moved(from: &mut [Key], first: usize, others: &[usize], to: &mut [Key]) {
    for i in 0..others.len() {
        to[others[i]] = from[first + i];
        from[first + i].zeroize();
    }
}

impl Crew {
    /// Order unless admits holds and the set holds this holder.
    pub fn new(keys: &Keys, kid: &Digest, preparers: Set) -> Result<Crew, Abort> {
        ct::wiped!(STACK, {
            if !admits(&keys.terms, preparers)
                || (preparers >> keys.me) & 1 == 0
                || !keys.tag.digest.is_empty()
            {
                return Err(Abort::Order);
            }
            let (others, all) = (members(preparers & !(1 << keys.me)), covers(&keys.terms, preparers));
            let (sets, mut asked) = (with(&all, keys.me), Vec::new());
            asked.extend_from_slice(&sets);
            paired(keys.me, &others, &mut asked);
            let (mut covers, mut pairs) = (sums(keys, kid, &asked), vec![[0; 32]; keys.terms.n]);
            moved(&mut covers, sets.len(), &others, &mut pairs);
            covers.truncate(sets.len());
            Ok(Crew {
                preparers,
                kid: *kid,
                setup: keys.name,
                me: keys.me,
                pairs,
                sets,
                covers,
                #[cfg(feature = "lab")]
                lies: false,
            })
        })
    }

    /// Whether it was made from these keys.
    pub fn fits(&self, keys: &Keys) -> bool {
        self.setup == keys.name && self.me == keys.me
    }

    /// The key of a pair or for covers with this holder.
    pub(crate) fn of(&self, set: Set) -> Option<&Key> {
        let other = set & !(1 << self.me);
        if other != set && other.count_ones() == 1 && other & self.preparers != 0 {
            return Some(&self.pairs[other.trailing_zeros() as usize]);
        }
        match self.sets.binary_search(&set) {
            Ok(i) => Some(&self.covers[i]),
            Err(_) => None,
        }
    }
}

/// The key that the signing layer takes from the key of a pair.
pub fn layer(kid: &Digest, pair: Set, key: &Key) -> Key {
    ct::wiped!(1 << 12, { hash::short(key, "seed-engine/firm-layer", &[kid, &pair.to_le_bytes()]) })
}

fn layered(kid: &Digest, others: &[usize], asked: &[Set], pairs: &[Key], out: &mut [Key]) {
    for i in 0..others.len() {
        out[others[i]] = layer(kid, asked[i], &pairs[i]);
    }
}

/// The layer keys of this holder with all others, by their numbers.
pub fn layers(keys: &Keys, kid: &Digest) -> Zeroizing<Vec<Key>> {
    ct::wiped!(STACK, {
        let (others, mut asked) = (members(((1 << keys.terms.n) - 1) & !(1 << keys.me)), Vec::new());
        paired(keys.me, &others, &mut asked);
        let (pairs, mut out) =
            (Zeroizing::new(sums(keys, kid, &asked)), Zeroizing::new(vec![[0; 32]; keys.terms.n]));
        layered(kid, &others, &asked, &pairs, &mut out);
        out
    })
}

/// The members with these ranks.
fn ranked(all: &[usize], ranks: Set) -> Set {
    let (ranks, mut set) = (members(ranks), 0);
    for k in 0..ranks.len() {
        set |= 1 << all[ranks[k]];
    }
    set
}

/// The sets that have a key for covers, rising: those of Terms::covers for as many holders and slots, by rank.
pub fn covers(terms: &Terms, preparers: Set) -> Vec<Set> {
    let all = members(preparers);
    if !admits(terms, preparers) {
        return Vec::new();
    }
    let mut out = Terms { n: all.len(), slots: all.len() - 2 * terms.f, ..*terms }.covers();
    for i in 0..out.len() {
        out[i] = ranked(&all, out[i]);
    }
    out
}

/// The places of the seeds whose sets miss this one.
fn apart(keys: &Keys, set: Set) -> Vec<usize> {
    let mut used = Vec::new();
    for at in 0..keys.sets.len() {
        if keys.sets[at] & set == 0 {
            used.push(at);
        }
    }
    used
}

impl Pieces {
    /// Adds the piece of each seed to the sum for the logarithm of its weight.
    fn sort(&self, keys: &Keys, phi: &Table, these: &[usize], order: usize, sum: &mut [K]) {
        for l in 0..these.len() {
            self.add(l, &mut sum[phi.of(keys.sets[these[l]]).0 % order]);
        }
    }

    fn sort_all(&mut self, keys: &Keys, phi: &Table, set: Set, order: usize, sum: &mut [K]) {
        let used = apart(keys, set);
        for first in 0..used.len().div_ceil(LANES) {
            let these = group(&used, first);
            self.key(keys, these);
            self.make(None, &[set], &[0; LANES]);
            self.sort(keys, phi, these, order, sum);
        }
    }
}

fn weighed(e: Small, logs: &Logs, sum: &[K]) -> K {
    let mut out = K::ZERO;
    for a in 0..logs.order {
        out = out.plus(&sum[a].times(&K::embed(e, logs.exp[a])));
    }
    out
}

/// This holder's point of k_B, in slot 0.
pub(crate) fn point(keys: &Keys, kid: &Digest, set: Set) -> K {
    ct::wiped!(STACK, {
        let (e, logs) = (keys.terms.small(), Logs::new(keys.terms.small()));
        let (phi, mut pieces) = (Table::phi(keys, &logs, 0), Pieces::new(keys, kid));
        let mut sum = Zeroizing::new(vec![K::ZERO; logs.order]);
        pieces.sort_all(keys, &phi, set, logs.order, &mut sum);
        weighed(e, &logs, &sum)
    })
}
