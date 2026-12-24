//! The first kind: what helpers deposit at the coordinator after their passes, and the hand pads under it.
use crate::Abort;
use crate::items::Blinds;
use crate::items::Kit;
use crate::items::Nonce;
use crate::key::Share;
use crate::kits;
use crate::rule;
use crate::view::Limits;
use mldsa::Stream;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::prime;
use seed_engine::prime::Six;
use seed_engine::program::members;
use seed_engine::small::Small;
use seed_engine::wire;
use zeroize::Zeroize;

/// The values of Gamma that a key holds.
pub const GAMMA: usize = 128;
/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 14;

/// A list of values modulo P and over K.
#[derive(Default)]
pub struct Both {
    /// Those in the field of P^6 elements.
    pub p: Vec<Six>,
    /// Those in K.
    pub k: Vec<K>,
}

impl Drop for Both {
    fn drop(&mut self) {
        self.p.zeroize();
        self.k.zeroize();
    }
}

/// The places of one item: the pool itself, a kit, or a nonce of a batch.
#[derive(Clone, Copy)]
pub enum Places {
    /// lambda times Gamma and 1, and lambda' times 1.
    Pool,
    /// lambda times the mask and the factors times the screen, lambda' times 63 products and the twins.
    Kit(usize),
    /// lambda times u.
    Nonce(Digest, usize),
}

impl Places {
    /// The numbers of values in both fields, among t signers.
    pub fn sizes(self, t: usize) -> (usize, usize) {
        match self {
            Places::Pool => (GAMMA + 1, 1),
            Places::Kit(_) => (1 + t, 63 + t),
            Places::Nonce(..) => (256, 0),
        }
    }

    /// Bytes of the deposits.
    pub fn bytes(self, t: usize) -> usize {
        wire::bytes(6 * self.sizes(t).0, 49) + 32 * self.sizes(t).1
    }

    fn stream(self, key: &Key, label: &str, pool: &Digest, helper: usize, signer: usize) -> Stream {
        let (kind, batch, index) = match self {
            Places::Pool => (0, [0; 64], 0),
            Places::Kit(i) => (1, [0; 64], i),
            Places::Nonce(batch, i) => (2, batch, i),
        };
        let tail = [helper as u8, signer as u8, kind, index as u8, (index >> 8) as u8];
        hash::prf(key, label, &[pool, &batch, &tail])
    }
}

impl Both {
    /// Zeros.
    pub fn zeros((p, k): (usize, usize)) -> Both {
        Both { p: vec![Six::default(); p], k: vec![K::ZERO; k] }
    }

    /// Adds the next elements of two streams, or subtracts them.
    pub(crate) fn shift(&mut self, over_p: &mut Stream, over_k: &mut Stream, add: bool) {
        for i in 0..self.p.len() {
            let pad = Six::draw(over_p);
            self.p[i] = if add { self.p[i].plus(&pad) } else { self.p[i].minus(&pad) };
        }
        for i in 0..self.k.len() {
            self.k[i] = self.k[i].plus(&K::draw(over_k));
        }
    }

    /// Adds the hand pads of one pair.
    fn pad(&mut self, places: Places, key: &Key, pool: &Digest, helper: usize, signer: usize) {
        let mut over_p = places.stream(key, "serac/hand-p", pool, helper, signer);
        let mut over_k = places.stream(key, "serac/hand-k", pool, helper, signer);
        self.shift(&mut over_p, &mut over_k, true);
    }

    /// Appends the values, which are public now.
    pub fn encode(&self, out: &mut Vec<u8>) {
        let mut all = Vec::with_capacity(6 * self.p.len());
        ct::open_slice(&self.p);
        ct::open_slice(&self.k);
        for i in 0..self.p.len() {
            all.extend_from_slice(&self.p[i].0);
        }
        wire::put_wide(out, &all, 49);
        for i in 0..self.k.len() {
            self.k[i].encode(out);
        }
    }

    /// Adds values from exactly their bytes.
    pub fn add(&mut self, b: &[u8]) -> Result<(), Abort> {
        let first = wire::bytes(6 * self.p.len(), 49);
        if b.len() != first + 32 * self.k.len() {
            return Err(Abort::Malformed);
        }
        let all = prime::take(&b[..first], 6 * self.p.len())?;
        for i in 0..self.p.len() {
            self.p[i] = self.p[i].plus(&Six::of(&all[6 * i..]));
        }
        for i in 0..self.k.len() {
            self.k[i] = self.k[i].plus(&K::decode(&b[first + 32 * i..]));
        }
        Ok(())
    }
}

/// The sum of a signer's hand pads with all helpers.
pub(crate) fn hands(
    limits: &Limits,
    me: usize,
    layer: &[Key],
    pool: &Digest,
    places: Places,
    (s, all): (Set, Set),
) -> Both {
    let (mut out, helpers) = (Both::zeros(places.sizes(s.count_ones() as usize)), members(all & !s));
    for i in 0..if limits.holds(rule::HANDS) { helpers.len() } else { 0 } {
        #[cfg(feature = "sealed")]
        if let Some(kid) = &limits.kid {
            out.pad_under(places, &layer[helpers[i]], (kid, pool), helpers[i], me);
            continue;
        }
        out.pad(places, &layer[helpers[i]], pool, helpers[i], me);
    }
    out
}

/// The weights of a holder over a panel, modulo P and in K.
pub(crate) fn weights(e: Small, panel: Set, me: usize) -> (u64, K) {
    (prime::lagrange(panel, me), K::embed(e, e.lagrange(panel, me)))
}

/// A secret point in E as an element of K.
pub(crate) fn embed(z: &[K; 8], point: u8) -> K {
    let mut out = [0; 4];
    for c in 0..8 {
        let (row, mask) = (z[c].0, core::hint::black_box(((point as u64 >> c) & 1).wrapping_neg()));
        for w in 0..4 {
            out[w] ^= row[w] & mask;
        }
    }
    K(out)
}

/// The point of b(D) less 1, from the products of a kit and a public D.
pub(crate) fn failing(kit: &Kit, d: u64) -> u8 {
    let (cells, mut point) = (kits::verdict(d) ^ 1, 0);
    for a in 0..64 {
        if (cells >> a) & 1 == 1 {
            point ^= kit.products[a];
        }
    }
    point
}

/// Weighs the products, pads them for each signer and appends them.
fn send(
    (share, limits): (&Share, &Limits),
    layer: &[Key],
    pool: &Digest,
    places: Places,
    sets: (Set, Set),
    mut x: Both,
    out: &mut Vec<u8>,
) {
    let (signers, w) = (members(sets.0), weights(share.group.profile.cores.small(), sets.1, share.me));
    for i in 0..x.p.len() {
        x.p[i] = x.p[i].scale(w.0);
    }
    for i in 0..x.k.len() {
        x.k[i] = x.k[i].times(&w.1);
    }
    for i in 0..if limits.holds(rule::HANDS) { signers.len() } else { 0 } {
        #[cfg(feature = "sealed")]
        if let Some(kid) = &limits.kid {
            x.pad_under(places, &layer[signers[i]], (kid, pool), share.me, signers[i]);
            continue;
        }
        x.pad(places, &layer[signers[i]], pool, share.me, signers[i]);
    }
    x.encode(out);
}

/// The products at the places of a pool.
fn at_pool(share: &Share, blinds: &Blinds) -> Both {
    let mut x = Both::zeros(Places::Pool.sizes(share.group.profile.t));
    for i in 0..GAMMA {
        x.p[i] = blinds.0.scale(share.gamma[i]);
    }
    (x.p[GAMMA], x.k[0]) = (blinds.0, blinds.1);
    x
}

/// The products at the places of a kit.
fn at_kit(t: usize, z: &[K; 8], blinds: &Blinds, kit: &Kit) -> Both {
    let mut x = Both::zeros(Places::Kit(0).sizes(t));
    x.p[0] = blinds.0.scale(kit.mask);
    for a in 1..64 {
        x.k[a - 1] = blinds.1.times(&embed(z, kit.products[a]));
    }
    for i in 0..t {
        x.p[1 + i] = kit.factors[i].0.times(&kit.screens.0);
        x.k[63 + i] = kit.factors[i].1.times(&kit.screens.1);
    }
    x
}

/// The products at the places of a nonce.
fn at_nonce(blinds: &Blinds, nonce: &Nonce) -> Both {
    let mut x = Both::zeros((256, 0));
    for i in 0..256 {
        x.p[i] = blinds.0.scale(nonce.u[i]);
    }
    x
}

/// A helper's deposits after its pass of a pool: those of the pool, then those of each kit. It sends them once per pass.
pub fn of_pool(
    (share, limits): (&Share, &Limits),
    layer: &[Key],
    pool: &Digest,
    blinds: &Blinds,
    kits: &[Kit],
) -> Vec<u8> {
    ct::wiped!(STACK, {
        let (t, z) = (share.group.profile.t, K::powers(share.group.profile.cores.small()));
        let mut out = Vec::with_capacity(Places::Pool.bytes(t) + kits.len() * Places::Kit(0).bytes(t));
        let sets = (kits[0].signers, kits[0].preparers);
        send((share, limits), layer, pool, Places::Pool, sets, at_pool(share, blinds), &mut out);
        for y in 0..kits.len() {
            let x = at_kit(t, &z, blinds, &kits[y]);
            send((share, limits), layer, pool, Places::Kit(y), sets, x, &mut out);
        }
        out
    })
}

/// A helper's deposits after its pass of a batch of nonces that names the pool. It sends them once per pass.
pub fn of_nonces(
    (share, limits): (&Share, &Limits),
    layer: &[Key],
    pool: &Digest,
    blinds: &Blinds,
    batch: &Digest,
    nonces: &[Nonce],
) -> Vec<u8> {
    ct::wiped!(STACK, {
        let mut out = Vec::with_capacity(nonces.len() * Places::Nonce(*batch, 0).bytes(0));
        for y in 0..nonces.len() {
            let (x, sets) = (at_nonce(blinds, &nonces[y]), (nonces[y].signers, nonces[y].preparers));
            send((share, limits), layer, pool, Places::Nonce(*batch, y), sets, x, &mut out);
        }
        out
    })
}

/// The sum over the helpers' messages of the item that begins at byte at.
fn sum(t: usize, places: Places, all: &[Vec<u8>], at: usize) -> Result<Both, Abort> {
    let (mut out, len, mut good) = (Both::zeros(places.sizes(t)), places.bytes(t), true);
    for j in 0..all.len() {
        good &= out.add(&all[j][at..at + len]).is_ok();
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

/// The sums over the helpers' messages: count items of this size, after one of the size first if there is one.
fn sums(
    t: usize,
    first: Option<Places>,
    each: Places,
    count: usize,
    all: &[Vec<u8>],
) -> Result<Vec<Both>, Abort> {
    let (mut out, mut at, mut good) = (Vec::with_capacity(count + 1), 0, true);
    let len = if let Some(p) = first { p.bytes(t) } else { 0 } + count * each.bytes(t);
    for j in 0..all.len() {
        good &= all[j].len() == len;
    }
    if !good {
        return Err(Abort::Malformed);
    }
    for y in 0..count + first.is_some() as usize {
        let places = if y == 0 { first.unwrap_or(each) } else { each };
        match sum(t, places, all, at) {
            Ok(x) => out.push(x),
            Err(_) => good = false,
        }
        at += places.bytes(t);
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

/// What the coordinator keeps of a pool: the sums for the pool, then those of each kit.
pub fn pool_sums(t: usize, kits: usize, messages: &[Vec<u8>]) -> Result<Vec<Both>, Abort> {
    sums(t, Some(Places::Pool), Places::Kit(0), kits, messages)
}

/// What it keeps of a batch of nonces.
pub fn nonce_sums(nonces: usize, messages: &[Vec<u8>]) -> Result<Vec<Both>, Abort> {
    sums(0, None, Places::Nonce([0; 64], 0), nonces, messages)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A value out of range in any item of any message, and a false length of any message.
    #[test]
    fn a_false_deposit_at_any_place_is_refused() {
        let (pool, kit, nonce) =
            (Places::Pool.bytes(3), Places::Kit(0).bytes(3), Places::Nonce([0; 64], 0).bytes(0));
        let (of_pool, of_nonces) = (vec![vec![0u8; pool + 3 * kit]; 3], vec![vec![0u8; 3 * nonce]; 3]);
        assert_eq!(pool_sums(3, 3, &of_pool).map(|x| x.len()), Ok(4));
        assert_eq!(nonce_sums(3, &of_nonces).map(|x| x.len()), Ok(3));
        for (j, y) in (0..12).map(|i| (i / 4, i % 4)) {
            let (mut a, mut b) = (of_pool.clone(), of_nonces.clone());
            a[j][[0, pool, pool + kit, pool + 2 * kit][y]..][..7].fill(255);
            b[j][nonce * (y % 3)..][..7].fill(255);
            assert_eq!(pool_sums(3, 3, &a).err(), Some(Abort::Malformed));
            assert_eq!(nonce_sums(3, &b).err(), Some(Abort::Malformed));
            let (mut a, mut b) = (of_pool.clone(), of_nonces.clone());
            a[j].resize(pool + 3 * kit + y % 2 * 2 - 1, 0);
            b[j].resize(3 * nonce + y % 2 * 2 - 1, 0);
            assert_eq!(pool_sums(3, 3, &a).err(), Some(Abort::Malformed));
            assert_eq!(nonce_sums(3, &b).err(), Some(Abort::Malformed));
        }
    }
}
