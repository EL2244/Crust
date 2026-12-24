//! What a party holds in memory. A list takes items out, and only a true showing puts later attempts back.
use crate::items::Kits;
use crate::items::Nonces;
use crate::profile::CELLS;
use crate::profile::Profile;
use crate::profile::WHOLE;
use large_engine::base;
use large_engine::base::Base;
use large_engine::base::Bit;
use large_engine::base::Planes;
use large_engine::hash::Digest;
use large_engine::points::Element;
use seed_engine::k::K;
use seed_engine::small::Small;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The field of the points of bits.
pub const E: Small = Small { m: 8, low: 0x1b };

/// An attempt after its Commit.
#[cfg_attr(feature = "lab", derive(Clone))]
pub struct Attempt {
    /// The eight planes of the 64 wires of u.
    pub u: Vec<u32>,
    /// The bundles of mu.
    pub mu: Vec<u32>,
    /// The blinds.
    pub blinds: Vec<K>,
    /// The commitment, which makes the attempt free, and d_a.
    pub w: Vec<u16>,
    /// See w.
    pub d: Digest,
    /// The load whose turns the response reads.
    pub load: Digest,
}

impl Drop for Attempt {
    fn drop(&mut self) {
        self.u.zeroize();
        self.mu.zeroize();
        self.blinds.zeroize();
    }
}

/// A kit.
#[cfg_attr(feature = "lab", derive(Clone))]
pub struct Kit {
    /// The wire of rho, with its lane.
    pub rho: Element,
    /// See rho.
    pub lane: usize,
    /// The cover.
    pub cover: Element,
    /// The points of the verdict bits: two words for each plane.
    pub bits: [u64; 16],
}

impl Drop for Kit {
    fn drop(&mut self) {
        self.rho.zeroize();
        self.cover.zeroize();
        self.bits.zeroize();
    }
}

impl Attempt {
    /// Attempt number a of a batch with these sets, and its coin.
    pub fn of(p: &Profile, x: &Nonces, sets: usize, a: usize) -> (Attempt, Box<Zeroizing<K>>) {
        let (first, z) = (64 * (sets * (a % p.values()) + a / p.values()), K::powers(E));
        let (mut u, mut whole, mut parts) = (vec![0; 512], vec![K::ZERO; p.t + 1], [K::ZERO; 8]);
        for c in 0..8 {
            u[64 * c..64 * (c + 1)].copy_from_slice(&x.u.plane(c)[first..first + 64]);
        }
        for i in 0..whole.len() {
            for c in 0..8 {
                parts[c] = K::ZERO;
                Bit::add_lanes(&mut parts[c].0, 0, x.whole.plane(c), WHOLE * ((p.t + 1) * a + i), WHOLE);
            }
            whole[(i + p.t) % (p.t + 1)] = K::dot(&z, &parts);
        }
        parts.zeroize();
        let mu = x.mu.data[p.bundles() * a..p.bundles() * (a + 1)].to_vec();
        let coin = Box::new(Zeroizing::new(whole[p.t]));
        whole[p.t].zeroize();
        whole.truncate(p.t);
        (Attempt { u, mu, blinds: whole, w: Vec::new(), d: [0; 64], load: [0; 64] }, coin)
    }
}

impl Kit {
    /// Kit number y of a batch with these sets.
    pub fn of(p: &Profile, x: &Kits, sets: usize, y: usize) -> Kit {
        let (v, set) = (y % p.values(), y / p.values());
        let mut out = Kit { rho: [0; 8], lane: v % 4, cover: [0; 8], bits: [0; 16] };
        for c in 0..8 {
            (out.rho[c], out.cover[c]) = (x.rho.plane(c)[v / 4 * sets + set], x.cover.plane(c)[y]);
            out.bits[2 * c..2 * c + 2]
                .copy_from_slice(&x.bits.plane(c)[CELLS / 64 * (sets * v + set)..][..2]);
        }
        out
    }

    /// The point in K of verdict bit j, for a public j.
    pub fn bit(&self, j: usize) -> K {
        let mut parts = [K::ZERO; 8];
        for c in 0..8 {
            parts[c].0[0] = (self.bits[2 * c + j / 64] >> (j % 64)) & 1;
        }
        let out = K::dot(&K::powers(E), &parts);
        parts.zeroize();
        out
    }
}

/// The key on the slots of some preparers.
pub struct Load {
    /// The last digest of its batch, or zeros for the wires of a share.
    pub digest: Digest,
    /// The profile of its batch.
    pub profile: Profile,
    /// s on wires with equal slots.
    pub ring: Planes<base::Small>,
    /// For each turn and polynomial, minus and then plus the points of its bundles.
    pub turns: Zeroizing<Vec<u32>>,
}

impl Load {
    /// From the points of both vectors.
    pub fn new(
        digest: Digest,
        profile: Profile,
        ring: Planes<base::Small>,
        bundles: &Planes<base::Q>,
    ) -> Load {
        let (each, mut turns) = (256 / profile.turns(), Zeroizing::new(vec![0; 2 * bundles.count]));
        for i in 0..bundles.count {
            let (x, at) = (bundles.data[i], 2 * each * (i / each) + i % each);
            (turns[at], turns[at + each]) = (mldsa::ring::sub(0, x), x);
        }
        Load { digest, profile, ring, turns }
    }
}

/// The items of one batch, of one kind.
pub struct Held {
    /// The last digest.
    pub digest: Digest,
    /// The attempts.
    pub attempts: Vec<Option<Box<Attempt>>>,
    /// Their coins.
    pub coins: Vec<Option<Box<Zeroizing<K>>>>,
    /// The kits.
    pub kits: Vec<Option<Box<Kit>>>,
}

/// Whether a digest begins with these bytes.
pub(crate) fn begins(digest: &Digest, first: &[u8]) -> bool {
    digest[..first.len()] == *first
}

/// All batches.
#[derive(Default)]
pub struct Stock(pub Vec<Held>);

impl Stock {
    /// The first batch whose last digest begins with these bytes.
    pub fn batch(&self, first: &[u8]) -> Option<usize> {
        let mut out = None;
        for b in 0..self.0.len() {
            if out.is_none() && begins(&self.0[b].digest, first) {
                out = Some(b);
            }
        }
        out
    }

    /// The held attempts and kits of a batch.
    pub fn count(&self, b: usize) -> [usize; 2] {
        let (held, mut out) = (&self.0[b], [0; 2]);
        for i in 0..held.attempts.len() {
            out[0] += held.attempts[i].is_some() as usize;
        }
        for i in 0..held.kits.len() {
            out[1] += held.kits[i].is_some() as usize;
        }
        out
    }

    /// Drops the batches that hold no attempt and no kit, but for those with these digests.
    pub fn sweep(&mut self, lent: &[Digest]) {
        let mut b = 0;
        while b < self.0.len() {
            if self.count(b) == [0; 2] && !lent.contains(&self.0[b].digest) {
                self.0.remove(b);
            } else {
                b += 1;
            }
        }
    }
}
