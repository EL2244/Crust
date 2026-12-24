//! Steps 7 to 10: the two tosses, the tests on the own secret and on the columns, the claims and the tie.
use super::keys::{Held, Own, Side};
use super::shape::{Shape, TAGGED};
use crate::error::{Abort, check};
use crate::pairs::{Digest, Pairs, draw_p};
use crate::params::{COLUMNS, OWN_LANES, TIE_BITS, TIE_LANES, TOSSED};
use crate::samples;
use crate::wide;
use crate::zq::{self, Sum, Zq};
use mldsa::keccak::{Stream, Xof};
use moulin_core::field::{F3, Fp};
use moulin_core::secret::Secret;
use moulin_mpc::mac::{Opening, Rows};
use moulin_mpc::ring::I192;
use zeroize::Zeroizing;

/// Half the range of a weight of toss A.
const HALF: u64 = 1 << (TIE_BITS - 1);
/// A residue modulo Q2 has eight pieces of 22 bits.
const PIECES: usize = 8;
const PIECE: u32 = 22;

fn tossed(label: &[u8], digest: &Digest, total: &[u8; 64]) -> Stream {
    let mut x = Xof::labelled(label);
    x.absorb_string(digest);
    x.absorb_string(total);
    x.finish()
}

fn residues(s: &mut Stream, count: usize) -> Vec<Zq> {
    let mut out = vec![Zq::ZERO; count];
    Zq::fill(s, &mut out);
    out
}

/// What toss A gives.
pub struct First {
    /// chi', lane by lane and piece by piece.
    chi: Vec<i32>,
    /// The lanes of the column test.
    lanes: Vec<Vec<Zq>>,
    /// omega_l plus 2^23, lane by lane.
    omega: Vec<u32>,
}

/// The listed values of step 8.
pub struct Opened {
    /// chi' os plus the mask values.
    pub own: Vec<I192>,
    /// The values of the column test.
    pub columns: Vec<Zq>,
}

impl Opened {
    /// The values in these bytes, each in its range.
    pub fn read(bytes: &[u8]) -> Option<Opened> {
        let (own, columns) = bytes.split_at(OWN_LANES * wide::BYTES);
        Some(Opened { own: wide::unpack(own, OWN_LANES)?, columns: zq::unpack(columns, TOSSED)? })
    }

    /// The bytes.
    pub fn write(&self) -> Vec<u8> {
        let mut out = Vec::new();
        ct::open_slice(&self.own);
        ct::open_slice(&self.columns);
        wide::pack(&self.own, &mut out);
        zq::pack(&self.columns, &mut out);
        out
    }
}

impl First {
    /// The weights, from the digest after the echo and the total.
    pub fn new(shape: &Shape, digest: &Digest, total: &[u8; 64]) -> First {
        let (mut s, n) = (tossed(b"glaze-samples/toss-a", digest, total), shape.form.long());
        let (mut whole, mut chi) = (vec![I192::ZERO; OWN_LANES * n], vec![0; OWN_LANES * PIECES * n]);
        wide::fill(&mut s, &mut whole);
        for x in 0..whole.len() {
            for p in 0..PIECES {
                chi[(x / n * PIECES + p) * n + x % n] =
                    whole[x].shr(PIECE * p as u32).0[0] as i32 & ((1 << PIECE) - 1);
            }
        }
        let mut lanes = Vec::with_capacity(TOSSED);
        for l in 0..TOSSED {
            let mut lane = residues(&mut s, shape.places() - TOSSED);
            for m in 0..TOSSED {
                lane.push(if m == l { Zq::ONE } else { Zq::ZERO });
            }
            lanes.push(lane);
        }
        let (count, range) = (TIE_LANES * shape.form.keyed(), 2 * HALF as u32 + 1);
        let (mut omega, mut b) = (Vec::with_capacity(count), [0u8; 4]);
        while omega.len() < count {
            s.squeeze(&mut b);
            if u32::from_le_bytes(b) < 255 * range {
                omega.push(u32::from_le_bytes(b) % range);
            }
        }
        First { chi, lanes, omega }
    }

    /// chi' x plus four residues, for entries of size 2^23 at most.
    fn weighed(&self, x: &[i32], masks: &[I192], out: &mut Vec<I192>) {
        let n = x.len();
        for l in 0..OWN_LANES {
            let mut sum = I192::ZERO;
            for down in 0..PIECES {
                let (row, mut part) = (&self.chi[(PIECES * (l + 1) - 1 - down) * n..][..n], 0i64);
                for i in 0..n {
                    part = part.wrapping_add((row[i] as i64).wrapping_mul(x[i] as i64));
                }
                sum = wide::reduce(wide::reduce(sum.shl(PIECE / 2)).shl(PIECE / 2).add(I192::from_i64(part)));
            }
            out.push(wide::reduce(sum.add(masks[l])));
        }
    }

    /// The listed values.
    pub fn open(&self, own: &Own) -> Opened {
        let mut out = Opened { own: Vec::with_capacity(OWN_LANES), columns: Vec::with_capacity(TOSSED) };
        self.weighed(&own.secret, &own.masks, &mut out.own);
        for l in 0..TOSSED {
            out.columns.push(zq::dot(&self.lanes[l], &own.values));
        }
        out
    }

    /// The sums over each tree, on tags or keys.
    fn over_trees(&self, side: &Side) -> Zeroizing<Vec<I192>> {
        let (n, mut out) = (side.long.len() / COLUMNS, Zeroizing::new(Vec::with_capacity(side.masks.len())));
        for x in 0..2 * COLUMNS {
            self.weighed(&side.trees[n * x..n * (x + 1)], &side.masks[OWN_LANES * x..], &mut out);
        }
        out
    }

    /// All sums of step 8 at the prover.
    pub fn sums(&self, tags: &Side) -> Zeroizing<Vec<u8>> {
        packed(&self.over_trees(tags), &tags.table.sums(&self.lanes))
    }

    /// What the verifier expects for them.
    pub fn expected(&self, held: &Held, opened: &Opened) -> Zeroizing<Vec<u8>> {
        let mut trees = self.over_trees(&held.keys);
        for x in 0..trees.len() {
            let due = opened.own[x % OWN_LANES].mul_i64(held.missing[x / OWN_LANES] as i64);
            trees[x] = wide::reduce(due.sub(trees[x]));
        }
        packed(&trees, &held.keys.table.expected(&self.lanes, &held.digits, &opened.columns))
    }

    /// The claims with their pad, on the digest after the toss.
    pub fn claims(&self, pairs: &Pairs, digest: &Digest, tied: &[Zq], y: &[Zq]) -> Secret<Vec<Zq>> {
        let (lambda, mut all) = (zq::lagrange(&pairs.set, pairs.place, 0), Zeroizing::new(Sum::ZERO));
        for x in 0..tied.len() {
            all.add_small(&tied[x], HALF);
        }
        let mut out = Secret::new(Vec::with_capacity(TIE_LANES));
        for l in 0..TIE_LANES {
            let mut sum = Zeroizing::new(Sum::ZERO);
            for x in 0..tied.len() {
                sum.add_small(&tied[x], self.omega[l * tied.len() + x] as u64);
            }
            out.push(lambda * (sum.reduce() - all.reduce()) + y[l]);
        }
        pairs.add_zero_q("glaze-lasting/claim-pad", &[digest], &mut out);
        out
    }
}

/// The centred W_l from the sums of the three limbs of each claim, if they lie within b_W.
pub fn lanes(shape: &Shape, limbs: &[u64]) -> Result<Vec<i64>, Abort> {
    let (mut out, mut off) = (Vec::with_capacity(TIE_LANES), 0);
    for l in 0..TIE_LANES {
        let high = Zq::from_words(limbs[3 * l + 1] as u128 + ((limbs[3 * l + 2] as u128) << 44), 0);
        let w = (Zq::from_u64(limbs[3 * l]) + high * Zq::from_u64(1 << 44)).centred();
        off |= w.above(moulin_mpc::ring::I192::from_i128(shape.bound()));
        out.push(w.low_i64());
    }
    check(Abort::LaneBound, off == 0)?;
    Ok(out)
}

fn packed(trees: &[I192], columns: &[Zq]) -> Zeroizing<Vec<u8>> {
    let mut out =
        Zeroizing::new(Vec::with_capacity(wide::BYTES * trees.len() + zq::bytes(columns.len()) + 32));
    wide::pack(trees, &mut out);
    zq::pack(columns, &mut out);
    out
}

/// What toss B gives.
pub struct Second {
    chi: Vec<Zq>,
    /// The sum of chi_l omega_l, and omega_0.
    joined: Vec<Zq>,
    zero: Vec<Zq>,
    /// lambda_j and c_j by party.
    factors: Vec<[Zq; 2]>,
    mac: Vec<F3>,
}

impl Second {
    /// The weights, from the digest after the echo and the total.
    pub fn new(shape: &Shape, first: &First, set: &[usize], digest: &Digest, total: &[u8; 64]) -> Second {
        let (mut s, n) = (tossed(b"glaze-samples/toss-b", digest, total), shape.form.keyed());
        let (chi, zero) = (residues(&mut s, TIE_LANES), residues(&mut s, n));
        let (gamma, mut mac) = (residues(&mut s, shape.parties - shape.threshold), Vec::new());
        for _ in 0..TIE_LANES {
            mac.push(F3([draw_p(&mut s), draw_p(&mut s), draw_p(&mut s)]));
        }
        let (mut all, mut joined) = (Sum::ZERO, Vec::with_capacity(n));
        for l in 0..TIE_LANES {
            all.add_small(&chi[l], HALF);
        }
        for x in 0..n {
            let mut sum = Sum::ZERO;
            for l in 0..TIE_LANES {
                sum.add_small(&chi[l], first.omega[l * n + x] as u64);
            }
            joined.push(sum.reduce() - all.reduce());
        }
        let mut factors = Vec::with_capacity(set.len());
        for j in 0..set.len() {
            let (lambda, point, mut at) = (zq::lagrange(set, j, 0), Zq::from_u64(j as u64 + 1), Zq::ZERO);
            for e in 0..gamma.len() {
                at = at * point + gamma[gamma.len() - 1 - e];
            }
            factors.push([lambda, lambda * point * at]);
        }
        Second { chi, joined, zero, factors, mac }
    }

    /// The sum of step 10 for prover j on values, joined tags or joined keys.
    pub fn sum(&self, j: usize, x: &[Zq]) -> Zq {
        let n = self.zero.len();
        let shares = self.factors[j][0] * zq::dot(&self.joined, &x[..n])
            + self.factors[j][1] * zq::dot(&self.zero, &x[..n]);
        shares + zq::dot(&self.chi, &x[n..n + TIE_LANES]) + x[n + TIE_LANES]
    }

    /// The test on the sum of all rho_j.
    pub fn ties(&self, rho: &[Zq], w: &[i64]) -> Result<(), Abort> {
        let mut sum = Zq::ZERO;
        for j in 0..rho.len() {
            sum += rho[j];
        }
        for l in 0..TIE_LANES {
            sum -= self.chi[l] * Zq::from_i64(w[l]);
        }
        check(Abort::Tie, sum.any() == 0)
    }

    /// The element that AssertZero tests.
    pub fn element(&self, first: &First, row: Rows, w: &[i64]) -> Opening {
        let (n, mut constant) = (first.omega.len() / TIE_LANES, F3::ZERO);
        let mut factors = vec![F3::ZERO; n];
        for l in 0..TIE_LANES {
            for x in 0..n {
                let omega = Fp::from_i64(first.omega[l * n + x] as i64 - HALF as i64);
                factors[x] = factors[x] + self.mac[l].scale(omega);
            }
            constant = constant - self.mac[l].scale(Fp::from_i64(w[l]));
        }
        factors.extend_from_slice(&self.mac);
        row.combine(factors, &[constant])
    }
}

/// The place of the k-th partner.
pub fn partner(own: usize, k: usize) -> usize {
    k + (k >= own) as usize
}

/// Room for the packed sums of each partner.
pub type Packed = Vec<Zeroizing<Vec<u8>>>;

/// The hash of the listed entry and the sums for each verifier, under its tag.
pub fn hashes(pairs: &Pairs, step: u8, digest: &Digest, listed: &[u8], sums: &Packed) -> Vec<u8> {
    let mut out = Vec::with_capacity(TAGGED * sums.len());
    for k in 0..sums.len() {
        let h = partner(pairs.place, k);
        pairs.hand(h, step, digest, &samples::hash(digest, pairs.place, h, listed, &sums[k]), &mut out);
    }
    out
}

/// The tags of all partners.
pub fn tagged(pairs: &Pairs, step: u8, digest: &Digest, handed: &[u8]) -> Result<(), Abort> {
    let mut holds = true;
    for k in 0..pairs.len() - 1 {
        let bytes = &handed[TAGGED * k..TAGGED * (k + 1)];
        holds &= pairs.handed(partner(pairs.place, k), step, digest, bytes).is_some();
    }
    check(Abort::Tag, holds)
}

/// The digit tests of all partners, with one verdict, on all listed entries and the expected sums.
pub fn test(pairs: &Pairs, digest: &Digest, handed: &[u8], listed: &[u8], due: &Packed) -> Result<(), Abort> {
    let (size, mut off) = (listed.len() / pairs.len(), 0);
    for k in 0..due.len() {
        let j = partner(pairs.place, k);
        let hash = samples::hash(digest, j, pairs.place, &listed[size * j..size * (j + 1)], &due[k]);
        off |= samples::differ(&hash, &handed[TAGGED * k..TAGGED * k + 64]);
    }
    check(Abort::Column, off == 0)
}
