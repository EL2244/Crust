//! Roots, pieces, noises, shares and rests. A group hashes the seeds of all seeded groups around it into a root, and
//! each piece and noise is a stream of the root of its holders.
use crate::Abort;
use crate::rows::Plan;
use crate::rows::Row;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;
use pingo::hash::Digest;
use pingo::memory::space;
use pingo::memory::zeros;
use pingo::params::K;
use pingo::params::L;
use pingo::params::choose;
use pingo::ramp;
use pingo::ramp::Long;
use zeroize::Zeroizing;

/// Weights of estimates count in units of 2^-WEIGHT.
const WEIGHT: u32 = 20;

/// The seeds that a party holds, under the names of their run.
#[derive(Clone, Copy)]
pub struct Held<'a> {
    /// The name of the run.
    pub sid: &'a Digest,
    /// The salt.
    pub salt: &'a Digest,
    /// The holders of each seed, in lexicographic order.
    pub groups: &'a [u64],
    /// The seeds, 32 bytes each.
    pub seeds: &'a [u8],
}

/// The root of a group of 1 to g parties, from the seeds that one of its members holds.
pub fn root(sid: &Digest, group: u64, groups: &[u64], seeds: &[u8]) -> Zeroizing<Digest> {
    let mut x = ramp::root(sid, group);
    for m in 0..groups.len() {
        if groups[m] & group == group {
            x.absorb(&seeds[32 * m..32 * m + 32]);
        }
    }
    Zeroizing::new(x.digest64())
}

/// The sampler of pieces. With the box, a row without one leaves no unset byte in its group.
type Law = Box<gauss::Shape>;

/// The samplers of a row.
pub struct Laws {
    /// None on stock pieces.
    piece: Option<Law>,
    /// One for each size of estimates.
    noises: Vec<gauss::Shape>,
}

/// What a party draws from its seeds.
pub struct Drawn {
    /// For each set asked for, the share and the rest, both times D.
    pub shares: Vec<Zeroizing<(Long, Long)>>,
    /// The sum of the pieces that it carries into the key.
    pub carried: Zeroizing<Vec<i64>>,
    /// Whether all draws are good.
    pub good: bool,
}

/// One draw of a shape. Its verdict is opened.
fn gaussian(s: &gauss::Shape, stream: &mut Stream, out: &mut [[i32; 256]]) -> bool {
    let mut blocks = Zeroizing::new(vec![[0u8; 136]; s.blocks()]);
    for b in 0..blocks.len() {
        stream.squeeze(&mut blocks[b]);
    }
    let (one, two) = out.split_at_mut(L);
    ct::open(s.sample(&blocks, one, two))
}

/// A stock vector. The places of refused half bytes are opened, since the values kept do not depend on them.
fn stock(stream: &mut Stream, out: &mut [[i32; 256]]) {
    let mut c = 0;
    while c < ramp::SIZE {
        let byte = stream.byte() as i32;
        let (low, high) = (byte & 15, byte >> 4);
        if ct::open(low < 9) {
            out[c / 256][c % 256] = 4 - low;
            c += 1;
        }
        if ct::open(high < 9) && c < ramp::SIZE {
            out[c / 256][c % 256] = 4 - high;
            c += 1;
        }
    }
}

/// The weight with which the estimates hold a piece of g holders that has k of them in the active set.
fn weight(row: &Row, g: usize, k: usize) -> i64 {
    let mut out = 0;
    for s in 0..3 {
        let e = row.estimates[s];
        for a in 0..e.size {
            if a < k && e.size - 1 - a <= g - k {
                out += e.beta[a] * (choose(k - 1, a) * choose(g - k, e.size - 1 - a)) as i64;
            }
        }
    }
    out
}

/// Adds by times x.
fn add(to: &mut [[i64; 256]], by: i64, x: &[[i32; 256]]) {
    for j in 0..L + K {
        for i in 0..256 {
            to[j][i] = to[j][i].wrapping_add(by.wrapping_mul(x[j][i] as i64));
        }
    }
}

/// Turns the weighted estimates into the rest.
fn finish(lcm: i64, both: &mut (Long, Long)) {
    less(lcm, &both.0, &mut both.1);
}

/// The share less the estimates at the scale of shares.
fn less(lcm: i64, share: &[[i64; 256]], rest: &mut [[i64; 256]]) {
    for j in 0..L + K {
        for i in 0..256 {
            let known = lcm.wrapping_mul(rest[j][i]).wrapping_add(1 << (WEIGHT - 1)) >> WEIGHT;
            rest[j][i] = share[j][i].wrapping_sub(known);
        }
    }
}

/// The stream of a label on the salt, a set and the root of a group.
fn stream(label: &[u8], h: Held, set: u64, group: u64) -> Stream {
    let root = root(h.sid, group, h.groups, h.seeds);
    Xof::labelled(label).with(h.salt).with(&set.to_le_bytes()).with(&root[..]).finish()
}

/// The sampler of pieces, or none on stock pieces.
fn law(row: &Row) -> Option<Law> {
    if row.stock {
        None
    } else {
        Some(Law::new(gauss::Shape::new((row.piece[0], 1), (row.piece[1], 1), L, K)))
    }
}

/// Adds a noise to the estimates of each set, under the weight for the count of the group's members in it.
fn add_noise(row: &Row, s: usize, group: u64, sets: &[u64], x: &[[i32; 256]], out: &mut Drawn) {
    let beta = row.estimates[s].beta;
    for a in 0..sets.len() {
        let k = (group & sets[a]).count_ones() as usize;
        add(&mut out.shares[a].1, beta[k - 1], x);
    }
}

/// Room for a share and a rest.
fn sum() -> Result<Zeroizing<(Long, Long)>, Abort> {
    Ok(Zeroizing::new((zeros(L + K, [0i64; 256])?, zeros(L + K, [0i64; 256])?)))
}

/// The same for this many sets.
fn sums(count: usize) -> Result<Vec<Zeroizing<(Long, Long)>>, Abort> {
    let mut out = space(count)?;
    for _ in 0..count {
        out.push(sum()?);
    }
    Ok(out)
}

impl Laws {
    /// For a row.
    pub fn new(row: &Row) -> Laws {
        let mut out = Laws { piece: law(row), noises: Vec::new() };
        for s in 0..3 {
            let e = row.estimates[s];
            if e.size > 0 {
                out.noises.push(gauss::Shape::new((e.noise[0], 1), (e.noise[1], 1), L, K));
            }
        }
        out
    }

    /// Writes the piece of these holders, and says whether the draw is good.
    #[must_use]
    pub fn piece(&self, plan: &Plan, h: Held, holders: u64, out: &mut [[i32; 256]]) -> bool {
        let mut s = stream(b"pingo/key-piece", h, plan.all() ^ holders, holders);
        match &self.piece {
            Some(shape) => gaussian(shape, &mut s, out),
            None => {
                stock(&mut s, out);
                true
            }
        }
    }

    /// Writes the noise of a group of the size in slot s, and says whether the draw is good.
    fn noise(&self, h: Held, s: usize, group: u64, out: &mut [[i32; 256]]) -> bool {
        let mut from = stream(b"pingo/key-noise", h, group, group);
        gaussian(&self.noises[s], &mut from, out)
    }

    /// Adds the pieces that a party holds.
    fn add_pieces(
        &self,
        plan: &Plan,
        h: Held,
        party: usize,
        sets: &[u64],
        out: &mut Drawn,
    ) -> Result<(), Abort> {
        let (row, pieces) = (plan.row(), plan.pieces()?);
        let mut x = Zeroizing::new(vec![[0i32; 256]; L + K]);
        for m in 0..pieces.len() {
            let (holders, carrier) = pieces[m];
            if (holders >> party) & 1 == 1 {
                let good = self.piece(plan, h, holders, &mut x);
                #[cfg(test)]
                let good = good && plan.spoil != 1;
                out.good &= good;
                for a in 0..sets.len() {
                    let k = (holders & sets[a]).count_ones() as usize;
                    add(&mut out.shares[a].0, row.lcm() / k as i64, &x);
                    add(&mut out.shares[a].1, weight(row, holders.count_ones() as usize, k), &x);
                }
                if carrier == party {
                    for c in 0..ramp::SIZE {
                        out.carried[c] = out.carried[c].wrapping_add(x[c / 256][c % 256] as i64);
                    }
                }
            }
        }
        Ok(())
    }

    /// Adds the noises of its groups of one size.
    fn add_noises(
        &self,
        plan: &Plan,
        h: Held,
        party: usize,
        s: usize,
        sets: &[u64],
        out: &mut Drawn,
    ) -> Result<(), Abort> {
        let row = plan.row();
        let groups = ramp::try_subsets(row.base.n, row.estimates[s].size)?;
        let mut x = Zeroizing::new(vec![[0i32; 256]; L + K]);
        for m in 0..groups.len() {
            let group = groups[m];
            if (group >> party) & 1 == 1 {
                let good = self.noise(h, s, group, &mut x);
                #[cfg(test)]
                let good = good && plan.spoil != 2;
                out.good &= good;
                add_noise(row, s, group, sets, &x, out);
            }
        }
        Ok(())
    }

    /// The same for all sizes.
    fn all_noises(
        &self,
        plan: &Plan,
        h: Held,
        party: usize,
        sets: &[u64],
        out: &mut Drawn,
    ) -> Result<(), Abort> {
        for s in 0..self.noises.len() {
            self.add_noises(plan, h, party, s, sets, out)?;
        }
        Ok(())
    }

    /// All draws of a party, for sets that can be active and hold it. On all rows and for all draws the sums stay
    /// below 2^62 in size (section 3 of proofs/glaze-helpers-whole.md).
    pub fn draw(&self, plan: &Plan, h: Held, party: usize, sets: &[u64]) -> Result<Drawn, Abort> {
        let shares = sums(sets.len())?;
        let mut out = Drawn { shares, carried: Zeroizing::new(vec![0; ramp::SIZE]), good: true };
        self.add_pieces(plan, h, party, sets, &mut out)?;
        self.all_noises(plan, h, party, sets, &mut out)?;
        for a in 0..sets.len() {
            finish(plan.row().lcm(), &mut out.shares[a]);
        }
        Ok(out)
    }
}
