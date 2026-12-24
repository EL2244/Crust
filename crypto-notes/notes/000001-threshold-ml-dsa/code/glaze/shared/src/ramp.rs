//! The key of Rime on a ramp for T' of N, at Glaze's widths. Each set of g = N - T' + 1 parties holds a seed and a
//! short piece on the grid 2^-10, and each group of one size holds a noisy sum of the pieces that all its members hold.
//! A share splits each piece evenly among its holders in an active set, and a rest subtracts what the sums predict.
mod carry;
pub mod rests;

use crate::Abort;
use crate::hash::Digest;
use crate::memory::room;
use crate::memory::space;
use crate::params::K;
use crate::params::L;
use crate::params::Row;
use crate::stream::Four;
use crate::stream::LANES;
use crate::stream::Label;
use crate::stream::WORDS;
use mldsa::keccak::Xof;
use zeroize::Zeroizing;

/// Coefficients of a piece.
pub const SIZE: usize = 256 * (L + K);
/// Pieces lie on the grid 2^-GRID.
pub const GRID: u32 = 10;
/// Weights of estimates count in units of 2^-WEIGHT.
const WEIGHT: u32 = 20;

/// For N and T': the size of the groups with estimates, the variances of a piece and of a noise in their two parts
/// (in squared steps of the grid), and the weights of the estimates.
#[rustfmt::skip]
const RAMP: [[u64; 11]; 10] = [
    [5, 3, 2, 198_298_641, 8_322_213, 224_716_716, 9_430_928, 356_553, 133_444, 0, 0],
    [7, 3, 3, 291_359_844, 12_227_812, 668_605_613, 28_060_091, 133_696, 37_547, 47_482, 0],
    [7, 5, 2, 6_914_361, 290_183, 228_847_938, 9_604_308, 75_614, 47_349, 0, 0],
    [9, 3, 4, 331_530_539, 13_913_699, 2_275_976_990, 95_518_373, 41_236, 10_624, 12_182, 0],
    [10, 4, 4, 359_144_495, 15_072_604, 2_242_274_919, 94_103_962, 41_652, 10_773, 12_274, 9_964],
    [10, 7, 3, 9_143_046, 383_717, 29_940_486, 1_256_545, 231_703, 112_519, 77_815, 0],
    [13, 7, 3, 9_110_431, 382_348, 950_724_566, 39_900_080, 36_569, 13_656, 9_643, 0],
    [13, 9, 3, 3_477_837, 145_959, 73_927_125, 3_102_580, 102_366, 48_275, 33_213, 0],
    [19, 13, 3, 376_105, 15_785, 254_287_566, 10_671_960, 33_002, 14_348, 9_865, 0],
    [25, 17, 3, 31_224, 1_311, 607_724_451, 25_505_026, 14_840, 5_904, 4_183, 0],
];

/// 5 + 6 polynomials with large coefficients.
pub type Long = Vec<[i64; 256]>;
/// Groups, each with the noise of its estimate.
pub type Noises = Vec<(u64, Vec<[i32; 256]>)>;
/// The blocks of four streams.
pub type Lanes = Zeroizing<Vec<[u8; 136]>>;

/// All sets of count among n parties, one bit for each party, in the lexicographic order of their members.
#[cfg_attr(not(feature = "parts"), allow(dead_code))]
pub fn subsets(n: usize, count: usize) -> Vec<u64> {
    subsets_in(n, count, Vec::with_capacity(crate::params::choose(n, count)))
}

/// The same, or Own if memory is refused.
pub fn try_subsets(n: usize, count: usize) -> Result<Vec<u64>, Abort> {
    Ok(subsets_in(n, count, space(crate::params::choose(n, count))?))
}

fn subsets_in(n: usize, count: usize, mut out: Vec<u64>) -> Vec<u64> {
    let mut pick = Vec::with_capacity(count);
    for a in 0..count {
        pick.push(a);
    }
    loop {
        let mut s = 0u64;
        for a in 0..count {
            s |= 1 << pick[a];
        }
        out.push(s);
        let mut a = count;
        while a > 0 && pick[a - 1] == n - count + a - 1 {
            a -= 1;
        }
        if a == 0 {
            return out;
        }
        pick[a - 1] += 1;
        for b in a..count {
            let next = pick[b - 1] + 1;
            pick[b] = next;
        }
    }
}

/// The hash behind the root of a group. It goes on with the seeds that all members hold, in the order of places.
pub fn root(sid: &Digest, group: u64) -> Xof {
    Xof::labelled(b"pingo/key-root").with(sid).with(&group.to_le_bytes())
}

/// The parameters of a key, with the samplers of pieces and noises.
pub struct Ramp {
    n: usize,
    active: usize,
    numbers: [u64; 11],
    /// The least common multiple of the counts of a piece's holders in an active set.
    lcm: i64,
    piece: gauss::Shape,
    noise: gauss::Shape,
    /// Makes the draws of pieces (1) or of noises (2) fail, which a stream does with chance under 2^-100.
    #[cfg(test)]
    pub(crate) spoil: u8,
}

impl Ramp {
    /// For a row.
    pub fn new(row: &Row) -> Option<Ramp> {
        for i in 0..RAMP.len() {
            let r = RAMP[i];
            if r[0] == row.n as u64 && r[1] == row.active as u64 {
                let lcm = [1, 1, 2, 6, 12, 60, 60, 420, 840, 2520][(row.n - row.active + 1).min(row.active)];
                let piece = gauss::Shape::new((r[3], 1), (r[4], 1), L, K);
                let noise = gauss::Shape::new((r[5], 1), (r[6], 1), L, K);
                return Some(Ramp {
                    n: row.n,
                    active: row.active,
                    numbers: r,
                    lcm,
                    piece,
                    noise,
                    #[cfg(test)]
                    spoil: 0,
                });
            }
        }
        None
    }

    /// The numbers as bytes, for a description.
    pub fn bytes(&self) -> [u8; 88] {
        let mut out = [0u8; 88];
        for i in 0..11 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.numbers[i].to_le_bytes());
        }
        out
    }

    /// g, the holders of a seed.
    pub fn g(&self) -> usize {
        self.n - self.active + 1
    }

    /// The holders of each seed, by place.
    pub fn holders(&self) -> Result<Vec<u64>, Abort> {
        try_subsets(self.n, self.g())
    }

    /// The count of seeds that a party holds.
    pub fn held(&self) -> usize {
        crate::params::choose(self.n - 1, self.g() - 1)
    }

    /// The groups that hold estimates.
    pub fn groups(&self) -> Result<Vec<u64>, Abort> {
        try_subsets(self.n, self.numbers[2] as usize)
    }

    /// D, the scale of shares and rests.
    pub fn scale(&self) -> i64 {
        self.lcm << GRID
    }

    /// The values that add_pieces keeps for one active set: a sum for each count of holders in it.
    pub fn width(&self) -> usize {
        self.g().min(self.active) * SIZE
    }

    /// Writes the piece of these holders from their seed, and says whether the draw is good.
    #[must_use]
    pub fn piece(
        &self,
        sid: &Digest,
        salt: &Digest,
        holders: u64,
        seed: &[u8],
        out: &mut [[i32; 256]],
    ) -> bool {
        let root = Zeroizing::new(root(sid, holders).with(seed).digest64());
        let others = ((1u64 << self.n) - 1) ^ holders;
        sample(&self.piece, b"pingo/key-piece", salt, others, &root, out)
    }

    /// The room for four streams that pieces works in. A caller takes it once, before its pass over the seeds.
    pub fn lanes(&self) -> Result<Lanes, Abort> {
        room(LANES * self.piece.blocks(), [0u8; 136])
    }

    /// The same as piece for a list of holder sets and their seeds, four streams at a time.
    #[must_use]
    pub fn pieces(
        &self,
        sid: &Digest,
        salt: &Digest,
        holders: &[u64],
        seeds: &[u8],
        blocks: &mut Lanes,
        out: &mut [[i32; 256]],
    ) -> bool {
        let (label, count, mut good) = (Label::new("pingo/key-piece"), self.piece.blocks(), true);
        let mut input = Zeroizing::new([[0u64; LANES]; WORDS]);
        for from in (0..holders.len()).step_by(LANES) {
            let used = LANES.min(holders.len() - from);
            for l in 0..used {
                let m = from + l;
                let root = Zeroizing::new(root(sid, holders[m]).with(&seeds[32 * m..32 * m + 32]).digest64());
                lay(&mut input, l, salt, ((1u64 << self.n) - 1) ^ holders[m], &root);
            }
            squeeze(&mut Four::labelled(&label, &input), count, blocks);
            for l in 0..used {
                let to = &mut out[(L + K) * (from + l)..(L + K) * (from + l + 1)];
                good &= drawn(&self.piece, &blocks[l * count..(l + 1) * count], to);
            }
        }
        #[cfg(test)]
        let good = good && self.spoil != 1;
        good
    }

    /// Writes the noise of a group from its root, and says whether the draw is good.
    #[must_use]
    pub fn noise(&self, salt: &Digest, group: u64, root: &Digest, out: &mut [[i32; 256]]) -> bool {
        let good = sample(&self.noise, b"pingo/key-noise", salt, group, root, out);
        #[cfg(test)]
        let good = good && self.spoil != 2;
        good
    }

    /// Adds pieces (5 + 6 polynomials each) to the sums of the listed active sets, each of which meets all holder sets.
    /// A sum holds under 2^21 pieces, each below 2^20 in size.
    pub fn add_pieces(&self, list: &[u64], holders: &[u64], pieces: &[[i32; 256]], sums: &mut [i64]) {
        for j in 0..L + K {
            for m in 0..holders.len() {
                let from = &pieces[(L + K) * m + j];
                for a in 0..list.len() {
                    let class = (holders[m] & list[a]).count_ones() as usize - 1;
                    let at = a * self.width() + class * SIZE + 256 * j;
                    let to = &mut sums[at..at + 256];
                    for i in 0..256 {
                        to[i] = to[i].wrapping_add(from[i] as i64);
                    }
                }
            }
        }
    }

    /// The weight with which the estimates hold a piece that has k holders in the active set.
    fn weight(&self, k: usize) -> i64 {
        let (g, size, beta) = (self.g(), self.numbers[2] as usize, &self.numbers[7..]);
        let mut out = 0;
        for a in 0..size {
            if a < k && size - 1 - a <= g - k {
                let count = crate::params::choose(k - 1, a) * crate::params::choose(g - k, size - 1 - a);
                out += (beta[a] * count as u64) as i64;
            }
        }
        out
    }

    /// The share and the rest of a party in an active set, both times D, from the sums of its pieces and the noises of
    /// a list of groups, of which those that hold it count.
    pub fn finish(
        &self,
        party: usize,
        active: u64,
        sums: &[i64],
        noises: &Noises,
    ) -> Zeroizing<(Long, Long)> {
        let (g, beta) = (self.g(), &self.numbers[7..]);
        let mut out = Zeroizing::new((vec![[0i64; 256]; L + K], vec![[0i64; 256]; L + K]));
        // On all rows and for all draws, L times the weighted sum stays below 2^60 in size (computed in section 6 of
        // proofs/pingo-keys.md).
        for k in 1..g.min(self.active) + 1 {
            let (part, weight) = (self.lcm / k as i64, self.weight(k));
            for c in 0..SIZE {
                let x = sums[(k - 1) * SIZE + c];
                out.0[c / 256][c % 256] = out.0[c / 256][c % 256].wrapping_add(part.wrapping_mul(x));
                out.1[c / 256][c % 256] = out.1[c / 256][c % 256].wrapping_add(weight.wrapping_mul(x));
            }
        }
        for m in 0..noises.len() {
            if (noises[m].0 >> party) & 1 == 1 {
                let weight = beta[(noises[m].0 & active).count_ones() as usize - 1] as i64;
                for j in 0..L + K {
                    for i in 0..256 {
                        out.1[j][i] = out.1[j][i].wrapping_add(weight.wrapping_mul(noises[m].1[j][i] as i64));
                    }
                }
            }
        }
        for j in 0..L + K {
            for i in 0..256 {
                let known = self.lcm.wrapping_mul(out.1[j][i]).wrapping_add(1 << (WEIGHT - 1)) >> WEIGHT;
                out.1[j][i] = out.0[j][i].wrapping_sub(known);
            }
        }
        out
    }
}

/// Writes the salt, a set and a root into one lane of an input.
fn lay(input: &mut [[u64; LANES]; WORDS], l: usize, salt: &Digest, set: u64, root: &Digest) {
    for i in 0..8 {
        let (mut first, mut second) = (0, 0);
        for b in 0..8 {
            first |= (salt[8 * i + b] as u64) << (8 * b);
            second |= (root[8 * i + b] as u64) << (8 * b);
        }
        input[i][l] = first;
        input[9 + i][l] = second;
    }
    input[8][l] = set;
}

/// Takes count blocks from each of the four streams.
fn squeeze(four: &mut Four, count: usize, blocks: &mut [[u8; 136]]) {
    for b in 0..count {
        let words = four.block();
        for l in 0..LANES {
            for w in 0..WORDS {
                blocks[l * count + b][8 * w..8 * w + 8].copy_from_slice(&words[w][l].to_le_bytes());
            }
        }
    }
}

/// One draw of a shape from blocks. Its verdict is opened.
fn drawn(s: &gauss::Shape, blocks: &[[u8; 136]], out: &mut [[i32; 256]]) -> bool {
    let (one, two) = out.split_at_mut(L);
    ct::open(s.sample(blocks, one, two))
}

/// One draw of a shape from the stream of a label, the salt, a set and a root. Its verdict is opened.
fn sample(
    s: &gauss::Shape,
    label: &[u8],
    salt: &Digest,
    set: u64,
    root: &Digest,
    out: &mut [[i32; 256]],
) -> bool {
    let mut stream = Xof::labelled(label).with(salt).with(&set.to_le_bytes()).with(root).finish();
    let mut blocks = Zeroizing::new(vec![[0u8; 136]; s.blocks()]);
    for b in 0..blocks.len() {
        stream.squeeze(&mut blocks[b]);
    }
    drawn(s, &blocks, out)
}
