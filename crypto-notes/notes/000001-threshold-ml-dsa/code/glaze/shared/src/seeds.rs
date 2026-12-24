//! Values that are shared with no message. Signers have places 0 to T - 1, and place j is the point j + 1. Each set U
//! of f places has a seed, which the signers outside U hold. A value is a sum of one piece for each set, and a signer
//! turns its pieces into a point of a polynomial of degree f.
//!
//! A stream is read as a string of bits, low bit of each byte first. It holds the pieces of the integer masks in turn,
//! with no gap: for the size m, 32 bits whose ones beta counts, then u_1 and u_2 in m + 43 bits each, low bit first.
//! The piece is 2^(m + 43) (beta - 17) + u_1 + u_2 + 1. From the next multiple of 64 bits on, each field mask takes
//! 256 bits, of which the first 255 serve.
use crate::field::Fe;
use crate::hash::Seed;
use crate::params::SCORE_BITS;
use crate::params::STEP_BITS;
use crate::stream::Four;
use crate::stream::LANES;
use crate::stream::Label;
use crate::stream::Lanes;
use crate::stream::Start;
use crate::stream::WORDS;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// What one signer holds of the seeds of a signer set.
pub struct Seeds {
    /// T.
    pub t: usize,
    /// f.
    pub f: usize,
    /// This signer's place.
    pub me: usize,
    /// The sets U of f places without me, one bit for each place, as sets gives them.
    pub sets: Vec<u32>,
    /// For each set, the parties of the signer set outside U, one bit for each party.
    pub groups: Vec<u64>,
    /// For each set, its seed.
    pub seeds: Vec<Seed>,
    /// For each set, the weight of its pieces in this signer's point, times the integer that unscale takes back.
    weights: Vec<i64>,
    unscale: Fe,
}

impl Drop for Seeds {
    fn drop(&mut self) {
        self.seeds.zeroize();
    }
}

/// All sets of f among t places that lack the place me, as rising numbers.
pub fn sets(t: usize, f: usize, me: usize) -> Vec<u32> {
    let mut out = Vec::new();
    for u in 0..1u32 << t {
        if u.count_ones() as usize == f && (u >> me) & 1 == 0 {
            out.push(u);
        }
    }
    out
}

/// The parties of the signer set outside the set u of places.
pub fn group(set: &[usize], u: u32) -> u64 {
    let mut out = 0;
    for p in 0..set.len() {
        if (u >> p) & 1 == 0 {
            out |= 1 << set[p];
        }
    }
    out
}

/// The weights L_j of the points of all t places in interpolation at 0.
pub fn lagrange(t: usize) -> Vec<Fe> {
    let mut out = Vec::with_capacity(t);
    for j in 0..t {
        let (mut above, mut below) = (Fe::ONE, Fe::ONE);
        for l in 0..t {
            if l != j {
                above = above * Fe::small(l as u64 + 1);
                below = below * Fe::signed(l as i128 - j as i128);
            }
        }
        out.push(above * below.inverse());
    }
    out
}

/// T! phi_U(j) for one set, unless it passes 64 bits.
fn product(t: usize, me: usize, set: u32) -> Option<i64> {
    let mut w = 1i64;
    for p in 0..t {
        let factor = if (set >> p) & 1 == 1 { p as i64 - me as i64 } else { p as i64 + 1 };
        w = w.checked_mul(factor)?;
    }
    Some(w)
}

/// The weight phi_U(j) of each set at the point j = me + 1, times T! / g for the greatest g that leaves integers, and
/// the element g / T!. T! phi_U(j) is the product of u - j over the points of U and of u over the others, which lies
/// under 2^62.1 for T up to 17. None unless the sizes of the weights sum to less than 2^64.
fn weights(t: usize, me: usize, sets: &[u32]) -> Option<(Vec<i64>, Fe)> {
    let mut out = Vec::with_capacity(sets.len());
    let mut common = 0u64;
    for i in 0..sets.len() {
        let w = product(t, me, sets[i])?;
        let mut other = w.unsigned_abs();
        while other != 0 {
            (common, other) = (other, common % other);
        }
        out.push(w);
    }
    let mut total = 0u128;
    for i in 0..out.len() {
        out[i] /= common as i64;
        total += out[i].unsigned_abs() as u128;
    }
    let mut factorial = Fe::ONE;
    for p in 0..t {
        factorial = factorial * Fe::small(p as u64 + 1);
    }
    if total >> 64 == 0 { Some((out, Fe::small(common) * factorial.inverse())) } else { None }
}

/// The bits whose ones a piece counts.
const COUNTED: u32 = 32;
/// The widest u that a piece in one limb takes: such a piece is under 17 * 2^58 = 2^62.1 in size.
pub const NARROW: u32 = 58;
/// A wider piece has two limbs, cut at this bit. The low one is under 2^54.1, and the high one under 2^57.1 for u of up
/// to 106 bits.
pub const CUT: u32 = 53;
/// A piece in the field has five limbs of 51 bits.
pub const LIMB: u32 = 51;
/// Their count.
pub const LIMBS: usize = 5;

/// The n bits of each lane from the given bit on, for n below 64. It reads the word after them too.
#[inline(always)]
fn take(words: &[Lanes], bit: usize, n: u32) -> Lanes {
    let (low, high, s) = (&words[bit / 64], &words[bit / 64 + 1], (bit % 64) as u32);
    let mut out = [0; LANES];
    for l in 0..LANES {
        out[l] = ((low[l] >> s) | ((high[l] << 1) << (63 - s))) & ((1 << n) - 1);
    }
    out
}

/// The same for a place that is fixed at compile time, which reads no word past the bits.
#[inline(always)]
fn take_at<const BIT: usize, const N: u32, const LEN: usize>(words: &[Lanes; LEN]) -> Lanes {
    let s = (BIT % 64) as u32;
    let mut out = [0; LANES];
    for l in 0..LANES {
        out[l] = words[BIT / 64][l] >> s;
        if s + N > 64 {
            out[l] |= words[BIT / 64 + 1][l] << (64 - s);
        }
        out[l] &= (1 << N) - 1;
    }
    out
}

/// The size whose pieces take 136 bits, so that eight of them fill a block.
const EVEN: u8 = 9;
const EVEN_STEP: u32 = EVEN as u32 + STEP_BITS;

/// The piece of that size whose three parts start at these bits of a block.
#[inline(always)]
fn even<const A: usize, const B: usize, const C: usize>(block: &[Lanes; WORDS]) -> Lanes {
    const { assert!(B == A + COUNTED as usize && C == B + EVEN_STEP as usize && A.is_multiple_of(136)) }
    let steps = counted(take_at::<A, COUNTED, WORDS>(block));
    limb(steps, EVEN_STEP, take_at::<B, EVEN_STEP, WORDS>(block), take_at::<C, EVEN_STEP, WORDS>(block), 1)
}

/// The ones of each lane, less 17.
#[inline(always)]
fn counted(x: Lanes) -> Lanes {
    let mut out = [0; LANES];
    for l in 0..LANES {
        out[l] = (x[l].count_ones() as u64).wrapping_sub(17);
    }
    out
}

/// The sets that one pass reads side by side, with a weight for each lane and a mask that is set on lanes in use.
struct Batch {
    sets: [usize; LANES],
    weights: [i64; LANES],
    live: [i64; LANES],
}

/// Sums of limbs of pieces, times the weights and plain. Limbs are under 2^62.1 in size and the weights sum to less
/// than 2^64, so no sum passes 2^126.1.
struct Sums {
    weighed: Vec<i128>,
    plain: Vec<i128>,
    /// The limbs of one batch, as signed words.
    limbs: Words,
}

impl Drop for Sums {
    fn drop(&mut self) {
        self.weighed.zeroize();
        self.plain.zeroize();
    }
}

impl Sums {
    fn new(limbs: usize) -> Sums {
        Sums { weighed: vec![0; limbs], plain: vec![0; limbs], limbs: Words(vec![[0; LANES]; limbs]) }
    }

    /// Adds the limbs from one place to another, times the weights of their lanes.
    fn weigh(&mut self, from: usize, to: usize, weights: &[i64; LANES]) {
        let (sums, limbs) = (&mut self.weighed[from..to], &self.limbs.0[from..to]);
        for i in 0..sums.len() {
            let mut sum = sums[i];
            for l in 0..LANES {
                sum = sum.wrapping_add((weights[l] as i128).wrapping_mul(limbs[i][l] as i64 as i128));
            }
            sums[i] = sum;
        }
    }

    /// Adds the limbs from one place to another, on the lanes in use.
    fn add(&mut self, from: usize, to: usize, live: &[i64; LANES]) {
        let (sums, limbs) = (&mut self.plain[from..to], &self.limbs.0[from..to]);
        for i in 0..sums.len() {
            let mut sum = sums[i];
            for l in 0..LANES {
                sum = sum.wrapping_add((limbs[i][l] as i64 & live[l]) as i128);
            }
            sums[i] = sum;
        }
    }

    /// Reads eight limbs from a block that holds eight pieces of the size EVEN.
    fn cut_even(&mut self, block: &[Lanes; WORDS], at: usize) {
        let limbs = &mut self.limbs.0[at..at + 8];
        limbs[0] = even::<0, 32, 84>(block);
        limbs[1] = even::<136, 168, 220>(block);
        limbs[2] = even::<272, 304, 356>(block);
        limbs[3] = even::<408, 440, 492>(block);
        limbs[4] = even::<544, 576, 628>(block);
        limbs[5] = even::<680, 712, 764>(block);
        limbs[6] = even::<816, 848, 900>(block);
        limbs[7] = even::<952, 984, 1036>(block);
    }

    /// Reads the limbs of these masks from words of one batch of streams, to the places from at on.
    fn cut(&mut self, words: &[Lanes], sizes: &[u8], fields: usize, mut at: usize) {
        let (limbs, mut bit) = (&mut self.limbs.0[..], 0);
        for e in 0..sizes.len() {
            let w = sizes[e] as u32 + STEP_BITS;
            let steps = counted(take(words, bit, COUNTED));
            let (one, two) = (bit + COUNTED as usize, bit + (COUNTED + w) as usize);
            if w <= NARROW {
                limbs[at] = limb(steps, w, take(words, one, w), take(words, two, w), 1);
                at += 1;
            } else {
                let (cut, rest) = (CUT as usize, w - CUT);
                limbs[at] = limb([0; LANES], 0, take(words, one, CUT), take(words, two, CUT), 1);
                limbs[at + 1] =
                    limb(steps, rest, take(words, one + cut, rest), take(words, two + cut, rest), 0);
                at += 2;
            }
            bit = two + w as usize;
        }
        for i in 0..fields {
            let mut piece = [[0; LANES]; 4];
            piece.copy_from_slice(&words[bit.div_ceil(64) + 4 * i..][..4]);
            let five = &mut limbs[at + LIMBS * i..][..LIMBS];
            five[0] = take_at::<0, LIMB, 4>(&piece);
            five[1] = take_at::<51, LIMB, 4>(&piece);
            five[2] = take_at::<102, LIMB, 4>(&piece);
            five[3] = take_at::<153, LIMB, 4>(&piece);
            five[4] = take_at::<204, LIMB, 4>(&piece);
        }
    }
}

/// 2^w steps + a + b + one, lane by lane, modulo 2^64.
#[inline(always)]
fn limb(steps: Lanes, w: u32, a: Lanes, b: Lanes, one: u64) -> Lanes {
    let mut out = [0; LANES];
    for l in 0..LANES {
        out[l] = (steps[l] << w).wrapping_add(a[l]).wrapping_add(b[l]).wrapping_add(one);
    }
    out
}

/// The element whose five limbs stand at this place.
fn field_of(limbs: &[i128], at: usize) -> Fe {
    let mut out = Fe::ZERO;
    for i in (0..LIMBS).rev() {
        out = out * Fe::small(1 << LIMB) + Fe::signed(limbs[at + i]);
    }
    out
}

/// The words of a stream and the limbs that these masks take.
fn extent(sizes: &[u8], fields: usize) -> (usize, usize) {
    let (mut bits, mut limbs) = (0, LIMBS * fields);
    for e in 0..sizes.len() {
        let w = sizes[e] as u32 + STEP_BITS;
        assert!(w <= 106);
        bits += (COUNTED + 2 * w) as usize;
        limbs += if w <= NARROW { 1 } else { 2 };
    }
    (bits.div_ceil(64) + 4 * fields, limbs)
}

/// Words of all lanes, which are wiped on drop.
struct Words(Vec<Lanes>);

impl Drop for Words {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// The streams under one label and input, with room for whole blocks that hold some words and for the word after them.
struct Room {
    start: Start,
    four: Four,
    words: Words,
}

impl Room {
    fn new(label: &str, input: &[u8], words: usize) -> Room {
        let words = Words(vec![[0; LANES]; words.div_ceil(WORDS) * WORDS + 1]);
        Room { start: Label::new(label).on(input), four: Four::idle(), words }
    }

    /// For the keys of count keepers.
    fn keys(view: &[u8; 64], count: usize) -> Room {
        Room::new(KEY, view, 4 * count)
    }

    /// For count slots of two bytes.
    fn bits(input: &[u8], count: usize) -> Room {
        Room::new(BIT, input, count.div_ceil(4))
    }

    /// Takes the next blocks of the streams.
    fn fill(&mut self) {
        for b in 0..self.words.0.len() / WORDS {
            self.words.0[WORDS * b..WORDS * (b + 1)].copy_from_slice(self.four.next());
        }
    }
}

/// Masks that this signer knows, with its own points of them.
pub struct Known {
    /// The integer masks.
    pub ints: Vec<i128>,
    /// The field masks.
    pub fields: Vec<Fe>,
    /// The points.
    pub points: Points,
}

/// This signer's points of some masks.
pub struct Points {
    /// Of the integer masks.
    pub ints: Vec<Fe>,
    /// Of the field masks.
    pub fields: Vec<Fe>,
}

/// This signer's part of the keys and blinds of one view.
pub struct Locks {
    /// Its point of the key of each keeper.
    pub keys: Vec<Fe>,
    /// Its point of the blind of each keeper.
    pub blinds: Vec<Fe>,
    /// The value of its own key, if it is a keeper.
    pub own: Option<Fe>,
}

impl Drop for Known {
    fn drop(&mut self) {
        self.ints.zeroize();
        self.fields.zeroize();
    }
}

impl Drop for Points {
    fn drop(&mut self) {
        self.ints.zeroize();
        self.fields.zeroize();
    }
}

impl Drop for Locks {
    fn drop(&mut self) {
        self.keys.zeroize();
        self.blinds.zeroize();
        self.own.zeroize();
    }
}

impl Seeds {
    /// For the signer at place me of the signer set (its parties, rising), from its seeds in the order of sets. A
    /// refusal wipes the seeds.
    pub fn new(set: &[usize], f: usize, me: usize, seeds: Vec<Seed>) -> Option<Seeds> {
        let (t, mut seeds) = (set.len(), Zeroizing::new(seeds));
        if t > crate::params::MOST_SIGNERS || me >= t || f >= t {
            return None;
        }
        let sets = sets(t, f, me);
        if seeds.len() != sets.len() {
            return None;
        }
        let mut groups = Vec::with_capacity(sets.len());
        for i in 0..sets.len() {
            groups.push(group(set, sets[i]));
        }
        let (weights, unscale) = weights(t, me, &sets)?;
        Some(Seeds { t, f, me, sets, groups, seeds: core::mem::take(&mut *seeds), weights, unscale })
    }

    /// The held sets that lack the places of the mask without, in batches. Lanes past the last set weigh nothing.
    fn batches(&self, without: u32) -> Vec<Batch> {
        let mut out = Vec::with_capacity(self.sets.len() / LANES + 1);
        let mut lane = LANES;
        for i in 0..self.sets.len() {
            if self.sets[i] & without == 0 {
                if lane == LANES {
                    out.push(Batch { sets: [i; LANES], weights: [0; LANES], live: [0; LANES] });
                    lane = 0;
                }
                let last = out.len() - 1;
                out[last].sets[lane] = i;
                out[last].weights[lane] = self.weights[i];
                out[last].live[lane] = -1;
                lane += 1;
            }
        }
        out
    }

    /// The weights of a batch, with zero at the sets that hold the place.
    fn lacking(&self, batch: &Batch, place: usize) -> [i64; LANES] {
        let mut out = batch.weights;
        for l in 0..LANES {
            if (self.sets[batch.sets[l]] >> place) & 1 == 1 {
                out[l] = 0;
            }
        }
        out
    }

    /// Turns to the streams of a batch.
    fn start(&self, batch: &Batch, room: &mut Room) {
        let i = &batch.sets;
        let seeds = [&self.seeds[i[0]], &self.seeds[i[1]], &self.seeds[i[2]], &self.seeds[i[3]]];
        let groups = [self.groups[i[0]], self.groups[i[1]], self.groups[i[2]], self.groups[i[3]]];
        room.four.start(&room.start, seeds, groups);
    }

    /// Fills the room with the streams of a batch.
    fn read(&self, batch: &Batch, room: &mut Room) {
        self.start(batch, room);
        room.fill();
    }

    /// The sums of the pieces of some masks over the held sets that lack the places of without.
    fn sums(
        &self,
        plain: bool,
        without: u32,
        label: &str,
        input: &[u8],
        sizes: &[u8],
        fields: usize,
    ) -> Sums {
        // Leading blocks of eight pieces of the size EVEN are read where they stand.
        let mut first = 0;
        while first + 8 <= sizes.len() && sizes[first..first + 8] == [EVEN; 8] {
            first += 8;
        }
        let (words, limbs) = extent(&sizes[first..], fields);
        let (batches, limbs) = (self.batches(without), first + limbs);
        let (mut room, mut sums) = (Room::new(label, input, words), Sums::new(limbs));
        for b in 0..batches.len() {
            self.start(&batches[b], &mut room);
            for i in 0..first / 8 {
                sums.cut_even(room.four.next(), 8 * i);
            }
            room.fill();
            sums.cut(&room.words.0, &sizes[first..], fields, first);
            sums.weigh(0, limbs, &batches[b].weights);
            if plain {
                sums.add(0, limbs, &batches[b].live);
            }
        }
        sums
    }

    /// The points that weighed sums give.
    fn points_of(&self, sums: &Sums, sizes: &[u8], fields: usize) -> Points {
        let mut out = Points { ints: Vec::with_capacity(sizes.len()), fields: Vec::with_capacity(fields) };
        let mut at = 0;
        for e in 0..sizes.len() {
            let mut x = Fe::signed(sums.weighed[at]);
            at += 1;
            if sizes[e] as u32 + STEP_BITS > NARROW {
                x = x + Fe::signed(sums.weighed[at]) * Fe::small(1 << CUT);
                at += 1;
            }
            out.ints.push(x * self.unscale);
        }
        for i in 0..fields {
            out.fields.push(field_of(&sums.weighed, at + LIMBS * i) * self.unscale);
        }
        out
    }

    /// The masks known to this signer: one integer mask for each size, then a count of field masks, all from one
    /// stream for each set. Sizes are at most 63.
    pub fn known(&self, label: &str, input: &[u8], sizes: &[u8], fields: usize) -> Known {
        let sums = self.sums(true, 0, label, input, sizes, fields);
        let points = self.points_of(&sums, sizes, fields);
        let mut out =
            Known { ints: Vec::with_capacity(sizes.len()), fields: Vec::with_capacity(fields), points };
        let mut at = 0;
        for e in 0..sizes.len() {
            // A mask is under 17 * 2^106 times the count of sets, which is 2^123.8 at T = 17.
            let mut x = sums.plain[at];
            at += 1;
            if sizes[e] as u32 + STEP_BITS > NARROW {
                x = x.wrapping_add(sums.plain[at] << CUT);
                at += 1;
            }
            out.ints.push(x);
        }
        for i in 0..fields {
            out.fields.push(field_of(&sums.plain, at + LIMBS * i));
        }
        out
    }

    /// This signer's points of the masks known to the signer at place owner.
    pub fn points(&self, owner: usize, label: &str, input: &[u8], sizes: &[u8], fields: usize) -> Points {
        self.points_of(&self.sums(false, 1 << owner, label, input, sizes, fields), sizes, fields)
    }

    /// This signer's point of a field value drawn over all sets.
    pub fn common(&self, label: &str, input: &[u8]) -> Fe {
        self.points_of(&self.sums(false, 0, label, input, &[], 1), &[], 1).fields[0]
    }

    /// Keys and blinds under a view, from two streams for each set, under the labels KEY and BLIND: each holds 32 bytes
    /// for each keeper in turn. A set that holds a keeper gives no piece of its key.
    pub fn locks(&self, view: &[u8; 64], keepers: &[usize]) -> Locks {
        let (batches, count) = (self.batches(0), keepers.len());
        let (mut room, mut sums) = (Room::keys(view, count), Sums::new(LIMBS * count));
        for b in 0..batches.len() {
            self.read(&batches[b], &mut room);
            sums.cut(&room.words.0, &[], count, 0);
            for i in 0..count {
                sums.weigh(LIMBS * i, LIMBS * (i + 1), &self.lacking(&batches[b], keepers[i]));
                if keepers[i] == self.me {
                    sums.add(LIMBS * i, LIMBS * (i + 1), &batches[b].live);
                }
            }
        }
        let mut own = None;
        for i in 0..count {
            if keepers[i] == self.me {
                own = Some(field_of(&sums.plain, LIMBS * i));
            }
        }
        let mut keys = self.points_of(&sums, &[], count);
        let mut blinds = self.points_of(&self.sums(false, 0, BLIND, view, &[], count), &[], count);
        Locks { keys: core::mem::take(&mut keys.fields), blinds: core::mem::take(&mut blinds.fields), own }
    }

    /// The sums s_l of the bits of this signer's own masks of scores, for each attempt of a block. A set has one
    /// stream for a block, on the input pid and block: attempt by attempt, two bytes for each active signer in order,
    /// whose low 13 bits serve. slot is this signer's number among the active ones.
    pub fn bit_sums(
        &self,
        input: &[u8],
        active: usize,
        slot: usize,
        attempts: usize,
    ) -> Vec<[u16; SCORE_BITS]> {
        let batches = self.batches(0);
        let mut room = Room::bits(input, active * attempts);
        let mut lanes = Words(vec![[0; LANES]; SCORE_BITS * attempts]);
        for b in 0..batches.len() {
            self.read(&batches[b], &mut room);
            for k in 0..attempts {
                let bits = take(&room.words.0, 16 * (k * active + slot), SCORE_BITS as u32);
                for i in 0..SCORE_BITS {
                    let sum = &mut lanes.0[SCORE_BITS * k + i];
                    for l in 0..LANES {
                        sum[l] = sum[l].wrapping_add((bits[l] >> i) & batches[b].live[l] as u64 & 1);
                    }
                }
            }
        }
        let mut out = vec![[0u16; SCORE_BITS]; attempts];
        for k in 0..attempts {
            for i in 0..SCORE_BITS {
                for l in 0..LANES {
                    out[k][i] = out[k][i].wrapping_add(lanes.0[SCORE_BITS * k + i][l] as u16);
                }
            }
        }
        out
    }

    /// This signer's points of the sums s_l of each active signer (places, in order) for one attempt of a block.
    pub fn bit_points(&self, input: &[u8], actives: &[usize], attempt: usize) -> Vec<[Fe; SCORE_BITS]> {
        let (batches, active) = (self.batches(0), actives.len());
        let mut room = Room::bits(input, active * (attempt + 1));
        // The halves of the weights are summed apart, so that no lane passes 64 bits.
        let mut low = Words(vec![[0; LANES]; SCORE_BITS * active]);
        let mut high = Words(vec![[0; LANES]; SCORE_BITS * active]);
        for b in 0..batches.len() {
            self.read(&batches[b], &mut room);
            for a in 0..active {
                let weights = self.lacking(&batches[b], actives[a]);
                let bits = take(&room.words.0, 16 * (attempt * active + a), SCORE_BITS as u32);
                for i in 0..SCORE_BITS {
                    let (low, high) = (&mut low.0[SCORE_BITS * a + i], &mut high.0[SCORE_BITS * a + i]);
                    for l in 0..LANES {
                        let set = ((bits[l] >> i) & 1).wrapping_neg();
                        low[l] = low[l].wrapping_add(set & weights[l] as u32 as u64);
                        high[l] = high[l].wrapping_add(set & (weights[l] >> 32) as u64);
                    }
                }
            }
        }
        let mut out = vec![[Fe::ZERO; SCORE_BITS]; active];
        for a in 0..active {
            for i in 0..SCORE_BITS {
                let mut sum = 0i128;
                for l in 0..LANES {
                    let (low, high) = (low.0[SCORE_BITS * a + i][l], high.0[SCORE_BITS * a + i][l]);
                    sum = sum.wrapping_add(low as i128).wrapping_add((high as i64 as i128) << 32);
                }
                out[a][i] = Fe::signed(sum) * self.unscale;
            }
        }
        out
    }
}

/// The limbs of the pieces of some masks, four streams at a time, for crates that weigh them in other ways.
#[cfg(feature = "parts")]
pub struct Pass {
    sizes: Vec<u8>,
    fields: usize,
    first: usize,
    room: Room,
    sums: Sums,
}

#[cfg(feature = "parts")]
impl Pass {
    /// For integer masks of these sizes, at most 63, and then a count of field masks.
    pub fn new(label: &str, input: &[u8], sizes: &[u8], fields: usize) -> Pass {
        let mut first = 0;
        while first + 8 <= sizes.len() && sizes[first..first + 8] == [EVEN; 8] {
            first += 8;
        }
        let (words, limbs) = extent(&sizes[first..], fields);
        let (room, sums) = (Room::new(label, input, words), Sums::new(first + limbs));
        Pass { sizes: sizes.to_vec(), fields, first, room, sums }
    }

    /// Reads four streams.
    pub fn read(&mut self, seeds: [&Seed; LANES], groups: [u64; LANES]) {
        self.room.four.start(&self.room.start, seeds, groups);
        for i in 0..self.first / 8 {
            self.sums.cut_even(self.room.four.next(), 8 * i);
        }
        self.room.fill();
        self.sums.cut(&self.room.words.0, &self.sizes[self.first..], self.fields, self.first);
    }

    /// The limbs last read, as signed words: one or two for an integer piece, and five for a field piece.
    pub fn limbs(&self) -> &[Lanes] {
        &self.sums.limbs.0
    }

    /// Adds the limbs last read, times the weights of the sets of s at these indices, for the first count lanes.
    pub fn weigh(&mut self, s: &Seeds, sets: [usize; LANES], count: usize) {
        let mut weights = [0; LANES];
        for l in 0..count {
            weights[l] = s.weights[sets[l]];
        }
        self.sums.weigh(0, self.sums.weighed.len(), &weights);
    }

    /// The points that the weighed limbs give.
    pub fn points(&self, s: &Seeds) -> Points {
        s.points_of(&self.sums, &self.sizes, self.fields)
    }
}

/// The mask of a score from its sums: bit l is the parity of s_l.
pub fn mask_of(sums: &[u16; SCORE_BITS]) -> u16 {
    let mut out = 0;
    for l in 0..SCORE_BITS {
        out |= (sums[l] & 1) << l;
    }
    out
}

/// The label of the streams of bits.
pub const BIT: &str = "pingo/bit";
/// The label of the streams of keys.
pub const KEY: &str = "pingo/key";
/// The label of the streams of blinds.
pub const BLIND: &str = "pingo/blind";

#[cfg(test)]
mod tests;
