//! Points over K of values drawn from the seeds. The point is the sum of phi_U(j) times the piece of U. Pieces with one
//! weight are added first: the sets go in the order of their public weights, a quarter of them to each lane.
use super::Layout;
use super::Parts;
use super::ext::Ext;
use super::small;
use super::small::Wire;
use crate::hash;
use crate::hash::Digest;
use crate::params::Row;
use crate::params::SCORE_BITS;
use crate::seeds;
use crate::stream::Four;
use crate::stream::LANES;
use crate::stream::Label;
use crate::stream::Lanes;
use crate::stream::Start;
use crate::stream::WORDS;
use zeroize::Zeroize;

/// The order in which the lanes read the sets.
pub struct Order {
    /// For each step, the set of each lane.
    sets: Vec<[usize; LANES]>,
    /// Its weight, or zero where a lane has no set left.
    weights: Vec<[u8; LANES]>,
}

impl Order {
    /// For a signer's sets.
    pub fn new(p: Parts) -> Order {
        let (s, me) = (p.seeds, p.place as u8 + 1);
        let mut ratio = vec![0u8; s.t];
        for u in 0..s.t {
            ratio[u] = small::mul(me ^ (u as u8 + 1), small::inverse(u as u8 + 1));
        }
        let mut by_weight = vec![Vec::new(); 256];
        for i in 0..s.sets.len() {
            let mut phi = 1;
            for u in 0..s.t {
                if (s.sets[i] >> u) & 1 == 1 {
                    phi = small::mul(phi, ratio[u]);
                }
            }
            by_weight[phi as usize].push(i);
        }
        let steps = s.sets.len().div_ceil(LANES);
        let (mut sets, mut weights) = (vec![[0; LANES]; steps], vec![[0; LANES]; steps]);
        let mut at = 0;
        for phi in 0..256 {
            for k in 0..by_weight[phi].len() {
                sets[at % steps][at / steps] = by_weight[phi][k];
                weights[at % steps][at / steps] = phi as u8;
                at += 1;
            }
        }
        Order { sets, weights }
    }

    fn start(&self, p: Parts, step: usize, on: &Start, four: &mut Four) {
        let (i, s) = (&self.sets[step], p.seeds);
        let seeds = [&s.seeds[i[0]], &s.seeds[i[1]], &s.seeds[i[2]], &s.seeds[i[3]]];
        four.start(on, seeds, [s.groups[i[0]], s.groups[i[1]], s.groups[i[2]], s.groups[i[3]]]);
    }

    /// Moves the sums of the lanes whose weight ends at this step into the planes that the weight names.
    fn flush(&self, step: usize, sums: &mut [Lanes], planes: &mut [u64]) {
        let n = sums.len();
        for lane in 0..LANES {
            let phi = self.weights[step][lane];
            if step + 1 == self.sets.len() || self.weights[step + 1][lane] != phi {
                for c in 0..8 {
                    if (phi >> c) & 1 == 1 {
                        for w in 0..n {
                            planes[c * n + w] ^= sums[w][lane];
                        }
                    }
                }
                for w in 0..n {
                    sums[w][lane] = 0;
                }
            }
        }
    }
}

/// Eight planes of the first words of the streams: plane c adds the pieces whose weight has bit c.
pub struct Planes {
    words: usize,
    planes: Vec<u64>,
}

impl Drop for Planes {
    fn drop(&mut self) {
        self.planes.zeroize();
    }
}

impl Planes {
    /// From one stream for each set.
    pub fn draw(p: Parts, order: &Order, label: &str, input: &[u8], words: usize) -> Planes {
        let (on, mut four) = (Label::new(label).on(input), Four::idle());
        let (mut sums, mut planes) = (vec![[0u64; LANES]; words], vec![0u64; 8 * words]);
        for step in 0..order.sets.len() {
            order.start(p, step, &on, &mut four);
            for from in (0..words).step_by(WORDS) {
                let block = four.block();
                let count = if words - from < WORDS { words - from } else { WORDS };
                for w in 0..count {
                    for lane in 0..LANES {
                        sums[from + w][lane] ^= block[w][lane];
                    }
                }
            }
            order.flush(step, &mut sums, &mut planes);
        }
        sums.zeroize();
        Planes { words, planes }
    }

    /// The points of the bits in the words from at on, one bit for each attempt.
    pub fn wire(&self, at: usize, words: usize) -> Wire {
        let mut out = Wire::zero(words);
        for c in 0..8 {
            out.0[c * words..(c + 1) * words].copy_from_slice(&self.planes[c * self.words + at..][..words]);
        }
        out
    }

    /// The point of the element in the four words from at on.
    pub fn element(&self, at: usize) -> Ext {
        let mut out = Ext::ZERO;
        for c in (0..8).rev() {
            out = out.double().plus(&Ext::of_words(&self.planes[c * self.words + at..][..4]));
        }
        out
    }
}

fn bit_label() -> Label {
    Label::new(seeds::BIT)
}

/// The points of the bits of the masks of scores: wire 13 a + l holds bit l of the a-th active signer of each attempt.
pub fn masks(p: Parts, order: &Order, pid: &Digest, layout: Layout) -> Vec<Wire> {
    let row = &p.d.row;
    let (label, slots) = (bit_label(), layout.attempts * row.active);
    // A block's stream has two bytes for each attempt and active signer.
    let each = slots.div_ceil(4);
    let words = each * layout.blocks;
    let (mut sums, mut planes) = (vec![[0u64; LANES]; words], vec![0u64; 8 * words]);
    let (mut on, mut four) = (Vec::with_capacity(layout.blocks), Four::idle());
    for b in 0..layout.blocks {
        let mut input = pid.to_vec();
        input.extend_from_slice(&hash::number(b));
        on.push(label.on(&input));
    }
    let mut keep = vec![[0u64; LANES]; each * row.turns()];
    for step in 0..order.sets.len() {
        keep.fill([0; LANES]);
        for lane in 0..LANES {
            kept(row, p.seeds.sets[order.sets[step][lane]], slots, lane, &mut keep);
        }
        for b in 0..layout.blocks {
            order.start(p, step, &on[b], &mut four);
            add_kept(&mut four, &keep, b % row.turns() * each, &mut sums, b * each, each);
        }
        order.flush(step, &mut sums, &mut planes);
    }
    sums.zeroize();
    let out = spread(row, layout, &planes);
    planes.zeroize();
    out
}

/// Marks in one lane, for each turn, the slots of the signers that a set lacks. It gives no piece to the others.
fn kept(row: &Row, u: u32, slots: usize, lane: usize, keep: &mut [Lanes]) {
    let each = slots.div_ceil(4);
    for turn in 0..row.turns() {
        let mut a = 0;
        for slot in 0..slots {
            let place = if turn + a < row.t { turn + a } else { turn + a - row.t };
            let lacks = (!u >> place) as u64 & 1;
            keep[turn * each + slot / 4][lane] |= (lacks * 0xffff) << (16 * (slot % 4));
            a = if a + 1 == row.active { 0 } else { a + 1 };
        }
    }
}

/// Adds the marked bits of the next words of the streams.
fn add_kept(four: &mut Four, keep: &[Lanes], marks: usize, sums: &mut [Lanes], at: usize, each: usize) {
    for from in (0..each).step_by(WORDS) {
        let block = four.block();
        let count = if each - from < WORDS { each - from } else { WORDS };
        for w in 0..count {
            for lane in 0..LANES {
                sums[at + from + w][lane] ^= block[w][lane] & keep[marks + from + w][lane];
            }
        }
    }
}

/// From two bytes for each slot to one wire for each bit.
fn spread(row: &Row, layout: Layout, planes: &[u64]) -> Vec<Wire> {
    let slots = layout.attempts * row.active;
    let each = slots.div_ceil(4);
    let words = each * layout.blocks;
    let width = layout.count().div_ceil(64);
    let mut out = Vec::with_capacity(row.active * SCORE_BITS);
    for _ in 0..row.active * SCORE_BITS {
        out.push(Wire::zero(width));
    }
    for c in 0..8 {
        for b in 0..layout.blocks {
            for slot in 0..slots {
                let (k, a) = (b * layout.attempts + slot / row.active, slot % row.active);
                let x = planes[c * words + b * each + slot / 4] >> (16 * (slot % 4));
                for l in 0..SCORE_BITS {
                    out[SCORE_BITS * a + l].0[c * width + k / 64] |= ((x >> l) & 1) << (k % 64);
                }
            }
        }
    }
    out
}
