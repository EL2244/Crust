//! Pads and covers of firm batches. A value follows from its key, set, label, class and offset.
use crate::Set;
use crate::fp;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::lanes;
use crate::lanes::LANES;
use crate::lanes::States;
use crate::lanes::WORDS;
use crate::long;
use mldsa::Q;
use zeroize::Zeroize;

/// The class of a stream: bits, residues modulo q or residues modulo p.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// Bits, also for points of bits and for elements of K.
    Bits,
    /// Residues modulo q, also for elements of F.
    Long,
    /// Residues modulo p, also for their check ring.
    Short,
    /// Values modulo 2^n, also for their points and check ring. Pads count units of 16 bits.
    Wide,
    /// Residues modulo the large prime, also for their check ring. They have no pads and no words.
    Large,
}

/// All that a stream reads but its key and its set.
#[derive(Clone, Copy)]
pub struct Label {
    /// The name of the set-up.
    pub setup: Digest,
    /// The round, and the digest before it.
    pub round: usize,
    /// See round.
    pub view: Digest,
    /// The class.
    pub class: Class,
}

const PAD: &str = "seed-engine/firm-pad";

/// The input of F, but for the set and the number of the spare.
fn input(label: &Label) -> [u8; 8 * WORDS] {
    let (mut out, round) = ([0; 8 * WORDS], (label.round as u16).to_le_bytes());
    out[..64]
        .copy_from_slice(&hash::digest("seed-engine/firm-pad-name", &[&label.setup, &round, &label.view]));
    out[68] = label.class as u8;
    out[77..80].copy_from_slice(&[0, 1, 0x04]);
    out[8 * WORDS - 1] = 0x80;
    out
}

/// The residue that takes the place of refused value number at.
fn spare(block: &[u8; 8 * WORDS], key: &Key, set: Set, at: usize, short: bool) -> u32 {
    let (mut bytes, number) = ([0u8; 128], (at as u64 + 1).to_le_bytes());
    hash::prf(key, PAD, &[&block[..64], &set.to_le_bytes(), &block[68..69], &number]).squeeze(&mut bytes);
    let out = long::first_good(&bytes, short).unwrap_or(0);
    bytes.zeroize();
    out
}

/// Values from strings of three bytes, or of ten bits with three in four bytes, and whether one is refused.
fn values(bytes: &[u8], short: bool, out: &mut [u32]) -> bool {
    let mut over = 0;
    for i in 0..if short { out.len() } else { 0 } {
        let b = &bytes[4 * (i / 3)..4 * (i / 3) + 4];
        out[i] = (u32::from_le_bytes([b[0], b[1], b[2], b[3]]) >> (10 * (i % 3))) & 1023;
        over |= (fp::MOD - 1).wrapping_sub(out[i]);
    }
    for i in 0..if short { 0 } else { out.len() } {
        out[i] = bytes[3 * i] as u32 | (bytes[3 * i + 1] as u32) << 8 | (bytes[3 * i + 2] as u32 & 127) << 16;
        over |= (Q - 1).wrapping_sub(out[i]);
    }
    ct::open(over >> 31) == 1
}

/// The units of a pad for one value modulo 2^n.
pub fn units(n: usize) -> usize {
    n.div_ceil(16)
}

/// Value i modulo 2^n among such units, with higher bits left in. Above 16 bits the high unit lies gap units after the
/// low one, and with no gap the two stand side by side.
#[inline(always)]
pub fn value(units: &[u32], n: usize, i: usize, gap: usize) -> u64 {
    let (low, high) = if gap == 0 { (2 * i, 2 * i + 1) } else { (i, i + gap) };
    if n > 16 { units[low] as u64 | (units[high] as u64) << 16 } else { units[i] as u64 }
}

/// Takes the keys from..to, one in each lane.
fn keyed(states: &mut States, key: &mut [u8; 8 * WORDS], keys: &[Key], from: usize, to: usize) {
    for l in from..to {
        key[5..37].copy_from_slice(&keys[l]);
        states.absorb(l - from, key);
    }
}

/// Takes the inputs for the sets from..to.
fn named(states: &mut States, block: &mut [u8; 8 * WORDS], sets: &[Set], from: usize, to: usize) {
    for l in from..to {
        block[64..68].copy_from_slice(&sets[l].to_le_bytes());
        states.absorb(l - from, block);
    }
}

/// Writes the block of one lane.
#[inline(always)]
fn lay(states: &States, lane: usize, into: &mut [u8]) {
    for w in 0..WORDS {
        into[8 * w..8 * w + 8].copy_from_slice(&states.words[w][lane].to_le_bytes());
    }
}

/// Writes block b of the streams from..to.
fn lay_all(states: &States, bytes: &mut [Vec<u8>], from: usize, to: usize, b: usize) {
    for l in from..to {
        lay(states, l - from, &mut bytes[l][8 * WORDS * b..8 * WORDS * (b + 1)]);
    }
}

/// Appends so many blocks of the streams from..to.
fn squeezed(states: &mut States, bytes: &mut Vec<Vec<u8>>, from: usize, to: usize, blocks: usize) {
    for _ in from..to {
        bytes.push(vec![0u8; 8 * WORDS * blocks]);
    }
    for b in 0..blocks {
        states.permute();
        lay_all(states, bytes, from, to, b);
    }
}

/// The sponges, with their blocks of input.
struct Pass {
    start: [u64; 25],
    states: States,
    key: [u8; 8 * WORDS],
    block: [u8; 8 * WORDS],
}

impl Pass {
    fn group(&mut self, keys: &[Key], sets: &[Set], first: usize, blocks: usize, bytes: &mut Vec<Vec<u8>>) {
        let (from, to) = (LANES * first, keys.len().min(LANES * (first + 1)));
        self.states.start(&self.start);
        keyed(&mut self.states, &mut self.key, keys, from, to);
        self.states.permute();
        named(&mut self.states, &mut self.block, sets, from, to);
        squeezed(&mut self.states, bytes, from, to, blocks);
    }

    /// So many blocks of the stream of each key.
    fn all(&mut self, keys: &[Key], sets: &[Set], blocks: usize) -> Vec<Vec<u8>> {
        let mut bytes = Vec::with_capacity(keys.len());
        self.key[..5].copy_from_slice(&lanes::KEY_HEAD);
        for first in 0..keys.len().div_ceil(LANES) {
            self.group(keys, sets, first, blocks, &mut bytes);
        }
        self.key.zeroize();
        bytes
    }
}

/// Keeps the first len bytes.
fn shorten(bytes: &mut Vec<u8>, len: usize) {
    bytes[len..].zeroize();
    bytes.truncate(len);
}

/// Units of 16 bits.
fn halves(bytes: &[u8], count: usize) -> Vec<u32> {
    let mut out = vec![0; count];
    for i in 0..count {
        out[i] = bytes[2 * i] as u32 | (bytes[2 * i + 1] as u32) << 8;
    }
    out
}

/// Residues, with spares in the places of refused values.
fn good(block: &[u8; 8 * WORDS], key: &Key, set: Set, bytes: &[u8], count: usize, short: bool) -> Vec<u32> {
    let (mut out, end) = (vec![0; count], if short { fp::MOD } else { Q });
    let any = values(bytes, short, &mut out);
    for i in 0..if any { count } else { 0 } {
        if ct::open(out[i] >= end) {
            out[i] = spare(block, key, set, i, short);
        }
    }
    out
}

fn shorten_all(bytes: &mut [Vec<u8>], count: usize, len: usize) {
    for l in 0..count {
        shorten(&mut bytes[l], len);
    }
}

fn all_halves(bytes: &[Vec<u8>], keys: usize, count: usize) -> Vec<Vec<u32>> {
    let mut out = Vec::new();
    for l in 0..keys {
        out.push(halves(&bytes[l], count));
    }
    out
}

fn all_good(
    block: &[u8; 8 * WORDS],
    keys: &[Key],
    sets: &[Set],
    bytes: &[Vec<u8>],
    count: usize,
    short: bool,
) -> Vec<Vec<u32>> {
    let mut out = Vec::new();
    for l in 0..keys.len() {
        out.push(good(block, &keys[l], sets[l], &bytes[l], count, short));
    }
    out
}

/// For keys with their sets, the first count values of each stream: bytes for Bits, one in each entry of the first
/// list, and else residues in the second. LANES keys cost as much as one. The caller wipes the lists and the stack.
pub fn streams(label: &Label, keys: &[Key], sets: &[Set], count: usize) -> (Vec<Vec<u8>>, Vec<Vec<u32>>) {
    let (start, states, block) = (lanes::prefix("KMAC", PAD), States::new(), input(label));
    let (mut pass, short) = (Pass { start, states, key: [0; 8 * WORDS], block }, label.class == Class::Short);
    let len = [count, 3 * count, 4 * count.div_ceil(3), 2 * count, 0][label.class as usize];
    let mut bytes = pass.all(keys, sets, len.div_ceil(8 * WORDS));
    if label.class == Class::Bits {
        shorten_all(&mut bytes, keys.len(), len);
        return (bytes, Vec::new());
    }
    let residues = if label.class == Class::Wide {
        all_halves(&bytes, keys.len(), count)
    } else {
        all_good(&pass.block, keys, sets, &bytes, count, short)
    };
    bytes.zeroize();
    (bytes, residues)
}
