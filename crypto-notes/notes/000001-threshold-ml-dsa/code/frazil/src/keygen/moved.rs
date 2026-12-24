//! The masks under which the key moves: sums of integer pieces of 26 bits, with points in all rings.
use crate::draw::OverRing;
use crate::profile::BOTH;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::sources::OverP;
use crate::sources::OverQ;
use mldsa::Q;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::large;
use seed_engine::lifts;
use seed_engine::pieces::Pieces;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The sets whose pieces are added in one pass.
const SIDE: usize = 8;
/// Lanes that a pass takes at a time.
const TILE: usize = 256;
/// The sets whose products under 2^51 are added before a reduction.
const SPAN: usize = if cfg!(any(test, feature = "lab")) { SIDE } else { MOST };
const MOST: usize = 1 << 12;
const _: () = assert!(MOST.is_multiple_of(SIDE) && MOST as u64 <= u64::MAX >> 51);
#[cfg(not(lean))]
const _: () = assert!(SPAN >= 1 && SPAN <= MOST);

/// The points of the masks.
pub struct Masks {
    /// Modulo P.
    pub large: Vec<u64>,
    /// Modulo q: all at 0, and then, unless the signers are fixed, the first 1,280 in each lane.
    pub long: Vec<Vec<u32>>,
    /// The planes in each slot.
    pub ring: Vec<Vec<u64>>,
}

impl Drop for Masks {
    fn drop(&mut self) {
        self.large.zeroize();
        self.long.zeroize();
        self.ring.zeroize();
    }
}

type Tile = [[u32; TILE]; SIDE];

#[inline(always)]
fn add_wide(sums: &mut [u64], at: usize, x: &Tile, w: &[u32; SIDE]) {
    let sums = &mut sums[at..at + TILE];
    for i in 0..TILE {
        let mut sum = sums[i];
        for k in 0..SIDE {
            sum = sum.wrapping_add((x[k][i] as u64).wrapping_mul(w[k] as u64));
        }
        sums[i] = sum;
    }
}

#[inline(always)]
fn add_narrow(sums: &mut [u32], at: usize, x: &Tile, w: &[u32; SIDE]) {
    let sums = &mut sums[at..at + TILE];
    for i in 0..TILE {
        let mut sum = sums[i];
        for k in 0..SIDE {
            sum = sum.wrapping_add(x[k][i].wrapping_mul(w[k]));
        }
        sums[i] = sum;
    }
}

/// The weights of this holder in all rings.
struct Weights {
    p: OverP,
    q: Vec<OverQ>,
    ring: Vec<OverRing>,
    m: usize,
}

impl Weights {
    fn new(p: &Profile, keys: &Keys) -> Weights {
        let (mut q, mut ring) = (Vec::new(), Vec::new());
        for s in 0..if p.fixed() { 1 } else { 1 + p.lanes() } {
            q.push(OverQ::new(keys, s));
        }
        for s in 0..p.slots {
            ring.push(OverRing::new(keys, s));
        }
        Weights { p: OverP::new(keys), q, ring, m: p.small().m }
    }

    /// Column k takes those of a set: two halves modulo P, then modulo q, then the planes of each slot.
    fn put(&self, set: Set, k: usize, w: &mut [[u32; SIDE]]) {
        let weight = self.p.of(set);
        w[0][k] = weight as u32 & 0x1ff_ffff;
        w[1][k] = (weight >> 25) as u32;
        for s in 0..self.q.len() {
            w[2 + s][k] = self.q[s].of(set);
        }
        for s in 0..self.ring.len() {
            put_planes(&self.ring[s].of(set), k, &mut w[2 + self.q.len() + self.m * s..][..self.m]);
        }
    }
}

fn put_planes(weight: &[u32; 8], k: usize, w: &mut [[u32; SIDE]]) {
    for c in 0..w.len() {
        w[c][k] = weight[c];
    }
}

/// The pieces in some words.
#[inline(always)]
fn cut(words: &[u64], x: &mut [u32; TILE]) {
    for i in 0..TILE / 2 {
        x[2 * i] = words[i] as u32 & 0x3ff_ffff;
        x[2 * i + 1] = (words[i] >> 32) as u32 & 0x3ff_ffff;
    }
}

/// Row k of all tiles takes the pieces of a set.
fn lay(words: &[u64], k: usize, x: &mut [Tile]) {
    for t in 0..BOTH / TILE {
        cut(&words[TILE / 2 * t..], &mut x[t][k]);
    }
}

/// The sums of a pass.
struct Sums {
    words: Zeroizing<Vec<u64>>,
    x: Zeroizing<Vec<Tile>>,
    w: Vec<[u32; SIDE]>,
    wide: Zeroizing<Vec<u64>>,
    narrow: Zeroizing<Vec<u32>>,
    large: Vec<u64>,
}

impl Sums {
    /// Reads the pieces and weights of the sets from number first on, up to SIDE of them.
    fn read(&mut self, pieces: &mut Pieces, over: &Weights, first: usize) {
        let left = pieces.sets().len() - first;
        self.w.fill([0; SIDE]);
        for k in 0..if left < SIDE { left } else { SIDE } {
            let set = pieces.sets()[first + k];
            pieces.read(first + k, &[(0, BOTH / 4)], &mut self.words);
            lay(&self.words, k, &mut self.x);
            over.put(set, k, &mut self.w);
        }
    }

    /// Adds all tiles. The lanes serve s_1 alone.
    fn add(&mut self) {
        let wide = self.wide.len() / BOTH;
        for t in 0..BOTH / TILE {
            let rows = if TILE * t < PLACES[0] { wide } else { 3 };
            add_rows(&mut self.wide, TILE * t, &self.x[t], &self.w[..rows]);
            add_planes(&mut self.narrow, TILE * t, &self.x[t], &self.w[wide..]);
        }
    }

    fn fold(&mut self) {
        fold_large(&mut self.wide, &mut self.large);
        fold_long(&mut self.wide[2 * BOTH..]);
    }
}

/// Adds a tile to the first rows, one for each column of weights.
fn add_rows(sums: &mut [u64], at: usize, x: &Tile, w: &[[u32; SIDE]]) {
    for v in 0..w.len() {
        add_wide(sums, BOTH * v + at, x, &w[v]);
    }
}

fn add_planes(sums: &mut [u32], at: usize, x: &Tile, w: &[[u32; SIDE]]) {
    for v in 0..w.len() {
        add_narrow(sums, BOTH * v + at, x, &w[v]);
    }
}

/// Moves the first two rows into the sums modulo P.
fn fold_large(wide: &mut [u64], sums: &mut [u64]) {
    for i in 0..BOTH {
        let both = ((wide[BOTH + i] as u128) << 25).wrapping_add(wide[i] as u128);
        sums[i] = large::add(sums[i], large::reduce(both));
        wide[i] = 0;
        wide[BOTH + i] = 0;
    }
}

fn fold_long(sums: &mut [u64]) {
    for i in 0..sums.len() {
        sums[i] = fq::reduce_word(sums[i]) as u64;
    }
}

fn residues(sums: &[u64]) -> Vec<u32> {
    let mut out = vec![0; sums.len()];
    for i in 0..out.len() {
        out[i] = sums[i] as u32;
    }
    out
}

fn planes(sums: &[u32]) -> Vec<u64> {
    let mut out = vec![0; sums.len()];
    for i in 0..out.len() {
        out[i] = sums[i] as u64;
    }
    out
}

/// The masks of the batch with this name. The caller wipes the stack.
pub fn draw(p: &Profile, keys: &Keys, rid: &Digest) -> Masks {
    let (mut pieces, over) = (Pieces::new(keys, &hash::digest("frazil/move", &[rid])), Weights::new(p, keys));
    let (wide, narrow, count) = (2 + over.q.len(), over.m * p.slots, pieces.sets().len());
    let mut sums = Sums {
        words: Zeroizing::new(vec![0; BOTH / 2]),
        x: Zeroizing::new(vec![[[0; TILE]; SIDE]; BOTH / TILE]),
        w: vec![[0; SIDE]; wide + narrow],
        wide: Zeroizing::new(vec![0; wide * BOTH]),
        narrow: Zeroizing::new(vec![0; narrow * BOTH]),
        large: vec![0; BOTH],
    };
    for first in 0..count.div_ceil(SIDE) {
        sums.read(&mut pieces, &over, SIDE * first);
        sums.add();
        if (SIDE * (first + 1)).is_multiple_of(SPAN) || SIDE * (first + 1) >= count {
            sums.fold();
        }
    }
    let mut out = Masks { large: core::mem::take(&mut sums.large), long: Vec::new(), ring: Vec::new() };
    for s in 0..over.q.len() {
        out.long.push(residues(&sums.wide[BOTH * (2 + s)..][..if s == 0 { BOTH } else { PLACES[0] }]));
    }
    for s in 0..p.slots {
        out.ring.push(planes(&sums.narrow[over.m * BOTH * s..][..over.m * BOTH]));
    }
    out
}

/// The integer from -4 on that is x modulo P.
fn unwrapped(x: u64) -> i64 {
    if x >= large::P - 4 { x as i64 - large::P as i64 } else { x as i64 }
}

/// The opened values less the points, modulo q.
fn take_long(points: &mut [u32], opened: &[u64]) {
    for i in 0..points.len() {
        points[i] = ring::sub(unwrapped(opened[i]).rem_euclid(Q as i64) as u32, points[i]);
    }
}

/// The same on planes. A public value lies in the first plane.
fn take_ring(planes: &mut [u64], opened: &[u64], bits: usize) {
    for i in 0..BOTH {
        planes[i] = planes[i].wrapping_sub(unwrapped(opened[i]) as u64);
    }
    for i in 0..planes.len() {
        planes[i] = planes[i].wrapping_neg();
    }
    lifts::cut(planes, bits);
}

impl Masks {
    /// Turns the points modulo q and 2^held into those of the key, from the opened sums of key and mask.
    pub fn take_from(&mut self, p: &Profile, opened: &[u64]) {
        for s in 0..self.long.len() {
            take_long(&mut self.long[s], opened);
        }
        for s in 0..self.ring.len() {
            take_ring(&mut self.ring[s], opened, p.held());
        }
    }
}
