//! The jagged layout of the committed table, and linear claims on it (F.1).
//!
//! A block holds 64 rows h of 32 lanes, and a lane holds one 64-bit word for each of the eight slots of a group.
//! An instance is n = 8h + (slot mod 8), and a position in the cube of the claims is 64 * lane + bit.
use crate::field::K;

pub const CALLS: usize = 128; // hash calls of one slot in a tile
pub const WORDS: usize = 2048; // auxiliary words of one slot in a quarter
pub const CUBE: usize = 2048;

/// c[l] tiles and h[l] auxiliary quarters for a group of lane l.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Layout {
    pub g: usize,
    pub a: [usize; 2],
    pub c: [usize; 2],
    pub h: [usize; 2],
}
impl Layout {
    pub fn tiles(&self) -> usize {
        self.c[0] * self.a[0] + self.c[1] * self.a[1]
    }
    pub fn units(&self) -> usize {
        4 * self.tiles() + self.h[0] * self.a[0] + self.h[1] * self.a[1]
    }
    pub fn blocks(&self) -> usize {
        self.units() << self.g
    }
    /// The table has room for 2^(ln + 1) blocks, in 16 chunks.
    pub fn ln(&self) -> usize {
        (8..).find(|n| self.blocks() <= 2 << n).unwrap()
    }
    /// Chunks in use.
    pub fn chunks(&self) -> usize {
        self.blocks().div_ceil(1 << (self.ln() - 3))
    }
    /// The index E of the layers has nh + 4 bits.
    pub fn nh(&self) -> usize {
        (self.g.max(1)..).find(|n| self.tiles() << self.g <= 16 << n).unwrap()
    }
    /// The number Eu of tile t.
    pub fn tile(&self, lane: usize, ah: usize, t: usize) -> usize {
        lane * self.c[0] * self.a[0] + ah * self.c[lane] + t
    }
    /// The number U of quarter s of tile t.
    pub fn quarter(&self, lane: usize, ah: usize, t: usize, s: usize) -> usize {
        4 * self.tile(lane, ah, t) + s
    }
    /// The number U of auxiliary quarter q.
    pub fn auxiliary(&self, lane: usize, ah: usize, q: usize) -> usize {
        4 * self.tiles() + lane * self.h[0] * self.a[0] + ah * self.h[lane] + q
    }
}

/// Call q of a slot lies in tile q / 128, row (q / 2) mod 64, and half q mod 2 of each word.
/// Its 32-bit words are numbered 0..8 (chaining value), 8..24 (message) and 24..40 (final state).
/// Returns the quarter (0 or 1) and the position in the cube of bit b of word i.
pub fn call_bit(half: usize, i: usize, b: usize) -> (usize, usize) {
    let plane = b & 3;
    ((plane % 3 == 0) as usize, 64 * (i / 4 + 10 * (plane > 1) as usize) + 32 * half + (b & 28) + i % 4)
}

/// Weights on the 512 instances of a block.
#[derive(Clone)]
pub enum Inner {
    /// eq of nine coordinates, the first on the low bit of n
    Eq(Vec<K>),
    /// nu[n mod 4] times entry n / 4
    Packed(Vec<K>),
}
/// Weights on the numbers U.
#[derive(Clone)]
pub enum Top {
    /// a weight for each tile, times eq of two coordinates on the quarter (the first on its top bit)
    Tiles(Vec<K>, [K; 2]),
    List(Vec<(usize, K)>),
}
/// The weight inner[n] eq(low, al) top[U] on instances and blocks. low has its first coordinate on the top bit of al.
#[derive(Clone)]
pub struct Weight {
    pub low: Vec<K>,
    pub inner: Inner,
    pub top: Top,
}
/// The inner product of u with the fold of the table under w, both on the cube.
#[derive(Clone)]
pub struct Term {
    pub u: Vec<K>,
    pub w: Weight,
}
/// A claim v for the sum of its terms.
#[derive(Clone, Default)]
pub struct Pending {
    pub v: K,
    pub terms: Vec<Term>,
}
