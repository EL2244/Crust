//! Sums of numbers times weights in the Galois ring. A kernel reads the numbers of GROUP seeds, so that its sums stay in
//! registers over the group. Sums lie in blocks: for each block of lanes, the lanes of each coordinate in turn.
use crate::gr::Element;
use core::hint::black_box;
use zeroize::DefaultIsZeroes;

/// The seeds of a group.
pub const GROUP: usize = 8;
/// The lanes of a block are a divisor of this number.
pub const BLOCK: usize = 64;

/// Numbers with arithmetic modulo their size.
pub trait Number: DefaultIsZeroes {
    fn cut(x: u64) -> Self;
    fn wide(self) -> u64;
    fn times_plus(self, w: Self, sum: Self) -> Self;
}

impl Number for u16 {
    #[inline(always)]
    fn cut(x: u64) -> u16 {
        x as u16
    }

    #[inline(always)]
    fn wide(self) -> u64 {
        self as u64
    }

    #[inline(always)]
    fn times_plus(self, w: u16, sum: u16) -> u16 {
        sum.wrapping_add(self.wrapping_mul(w))
    }
}

impl Number for u32 {
    #[inline(always)]
    fn cut(x: u64) -> u32 {
        x as u32
    }

    #[inline(always)]
    fn wide(self) -> u64 {
        self as u64
    }

    #[inline(always)]
    fn times_plus(self, w: u32, sum: u32) -> u32 {
        sum.wrapping_add(self.wrapping_mul(w))
    }
}

impl Number for u64 {
    #[inline(always)]
    fn cut(x: u64) -> u64 {
        x
    }

    #[inline(always)]
    fn wide(self) -> u64 {
        self
    }

    #[inline(always)]
    fn times_plus(self, w: u64, sum: u64) -> u64 {
        sum.wrapping_add(self.wrapping_mul(w))
    }
}

/// Each coordinate of each weight, in all W lanes.
#[inline(always)]
fn spread<T: Number, const M: usize, const W: usize>(w: &[Element; GROUP]) -> [[[T; W]; M]; GROUP] {
    let mut out = [[[T::default(); W]; M]; GROUP];
    for g in 0..GROUP {
        for c in 0..M {
            out[g][c] = [T::cut(w[g][c]); W];
        }
    }
    out
}

/// Adds x times w, lane by lane.
#[inline(always)]
fn add_lanes<T: Number, const W: usize>(held: &mut [T; W], x: &[T; W], w: &[T; W]) {
    for i in 0..W {
        held[i] = x[i].times_plus(w[i], held[i]);
    }
}

/// Adds x times each coordinate of a weight.
#[inline(always)]
fn add_seed<T: Number, const M: usize, const W: usize>(held: &mut [[T; W]; M], x: &[T; W], w: &[[T; W]; M]) {
    for c in 0..M {
        add_lanes(&mut held[c], x, &w[c]);
    }
}

/// Adds one block of each seed to the sums of the block. The block of seed g is all[g step].
#[inline(always)]
fn add_block<T: Number, const M: usize, const W: usize>(
    sums: &mut [T],
    all: &[[T; W]],
    step: usize,
    w: &[[[T; W]; M]; GROUP],
) {
    let mut held = [[T::default(); W]; M];
    for c in 0..M {
        held[c].copy_from_slice(&sums[W * c..W * (c + 1)]);
    }
    for g in 0..GROUP {
        let from = all[g * step];
        add_seed(&mut held, &from, &w[g]);
    }
    for c in 0..M {
        sums[W * c..W * (c + 1)].copy_from_slice(&held[c]);
    }
}

/// The same for the first blocks of all seeds.
#[inline(always)]
fn add_blocks<T: Number, const M: usize, const W: usize>(
    sums: &mut [T],
    all: &[[T; W]],
    step: usize,
    w: &[[[T; W]; M]; GROUP],
    blocks: usize,
) {
    for b in 0..blocks {
        add_block(&mut sums[M * W * b..M * W * (b + 1)], &all[b..], step, w);
    }
}

/// Adds the numbers x[g room + i] times w[g] to the sums, for i under count, in blocks of W lanes. W divides room.
#[inline(never)]
pub fn narrow<T: Number, const M: usize, const W: usize>(
    sums: &mut [T],
    x: &[T],
    room: usize,
    w: &[Element; GROUP],
    count: usize,
) {
    add_blocks(sums, x.as_chunks::<W>().0, room / W, &spread::<T, M, W>(w), count.div_ceil(W));
}

/// The lanes of a block of wide sums.
pub const SIDE: usize = 16;

/// A block of numbers modulo 2^48, with their bits 0 to 15 and their bits 32 to 47 apart. Those of lane l stand at
/// 4 (l mod 4) + l / 4.
#[derive(Clone, Copy, Default)]
#[repr(align(64))]
pub struct Cell {
    all: [u64; SIDE],
    high: [u16; SIDE],
    low: [u16; SIDE],
}

impl DefaultIsZeroes for Cell {}

/// A block of sums: the products of the low halves, and the parts of weight 2^32.
#[derive(Clone, Copy, Default)]
#[repr(align(32))]
pub struct Total {
    all: [u64; SIDE],
    high: [u16; SIDE],
}

impl DefaultIsZeroes for Total {}

impl Total {
    /// The sum of a lane.
    pub fn lane(&self, l: usize) -> u64 {
        self.all[l].wrapping_add((self.high[4 * (l % 4) + l / 4] as u64) << 32)
    }

    #[inline(always)]
    fn add(&mut self, x: &Cell, w: &Factor) {
        add_halves(&mut self.all, &x.all, &w.half);
        add_cross(&mut self.high, x, w);
    }
}

/// Adds the products of the low halves.
#[inline(always)]
fn add_halves(sums: &mut [u64; SIDE], x: &[u64; SIDE], half: &[u64; 4]) {
    for i in 0..SIDE {
        let product = (x[i] as u32 as u64).wrapping_mul(half[i % 4] as u32 as u64);
        sums[i] = sums[i].wrapping_add(product);
    }
}

/// Adds the parts of weight 2^32.
#[inline(always)]
fn add_cross(sums: &mut [u16; SIDE], x: &Cell, w: &Factor) {
    for i in 0..SIDE {
        let both = x.low[i].wrapping_mul(w.high[i]).wrapping_add(x.high[i].wrapping_mul(w.low[i]));
        sums[i] = sums[i].wrapping_add(both);
    }
}

/// A coordinate of a weight, spread over the lanes.
#[derive(Clone, Copy, Default)]
#[repr(align(32))]
struct Factor {
    half: [u64; 4],
    high: [u16; SIDE],
    low: [u16; SIDE],
}

/// The bytes of four words, read two at a time.
#[inline(always)]
fn quarters(w: &[u64; 4]) -> [u16; SIDE] {
    let (mut bytes, mut out) = ([0u8; 32], [0u16; SIDE]);
    for i in 0..4 {
        bytes[8 * i..8 * i + 8].copy_from_slice(&w[i].to_le_bytes());
    }
    for i in 0..SIDE {
        out[i] = u16::from_le_bytes([bytes[2 * i], bytes[2 * i + 1]]);
    }
    out
}

/// The cell of a block of numbers.
#[inline(always)]
fn cell(x: &[u64; SIDE]) -> Cell {
    let (mut low, mut high) = ([0u64; 4], [0u64; 4]);
    for k in 0..4 {
        for i in 0..4 {
            low[i] |= (x[4 * k + i] & 0xffff) << (16 * k);
            high[i] |= ((x[4 * k + i] >> 32) & 0xffff) << (16 * k);
        }
    }
    Cell { all: *x, high: quarters(&high), low: quarters(&low) }
}

/// Writes the first blocks of seed g into the cells.
#[inline(always)]
fn split_blocks(cells: &mut [[Cell; GROUP]], g: usize, x: &[[u64; SIDE]], blocks: usize) {
    for b in 0..blocks {
        cells[b][g] = cell(&x[b]);
    }
}

/// Writes the numbers of seed g into the cells.
pub fn split(cells: &mut [[Cell; GROUP]], g: usize, x: &[u64], count: usize) {
    split_blocks(cells, g, x.as_chunks::<SIDE>().0, count.div_ceil(SIDE));
}

/// Each coordinate of each weight, spread over the lanes.
#[inline(always)]
fn factors<const M: usize>(w: &[Element; GROUP]) -> [[Factor; GROUP]; M] {
    let mut out = [[Factor::default(); GROUP]; M];
    for g in 0..GROUP {
        for c in 0..M {
            let v = w[g][c];
            out[c][g] = Factor { half: [v; 4], high: [(v >> 32) as u16; SIDE], low: [v as u16; SIDE] };
        }
    }
    out
}

/// Adds two blocks of each seed to the sums of coordinate c. A counter that passes black_box keeps the compiler working
/// on the lanes side by side, and not on the seeds.
#[inline(always)]
fn add_pair<const M: usize>(to: &mut [Total], from: &[[Cell; GROUP]; 2], w: &[Factor; GROUP], c: usize) {
    let (mut first, mut second) = (to[c], to[M + c]);
    for step in 0..GROUP {
        let g = black_box(step) % GROUP;
        first.add(&from[0][g], &w[g]);
        second.add(&from[1][g], &w[g]);
    }
    (to[c], to[M + c]) = (first, second);
}

/// The same for all coordinates.
#[inline(always)]
fn add_pairs<const M: usize>(to: &mut [Total], from: &[[Cell; GROUP]; 2], w: &[[Factor; GROUP]; M]) {
    for c in 0..M {
        add_pair::<M>(to, from, &w[c], c);
    }
}

/// The same for the first pairs of blocks.
#[inline(always)]
fn add_wide<const M: usize>(
    sums: &mut [Total],
    x: &[[[Cell; GROUP]; 2]],
    w: &[[Factor; GROUP]; M],
    pairs: usize,
) {
    for b in 0..pairs {
        add_pairs(&mut sums[2 * M * b..2 * M * (b + 1)], &x[b], w);
    }
}

/// The same as narrow for numbers of eight bytes.
#[inline(never)]
pub fn wide<const M: usize>(sums: &mut [Total], x: &[[Cell; GROUP]], w: &[Element; GROUP], count: usize) {
    add_wide(sums, x.as_chunks::<2>().0, &factors::<M>(w), count.div_ceil(2 * SIDE));
}
