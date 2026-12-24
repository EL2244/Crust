//! The sampler on 64 random strings at once. Bit i of each word belongs to string i, and four lanes run side by side,
//! so no branch or address depends on the strings.
use crate::Block;
use crate::Poly;
use crate::width::ENTRY_BITS;
use crate::width::Width;
use core::hint::black_box;
use zeroize::Zeroize;

/// One bit of 64 strings, for four lanes.
type Four = [u64; 4];
/// A number of 24 bits, low bit first.
type Number = [Four; 24];
const ZERO: Four = [0; 4];
const ONES: Four = [u64::MAX; 4];
/// The most bits of a string: seven blocks.
pub(crate) const PLANES: usize = 7616;
type Planes = [u64; PLANES];
/// The bytes of stack that a draw overwrites when it ends. Its frames hold a copy of the empty Work and 8 KiB more.
/// At the optimization levels 0 and z, and at s with such settings as one codegen unit, fat LTO or lto = "off", they hold more than 128 KiB, and only debug assertions raise the depth.
#[cfg(not(lean))]
const STACK: usize = if cfg!(debug_assertions) { 256 * 1024 } else { 128 * 1024 };

/// The working memory of one call, which holds secrets and is wiped when it is dropped.
#[repr(C, align(64))]
struct Work {
    /// Bit i of planes[p] is bit p of string i.
    planes: Planes,
    /// cells[c] says whether the index is c.
    cells: [Four; 256],
    /// sets[k][s] says whether the index is 4 k + c for a bit c of s.
    sets: [[Four; 16]; 64],
    /// The bits of the entry at the index.
    entry: [Four; ENTRY_BITS],
    ties: Ties,
    /// Fills the memory up to its alignment, so that no padding carries bytes of the stack to the heap.
    fill: [u64; 5],
}
#[cfg(test)]
const _: () = assert!(size_of::<Work>() == 8 * (PLANES + 4 * (256 + 1024 + ENTRY_BITS) + 8));

impl Drop for Work {
    fn drop(&mut self) {
        self.planes.zeroize();
        self.cells.zeroize();
        self.sets.zeroize();
        self.entry.zeroize();
        self.ties.low.zeroize();
        self.ties.high.zeroize();
        self.ties.four.zeroize();
        self.fill.zeroize();
    }
}

/// The number of ties of each string so far: its two low bits, and whether it has reached four.
struct Ties {
    low: u64,
    high: u64,
    four: u64,
}

#[inline(always)]
fn xor(a: Four, b: Four) -> Four {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
}
#[inline(always)]
fn and(a: Four, b: Four) -> Four {
    [a[0] & b[0], a[1] & b[1], a[2] & b[2], a[3] & b[3]]
}
#[inline(always)]
fn or(a: Four, b: Four) -> Four {
    [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]]
}
#[inline(always)]
fn not(a: Four) -> Four {
    [!a[0], !a[1], !a[2], !a[3]]
}
/// The planes p, p + step, p + 2 step and p + 3 step.
#[inline(always)]
fn read(planes: &Planes, p: usize, step: usize) -> Four {
    [planes[p], planes[p + step], planes[p + 2 * step], planes[p + 3 * step]]
}

/// Exchanges bit j of the row's number with bit j of the column's, where j is a power of two and mask has the columns
/// whose bit j is clear.
#[inline(always)]
fn exchange(a: &mut [u64; 64], j: usize, mask: u64) {
    for q in 0..32 {
        // The row number q among those whose bit j is clear.
        let k = q + q / j * j;
        let t = ((a[k] >> j) ^ a[k + j]) & mask;
        a[k] ^= t << j;
        a[k + j] ^= t;
    }
}

/// Bit j of a[i] becomes bit i of a[j].
fn transpose(a: &mut [u64; 64]) {
    exchange(a, 32, 0x0000_0000_ffff_ffff);
    exchange(a, 16, 0x0000_ffff_0000_ffff);
    exchange(a, 8, 0x00ff_00ff_00ff_00ff);
    exchange(a, 4, 0x0f0f_0f0f_0f0f_0f0f);
    exchange(a, 2, 0x3333_3333_3333_3333);
    exchange(a, 1, 0x5555_5555_5555_5555);
}

/// The eight bytes from place at on, low byte first.
#[inline(always)]
fn word(b: &Block, at: usize) -> u64 {
    u64::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3], b[at + 4], b[at + 5], b[at + 6], b[at + 7]])
}

/// Reads word k of each string. String i is the per blocks from block per i on, of 17 words each.
fn words(blocks: &[Block], per: usize, k: usize, a: &mut [u64; 64]) {
    let (block, at) = (k / 17, 8 * (k % 17));
    for i in 0..64 {
        a[i] = word(&blocks[per * i + block], at);
    }
}

fn put(a: &[u64; 64], k: usize, planes: &mut Planes) {
    for j in 0..64 {
        planes[64 * k + j] = a[j];
    }
}

fn lay(blocks: &[Block], per: usize, planes: &mut Planes) {
    let mut a = [0u64; 64];
    for k in 0..17 * per {
        words(blocks, per, k, &mut a);
        transpose(&mut a);
        put(&a, k, planes);
    }
    a.zeroize();
}

/// Splits the first n cells by one more bit x of the index.
#[inline(always)]
fn split(cells: &mut [Four; 256], n: usize, x: Four) {
    for c in 0..n {
        cells[c + n] = and(cells[c], x);
        cells[c] = and(cells[c], not(x));
    }
}

fn find(planes: &Planes, lanes: usize, g: usize, cells: &mut [Four; 256]) {
    cells[0] = ONES;
    let mut n = 1;
    for t in 0..8 {
        split(cells, n, read(planes, lanes * t + g, 1));
        n *= 2;
    }
}

/// The unions of a, b, c and d, by the bits of the place.
#[inline(always)]
fn unions(a: Four, b: Four, c: Four, d: Four) -> [Four; 16] {
    let (ab, cd) = (or(a, b), or(c, d));
    [
        ZERO,
        a,
        b,
        ab,
        c,
        or(a, c),
        or(b, c),
        or(ab, c),
        d,
        or(a, d),
        or(b, d),
        or(ab, d),
        cd,
        or(a, cd),
        or(b, cd),
        or(ab, cd),
    ]
}

fn join(cells: &[Four; 256], sets: &mut [[Four; 16]; 64]) {
    for k in 0..64 {
        sets[k] = unions(cells[4 * k], cells[4 * k + 1], cells[4 * k + 2], cells[4 * k + 3]);
    }
}

/// The part of pick that reads the eight places from from on.
#[inline(always)]
fn pick_eight(sets: &[[Four; 16]; 64], row: &[u8; 64], from: usize) -> Four {
    let (sets, row) = (&sets[from..from + 8], &row[from..from + 8]);
    let mut x = ZERO;
    for k in 0..8 {
        x = xor(x, sets[k][usize::from(row[k] % 16)]);
    }
    x
}

/// One bit of the entry at the index. The places that it reads follow from the public table alone. black_box keeps the
/// compiler from reading the eight parts side by side, which is slower.
#[inline(always)]
fn pick(sets: &[[Four; 16]; 64], row: &[u8; 64]) -> Four {
    let mut x = ZERO;
    for q in 0..8 {
        x = xor(x, pick_eight(sets, row, 8 * (black_box(q) % 8)));
    }
    x
}

fn look_up(sets: &[[Four; 16]; 64], w: &Width, entry: &mut [Four; ENTRY_BITS]) {
    for b in 0..ENTRY_BITS {
        entry[b] = pick(sets, &w.pattern[b]);
    }
}

/// Whether u < v on one more bit, given whether it held on the bits below.
#[inline(always)]
fn borrow(u: Four, v: Four, below: Four) -> Four {
    or(and(not(u), v), and(not(xor(u, v)), below))
}

/// Whether lo is below the low 60 bits of the threshold. With L lanes, lo of lane x is the shared word at bit
/// 45L, XOR two pools: L + 59 bits at 45L + 60, read from offset x, and 2L + 58 bits at 46L + 119, read from 2x.
fn compare_low(planes: &Planes, lanes: usize, g: usize, entry: &[Four; ENTRY_BITS]) -> Four {
    let mut below = ZERO;
    for t in 0..60 {
        let pools =
            xor(read(planes, 45 * lanes + 60 + g + t, 1), read(planes, 46 * lanes + 119 + 2 * g + t, 2));
        below = borrow(xor(read(planes, 45 * lanes + t, 0), pools), entry[t], below);
    }
    below
}

/// Whether hi 2^60 + lo is below the threshold, and whether hi ties with its high 36 bits.
fn compare_high(
    planes: &Planes,
    lanes: usize,
    g: usize,
    entry: &[Four; ENTRY_BITS],
    mut below: Four,
) -> (Four, Four) {
    let mut tie = ONES;
    for t in 0..36 {
        let u = read(planes, lanes * (9 + t) + g, 1);
        below = borrow(u, entry[60 + t], below);
        tie = and(tie, not(xor(u, entry[60 + t])));
    }
    (below, tie)
}

impl Ties {
    #[inline(always)]
    fn count(&mut self, tie: u64) {
        let carry = self.low & tie;
        self.low ^= tie;
        self.four |= self.high & carry;
        self.high ^= carry;
    }
}

/// y += x, mod 2^24.
fn add(y: &mut Number, x: &Number) {
    let mut carry = ZERO;
    for b in 0..24 {
        let (p, q) = (y[b], x[b]);
        let s = xor(p, q);
        y[b] = xor(s, carry);
        carry = or(and(p, q), and(s, carry));
    }
}

/// Writes mag 2^j over zeros, with each bit from j on flipped where the sign is set.
fn magnitude(
    planes: &Planes,
    lanes: usize,
    g: usize,
    entry: &[Four; ENTRY_BITS],
    below: Four,
    sign: Four,
    j: usize,
    y: &mut Number,
) {
    for b in 0..8 {
        let index = read(planes, lanes * b + g, 1);
        let mag = xor(index, and(not(below), xor(index, entry[96 + b])));
        y[j + b] = xor(mag, sign);
    }
    for b in j + 8..24 {
        y[b] = sign;
    }
}

/// Adds the bit x to a count of four bits.
#[inline(always)]
fn bump(n: [Four; 4], x: Four) -> [Four; 4] {
    let c1 = and(n[0], x);
    let c2 = and(n[1], c1);
    let c3 = and(n[2], c2);
    [xor(n[0], x), xor(n[1], c1), xor(n[2], c2), xor(n[3], c3)]
}

/// The number of set bits among the m planes p, p + step and so on, for m below 16.
fn ones(planes: &Planes, p: usize, step: usize, m: usize) -> [Four; 4] {
    let mut n = [ZERO; 4];
    for r in 0..m {
        n = bump(n, read(planes, p + step * r, 1));
    }
    n
}

/// Adds 2^l ones_l to y for each level l, whose bits lie from plane p on, step apart.
fn climb(planes: &Planes, w: &Width, mut p: usize, step: usize, y: &mut Number) {
    for l in 0..w.levels {
        let m = usize::from(w.ladder[l]);
        let mut n = ones(planes, p, step, m);
        let mut x = [ZERO; 24];
        x[l] = n[0];
        x[l + 1] = n[1];
        x[l + 2] = n[2];
        x[l + 3] = n[3];
        add(y, &x);
        n.zeroize();
        x.zeroize();
        p += step * m;
    }
}

/// The public number v in every string and lane.
fn constant(v: u32) -> Number {
    let mut x = [ZERO; 24];
    for b in 0..24 {
        if (v >> b) & 1 == 1 {
            x[b] = ONES;
        }
    }
    x
}

fn column(y: &Number, l: usize, a: &mut [u64; 64]) {
    for b in 0..24 {
        a[b] = y[b][l];
    }
    for b in 24..64 {
        a[b] = 0;
    }
}

fn store(a: &[u64; 64], l: usize, out: &mut Poly) {
    for i in 0..64 {
        out[64 * l + i] = (a[i] as i32).wrapping_sub(1 << 23);
    }
}

/// Writes y less 2^23: lane l of string i is coefficient 64 l + i.
fn write(y: &Number, out: &mut Poly) {
    let mut a = [0u64; 64];
    for l in 0..4 {
        column(y, l, &mut a);
        transpose(&mut a);
        store(&a, l, out);
    }
    a.zeroize();
}

/// The values of the lanes g to g + 3, whose ladder bits lie from plane p on, step apart.
fn four_lanes(work: &mut Work, w: &Width, lanes: usize, g: usize, p: usize, step: usize, out: &mut Poly) {
    find(&work.planes, lanes, g, &mut work.cells);
    join(&work.cells, &mut work.sets);
    look_up(&work.sets, w, &mut work.entry);
    let low = compare_low(&work.planes, lanes, g, &work.entry);
    let (below, tie) = compare_high(&work.planes, lanes, g, &work.entry, low);
    work.ties.count(tie[0]);
    work.ties.count(tie[1]);
    work.ties.count(tie[2]);
    work.ties.count(tie[3]);
    let sign = read(&work.planes, 8 * lanes + g, 1);
    let mut y = [ZERO; 24];
    magnitude(&work.planes, lanes, g, &work.entry, below, sign, w.levels, &mut y);
    // Flipping the bits and adding 2^j negates mag 2^j.
    let mut x = [ZERO; 24];
    x[w.levels] = sign;
    climb(&work.planes, w, p, step, &mut x);
    add(&mut y, &x);
    add(&mut y, &constant(w.offset));
    write(&y, out);
    y.zeroize();
    x.zeroize();
}

/// The polynomials of one part, whose lanes start at g and whose ladder bits start at plane p.
fn part(work: &mut Work, w: &Width, lanes: usize, g: usize, p: usize, out: &mut [Poly]) {
    let step = 4 * out.len();
    for k in 0..out.len() {
        four_lanes(work, w, lanes, g + 4 * k, p + 4 * k, step, &mut out[k]);
    }
}

/// Writes both parts from the blocks of 64 strings, and says whether the draw failed.
pub(crate) fn sample(w1: &Width, w2: &Width, blocks: &[Block], one: &mut [Poly], two: &mut [Poly]) -> bool {
    ct::wiped!(STACK, {
        let lanes = 4 * (one.len() + two.len());
        let first = 48 * lanes + 177;
        let mut work = Box::new(Work {
            planes: [0; PLANES],
            cells: [ZERO; 256],
            sets: [[ZERO; 16]; 64],
            entry: [ZERO; ENTRY_BITS],
            ties: Ties { low: 0, high: 0, four: 0 },
            fill: [0; 5],
        });
        lay(blocks, lanes / 8, &mut work.planes);
        part(&mut work, w1, lanes, 0, first, one);
        part(&mut work, w2, lanes, 4 * one.len(), first + 4 * one.len() * w1.bits, two);
        work.ties.four != 0
    })
}

/// Writes one part from words that are already bit planes, and says whether the draw failed.
pub(crate) fn sample_planes(w: &Width, words: &[u64], out: &mut [Poly]) -> bool {
    ct::wiped!(STACK, {
        let lanes = 4 * out.len();
        let mut work = Box::new(Work {
            planes: [0; PLANES],
            cells: [ZERO; 256],
            sets: [[ZERO; 16]; 64],
            entry: [ZERO; ENTRY_BITS],
            ties: Ties { low: 0, high: 0, four: 0 },
            fill: [0; 5],
        });
        for p in 0..words.len() {
            work.planes[p] = words[p];
        }
        part(&mut work, w, lanes, 0, 48 * lanes + 177, out);
        work.ties.four != 0
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Sets bit p of string 0 to the value v.
    fn set(blocks: &mut [Block], p: usize, v: bool) {
        let (word, bit) = (p / 64, p % 64);
        let byte = &mut blocks[word / 17][8 * (word % 17) + bit / 8];
        *byte = (*byte & !(1 << (bit % 8))) | (u8::from(v) << (bit % 8));
    }

    /// Blocks of ones, in which no lane ties, but for lanes 0 to ties - 1 of string 0, whose index is 0 and whose high
    /// bits equal the high 36 bits of the threshold of size 0, so that each of them ties.
    fn tied(w: &Width, ties: usize) -> Vec<Block> {
        let (lanes, mut blocks) = (44, vec![[0xffu8; 136]; 320]);
        for g in 0..ties {
            for t in 0..8 {
                set(&mut blocks, lanes * t + g, false);
            }
            for t in 0..36 {
                set(&mut blocks, lanes * (9 + t) + g, (w.pattern[60 + t][0] & 1) == 1);
            }
        }
        blocks
    }

    #[test]
    fn three_ties_in_a_string_pass_and_four_fail() {
        let (one, two) = (Width::new(4096, 1), Width::new(1024, 1));
        let (mut a, mut b) = (vec![[0; 256]; 5], vec![[0; 256]; 6]);
        assert!(!sample(&one, &two, &tied(&one, 0), &mut a, &mut b));
        assert!(!sample(&one, &two, &tied(&one, 3), &mut a, &mut b));
        assert!(sample(&one, &two, &tied(&one, 4), &mut a, &mut b));
    }
}
