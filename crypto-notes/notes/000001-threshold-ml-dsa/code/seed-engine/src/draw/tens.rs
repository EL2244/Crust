//! Residues modulo p from long streams. Four bytes hold three strings of ten bits. Sets with one weight are summed
//! first, so that most pieces cost an addition only.
use super::Held;
use super::Part;
use super::run_end;
use super::spread;
use crate::ext::Sink;
use crate::fp;
use crate::long::Kappa;
use crate::long::Reader;
use crate::long::Strings;
use crate::program::Region;
use zeroize::Zeroize;

/// The groups of four bytes that share a test for refused strings.
const RUN: usize = 32;
/// The most sets in one sum, which has 16 bits.
const SPAN: usize = if cfg!(test) { 2 } else { MOST_SPAN };
const MOST_SPAN: usize = 64;
const _: () = assert!(MOST_SPAN * 1023 < 1 << 16);

/// The sums of the first and second strings of each group in the halves of a number, and those of the third.
struct Sums {
    both: Vec<u32>,
    third: Vec<u32>,
    /// The refused strings of the last run, which are left out of the sums.
    refused: Vec<usize>,
}

impl Drop for Sums {
    fn drop(&mut self) {
        self.both.zeroize();
        self.third.zeroize();
    }
}

#[inline(always)]
fn group(bytes: &[u8], i: usize) -> u32 {
    let mut b = [0u8; 4];
    b.copy_from_slice(&bytes[4 * i..4 * i + 4]);
    u32::from_le_bytes(b)
}

/// One bit for each of RUN groups, set if its string with the number k is refused.
#[inline(always)]
fn refused(bytes: &[u8], k: usize) -> u32 {
    let mut marks = 0;
    for i in 0..RUN {
        let over = ((group(bytes, i) >> (10 * k)) & 1023).wrapping_add(3) << 21;
        marks |= (over as i32 >> 31) as u32 & (1 << i);
    }
    marks
}

impl Sums {
    /// Adds up to RUN groups from group at on, and gives 1 if a string is refused. Such a string plus 3 reaches bit 10.
    #[inline(always)]
    fn run(&mut self, at: usize, bytes: &[u8]) -> u32 {
        let (n, mut over) = (bytes.len() / 4, 0u32);
        let (a, b) = (&mut self.both[at..at + n], &mut self.third[at..at + n]);
        for i in 0..n {
            let x = group(bytes, i);
            let (both, third) = ((x & 1023) | ((x << 6) & (1023 << 16)), (x >> 20) & 1023);
            over |= both.wrapping_add(0x0003_0003) | third.wrapping_add(3);
            a[i] = a[i].wrapping_add(both);
            b[i] = b[i].wrapping_add(third);
        }
        ((over >> 10) | (over >> 26)) & 1
    }

    /// Adds x to the sum of string number at.
    fn add(&mut self, at: usize, x: u32) {
        let third = ((at % 3 / 2) as u32).wrapping_neg();
        self.both[at / 3] = self.both[at / 3].wrapping_add((x << (16 * (at % 3 % 2))) & !third);
        self.third[at / 3] = self.third[at / 3].wrapping_add(x & third);
    }

    /// Takes all refused strings of RUN groups out again.
    #[inline(never)]
    fn mend(&mut self, at: usize, bytes: &[u8]) {
        let (bytes, mut marks) = (&bytes[..4 * RUN], 0u128);
        for k in 0..3 {
            marks |= (refused(bytes, k) as u128) << (RUN * k);
        }
        marks = ct::open(marks);
        while marks != 0 {
            let (i, k) = (marks.trailing_zeros() as usize % RUN, marks.trailing_zeros() as usize / RUN);
            self.add(3 * (at + i) + k, ((group(bytes, i) >> (10 * k)) & 1023).wrapping_neg());
            self.refused.push(3 * (at + i) + k);
            marks &= marks - 1;
        }
    }

    /// Adds fewer than RUN groups, and mends them.
    #[inline(always)]
    fn tail(&mut self, at: usize, bytes: &[u8]) {
        if ct::open(self.run(at, bytes)) == 1 {
            let mut filled = [0; 4 * RUN];
            filled[..bytes.len()].copy_from_slice(bytes);
            self.mend(at, &filled);
        }
    }

    /// Adds up to 32 RUN groups, and mends them.
    #[inline(always)]
    fn runs(&mut self, at: usize, bytes: &[u8]) {
        let (whole, mut marks) = (bytes.len() / (4 * RUN), 0);
        for r in 0..whole {
            marks |= self.run(at + RUN * r, &bytes[4 * RUN * r..][..4 * RUN]) << r;
        }
        self.tail(at + RUN * whole, &bytes[4 * RUN * whole..]);
        marks = ct::open(marks);
        while marks != 0 {
            let r = marks.trailing_zeros() as usize;
            self.mend(at + RUN * r, &bytes[4 * RUN * r..]);
            marks &= marks - 1;
        }
    }
}

impl Sink for Sums {
    #[inline(always)]
    fn take(&mut self, at: usize, bytes: &[u8]) {
        let mut from = 0;
        while from < bytes.len() {
            let len = if bytes.len() - from < 128 * RUN { bytes.len() - from } else { 128 * RUN };
            self.runs(4 * at + from / 4, &bytes[from..from + len]);
            from += len;
        }
    }
}

impl Strings for Sums {
    const SHORT: bool = true;

    fn refused(&self) -> &[usize] {
        &self.refused
    }

    fn replace(&mut self, i: usize, x: u32) {
        self.add(self.refused[i], x);
    }
}

/// The held sets by rising weight.
fn sorted(held: &[Held]) -> Vec<Held> {
    let (mut next, mut out) = (vec![0; fp::MOD as usize + 1], held.to_vec());
    for i in 0..held.len() {
        next[held[i].short as usize + 1] += 1;
    }
    for x in 0..fp::MOD as usize {
        next[x + 1] += next[x];
    }
    for i in 0..held.len() {
        out[next[held[i].short as usize]] = held[i];
        next[held[i].short as usize] += 1;
    }
    out
}

/// Adds 16 bits of each number, from bit shift on, times a weight.
#[inline(always)]
fn add_half(to: &mut [u64], from: &[u32], shift: usize, weight: u32) {
    for i in 0..to.len() {
        to[i] = to[i].wrapping_add(((from[i] >> shift) & 0xffff).wrapping_mul(weight) as u64);
    }
}

/// Adds the sums times a weight to three planes of wide sums, from plane first on.
fn add(wide: &mut [u64], first: usize, sums: &Sums, count: usize, weight: u32) {
    let (room, both, third) = (sums.both.len(), &sums.both[..count], &sums.third[..count]);
    for k in 0..3 {
        add_half(
            &mut wide[(first + k) * room..][..count],
            if k < 2 { both } else { third },
            16 * (k % 2),
            weight,
        );
    }
}

/// Moves the sums into the wide sums.
fn flush(wide: &mut [u64], sums: &mut Sums, count: usize, weight: u32, own: bool) {
    add(wide, 0, sums, count, weight);
    if own {
        add(wide, 3, sums, count, 1);
    }
    sums.both.fill(0);
    sums.third.fill(0);
}

/// Whether the sum ends after set number i, where it holds count sets.
fn ends(held: &[Held], i: usize, count: usize) -> bool {
    count == SPAN || i + 1 == held.len() || held[i + 1].short != held[i].short
}

/// Adds the pieces of all sets in count blocks from block first on.
fn pour(
    reader: &mut Reader,
    streams: &[Kappa],
    held: &[Held],
    (first, count, own): (usize, usize, bool),
    sums: &mut Sums,
    wide: &mut [u64],
) {
    let mut sets = 0;
    for i in 0..held.len() {
        sums.refused.clear();
        reader.pour_strings(&streams[held[i].at], first, count, sums);
        sets += 1;
        if ends(held, i, sets) {
            flush(wide, sums, 4 * count, held[i].short, own);
            sets = 0;
        }
    }
}

/// Writes the residues of a plane of wide sums to every third place.
fn thirds(run: &mut [u32], first: usize, wide: &[u64]) {
    for i in 0..wide.len() {
        run[first + 3 * i] = fp::reduce_word(wide[i]);
    }
}

/// Fills the parts of a region. A wide sum stays under 2^22 times 2^20.
pub(super) fn strings(
    reader: &mut Reader,
    streams: &[Kappa],
    region: &Region,
    held: &[Held],
    own: bool,
    parts: &mut [Part<u32>],
) {
    let (blocks, chunk, held) = (region.len.div_ceil(12), reader.chunk(true), sorted(held));
    let room = 4 * if blocks < chunk { blocks } else { chunk };
    let mut sums = Sums { both: vec![0; room], third: vec![0; room], refused: Vec::new() };
    let planes = 3 + 3 * own as usize;
    let (mut wide, mut run) = (vec![0u64; planes * room], vec![0u32; planes * room]);
    let (mut from, mut next) = (0, 0);
    while from < blocks {
        let to = run_end(chunk, region, from, blocks);
        pour(reader, streams, &held, (region.start + from, to - from, own), &mut sums, &mut wide);
        for k in 0..planes {
            thirds(&mut run, 3 * (k / 3 * room) + k % 3, &wide[k * room..][..4 * (to - from)]);
        }
        wide.fill(0);
        next = spread(parts, next, &run, (1, 3 * room), 12 * from, 12 * (to - from));
        from = to;
    }
    wide.zeroize();
    run.zeroize();
}
