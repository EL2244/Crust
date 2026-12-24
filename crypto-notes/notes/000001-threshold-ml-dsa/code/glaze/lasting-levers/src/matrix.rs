//! The matrix G of the early test, and its test K2. The matrix is public.
use crate::class::Class;
use crate::zq::Zq;
use glaze::fixed::isqrt;
use mldsa::keccak::Xof;
use moulin_core::hash::{Four, Stream, shake};
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;

#[path = "../../lasting/src/matrix/sizes.rs"]
mod sizes;
pub use sizes::SIZES;

/// The bits by which the certificate scales the matrix, and what it takes off the diagonal before it factors.
const SCALE: u32 = 40;
const ROOM: i128 = 1 << 45;
/// No entry of a factor of such a matrix is larger.
const LARGEST: i128 = 1 << 38;
/// The top bits of a word that pick the first size to try.
const INDEX: u32 = 11;
/// Columns over which a sum of products of two entries fits 31 bits.
const RUN: usize = 2_048;

/// The rows of a class, each of n values of the Gaussian of deviation 128.
pub struct Matrix {
    class: Class,
    rows: usize,
    n: usize,
    g: Vec<i16>,
}

/// For each value of the top bits, the size of the least word with these bits.
fn starts() -> Vec<u16> {
    let (mut out, mut size) = (Vec::with_capacity(1 << INDEX), 0);
    for top in 0..1u32 << INDEX {
        while size < SIZES.len() - 1 && SIZES[size] <= top << (31 - INDEX) {
            size += 1;
        }
        out.push(size as u16);
    }
    out
}

/// The value of a word, or None past the table.
fn value(word: u32, starts: &[u16]) -> Option<i16> {
    let high = word >> 1;
    if high >= SIZES[SIZES.len() - 1] {
        return None;
    }
    let mut size = starts[(high >> (31 - INDEX)) as usize] as usize;
    while SIZES[size] <= high {
        size += 1;
    }
    Some(if word & 1 == 1 { -(size as i16) } else { size as i16 })
}

/// For tests: the value of one word.
#[cfg(feature = "lab")]
pub fn value_of(word: u32) -> Option<i16> {
    value(word, &starts())
}

/// The inner product of two rows.
fn inner(a: &[i16], b: &[i16]) -> i128 {
    let mut out = 0;
    for run in 0..a.len().div_ceil(RUN) {
        let (from, mut sum) = (RUN * run, 0i32);
        let to = if a.len() - from < RUN { a.len() } else { from + RUN };
        let (a, b) = (&a[from..to], &b[from..to]);
        for i in 0..a.len() {
            sum = sum.wrapping_add((a[i] as i32).wrapping_mul(b[i] as i32));
        }
        out += sum as i128;
    }
    out
}

/// The sum over k below count of l(i, k) l(j, k).
fn product(l: &[i128], rows: usize, i: usize, j: usize, count: usize) -> i128 {
    let mut out = 0;
    for k in 0..count {
        out += l[rows * i + k] * l[rows * j + k];
    }
    out
}

/// Writes column j of the factor. It stops, and gives false, if the pivot or a size fails.
fn column(a: &[i128], l: &mut [i128], rows: usize, j: usize) -> bool {
    let pivot = a[rows * j + j] - ROOM - product(l, rows, j, j, j);
    if pivot <= 0 {
        return false;
    }
    let root = isqrt(pivot as u128) as i128;
    l[rows * j + j] = root;
    let (mut i, mut fits) = (j + 1, true);
    while fits && i < rows {
        let entry = (a[rows * i + j] - product(l, rows, i, j, j)) / root;
        if entry > LARGEST || entry < -LARGEST {
            fits = false;
        } else {
            l[rows * i + j] = entry;
        }
        i += 1;
    }
    fits
}

/// A lower triangle L with L L^T near a less ROOM on the diagonal, or None if a pivot or a size fails.
fn factor(a: &[i128], rows: usize) -> Option<Vec<i128>> {
    let (mut l, mut j, mut fits) = (vec![0; rows * rows], 0, true);
    while fits && j < rows {
        fits = column(a, &mut l, rows, j);
        j += 1;
    }
    if fits { Some(l) } else { None }
}

/// Whether each diagonal entry of a - L L^T is at least the sum of the sizes of the others in its row. Then a is a
/// sum of two positive semidefinite matrices, whatever L is.
fn dominant(a: &[i128], l: &[i128], rows: usize) -> bool {
    let mut holds = true;
    for i in 0..rows {
        let mut room = 0;
        for j in 0..rows {
            let rest = a[rows * i + j] - product(l, rows, i, j, rows);
            room += if i == j { rest } else { -rest.abs() };
        }
        holds &= room >= 0;
    }
    holds
}

/// The stream of a row.
fn stream(class: Class, seed: &[u8; 64], row: usize) -> Stream {
    let mut x = Xof::labelled(if class.hashed() {
        b"glaze-levers/hashed-matrix"
    } else {
        b"glaze-levers/tossed-matrix"
    });
    x.absorb_string(seed);
    x.absorb_string(&[class.number(), row as u8]);
    shake(136, &[&x.digest64()])
}

impl Matrix {
    /// The matrix of a class, on 64 bytes of toss 1 or on the digest after Upload. Each row reads a stream of its own in
    /// words of four bytes.
    pub fn read(class: Class, seed: &[u8; 64], n: usize) -> Matrix {
        let rows = class.constants().rows;
        let (starts, mut g, mut words) = (starts(), vec![0; rows.div_ceil(4) * 4 * n], [0u64; 68]);
        for first in 0..rows.div_ceil(4) {
            let r = 4 * first;
            let mut four = Four::new([
                stream(class, seed, r),
                stream(class, seed, r + 1),
                stream(class, seed, r + 2),
                stream(class, seed, r + 3),
            ]);
            let (mut filled, mut left) = ([0; 4], 4 * n);
            while left > 0 {
                four.words(&mut words);
                for x in 0..2 * words.len() {
                    let (lane, word) = (x / 2 % 4, (words[x / 2] >> (32 * (x % 2))) as u32);
                    if let Some(entry) = value(word, &starts)
                        && filled[lane] < n
                    {
                        g[n * (r + lane) + filled[lane]] = entry;
                        filled[lane] += 1;
                        left -= 1;
                    }
                }
            }
        }
        g.truncate(rows * n);
        Matrix { class, rows, n, g }
    }

    /// For tests: a matrix of chosen rows, with entries of size 733 at most.
    #[cfg(feature = "lab")]
    pub fn of(class: Class, g: Vec<i16>) -> Matrix {
        let rows = class.constants().rows;
        Matrix { class, rows, n: g.len() / rows, g }
    }

    /// Row r.
    pub fn row(&self, r: usize) -> &[i16] {
        &self.g[self.n * r..self.n * (r + 1)]
    }

    /// K2. It accepts only if (f / 20) n 128^2 I - G G^T is positive semidefinite, for the number f and the cap n of the class.
    pub fn short(&self) -> bool {
        let (c, rows) = (self.class.constants(), self.rows);
        let (bound, mut a) = (c.gram * c.slots as i128 * 128 * 128, vec![0; rows * rows]);
        for i in 0..rows {
            for j in 0..i + 1 {
                let entry = (if i == j { bound } else { 0 } - 20 * inner(self.row(i), self.row(j))) << SCALE;
                (a[rows * i + j], a[rows * j + i]) = (entry, entry);
            }
        }
        match factor(&a, rows) {
            Some(l) => dominant(&a, &l, rows),
            None => false,
        }
    }

    /// G v over the integers, for secret entries below 2^60 in size.
    pub fn times(&self, v: &[i64]) -> Secret<Vec<i128>> {
        let (mut low, mut high) = (Secret::new(vec![0i32; self.n]), Secret::new(vec![0i32; self.n]));
        for c in 0..self.n {
            (low[c], high[c]) = ((v[c] & ((1 << 30) - 1)) as i32, (v[c] >> 30) as i32);
        }
        let mut out = Secret::new(vec![0; self.rows]);
        for r in 0..self.rows {
            // Each sum adds at most 2^16 products of 10 and 30 bits.
            let (row, low, high, mut a, mut b) = (self.row(r), &low[..self.n], &high[..self.n], 0i64, 0i64);
            for c in 0..row.len() {
                a = a.wrapping_add((row[c] as i64).wrapping_mul(low[c] as i64));
                b = b.wrapping_add((row[c] as i64).wrapping_mul(high[c] as i64));
            }
            out[r] = (a as i128).wrapping_add((b as i128) << 30);
        }
        out
    }

    /// G^T chi modulo Q, for public chi.
    pub fn back(&self, chi: &[Zq]) -> Vec<Zq> {
        // Six pieces of 22 bits, each summed over 99 rows at most.
        let mut sums = vec![0i64; 6 * self.n];
        for r in 0..self.rows {
            let row = self.row(r);
            for p in 0..6 {
                let piece = (chi[r].value().shr(22 * p as u32).0[0] & 0x3f_ffff) as i32;
                let part = &mut sums[self.n * p..self.n * (p + 1)];
                for c in 0..row.len() {
                    part[c] = part[c].wrapping_add((row[c] as i64).wrapping_mul(piece as i64));
                }
            }
        }
        let mut out = Vec::with_capacity(self.n);
        for c in 0..self.n {
            let mut whole = I192::ZERO;
            for p in 0..6 {
                whole = whole.add(I192::from_i64(sums[self.n * p + c]).shl(22 * p as u32));
            }
            out.push(Zq::from_big(whole));
        }
        out
    }
}

/// For tests: the two steps of K2 on a chosen matrix.
#[cfg(feature = "lab")]
pub fn certificate(a: &[i128], l: &[i128], rows: usize) -> (bool, bool) {
    (factor(a, rows).is_some(), dominant(a, l, rows))
}
