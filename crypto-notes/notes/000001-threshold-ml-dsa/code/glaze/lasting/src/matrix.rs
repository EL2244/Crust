//! The matrix G of the early test, and its test K2. The matrix is public.
use crate::params::{MASKS, MOST_SLOTS};
use crate::zq::Zq;
use glaze::fixed::isqrt;
use moulin_core::hash::Four;
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;
use moulin_mpc::toss::Coin;

mod sizes;
pub use sizes::SIZES;

/// Five times the bound of K2.
const BOUND: i128 = 6 * MOST_SLOTS as i128 * 128 * 128;
/// The bits by which the certificate scales the matrix, and what it takes off the diagonal before it factors.
const SCALE: u32 = 40;
const ROOM: i128 = 1 << 42;
/// No entry of a factor of such a matrix is larger.
const LARGEST: i128 = 1 << 36;
/// The top bits of a word that pick the first size to try.
const INDEX: u32 = 11;
/// Columns over which a sum of products of two entries fits 31 bits.
const RUN: usize = 2_048;

/// 48 rows of n values of the Gaussian of deviation 128.
pub struct Matrix {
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
fn product(l: &[i128], i: usize, j: usize, count: usize) -> i128 {
    let mut out = 0;
    for k in 0..count {
        out += l[MASKS * i + k] * l[MASKS * j + k];
    }
    out
}

/// Writes column j of the factor. It stops, and gives false, if the pivot or a size fails.
fn column(a: &[i128], l: &mut [i128], j: usize) -> bool {
    let pivot = a[MASKS * j + j] - ROOM - product(l, j, j, j);
    if pivot <= 0 {
        return false;
    }
    let root = isqrt(pivot as u128) as i128;
    l[MASKS * j + j] = root;
    let (mut i, mut fits) = (j + 1, true);
    while fits && i < MASKS {
        let entry = (a[MASKS * i + j] - product(l, i, j, j)) / root;
        if entry > LARGEST || entry < -LARGEST {
            fits = false;
        } else {
            l[MASKS * i + j] = entry;
        }
        i += 1;
    }
    fits
}

/// A lower triangle L with L L^T near a less ROOM on the diagonal, or None if a pivot or a size fails.
fn factor(a: &[i128]) -> Option<Vec<i128>> {
    let (mut l, mut j, mut fits) = (vec![0; MASKS * MASKS], 0, true);
    while fits && j < MASKS {
        fits = column(a, &mut l, j);
        j += 1;
    }
    if fits { Some(l) } else { None }
}

fn size(x: i128) -> i128 {
    if x < 0 { -x } else { x }
}

/// Whether each diagonal entry of a - L L^T is at least the sum of the sizes of the others in its row. Then a is a
/// sum of two positive semidefinite matrices, whatever L is.
fn dominant(a: &[i128], l: &[i128]) -> bool {
    let mut holds = true;
    for i in 0..MASKS {
        let mut room = 0;
        for j in 0..MASKS {
            let rest = a[MASKS * i + j] - product(l, i, j, MASKS);
            room += if i == j { rest } else { -size(rest) };
        }
        holds &= room >= 0;
    }
    holds
}

impl Matrix {
    /// The matrix of toss 1. Row r reads the stream (0, r) in words of four bytes.
    pub fn read(toss: &Coin, n: usize) -> Matrix {
        let (starts, mut g, mut words) = (starts(), vec![0; MASKS * n], [0u64; 68]);
        for first in 0..MASKS / 4 {
            let r = 4 * first;
            let mut four = Four::new([
                toss.stream(0, r),
                toss.stream(0, r + 1),
                toss.stream(0, r + 2),
                toss.stream(0, r + 3),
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
        Matrix { n, g }
    }

    /// For tests: a matrix of chosen rows, with entries of size 733 at most.
    #[cfg(feature = "lab")]
    pub fn of(g: Vec<i16>) -> Matrix {
        Matrix { n: g.len() / MASKS, g }
    }

    /// Row r.
    pub fn row(&self, r: usize) -> &[i16] {
        &self.g[self.n * r..self.n * (r + 1)]
    }

    /// K2. It accepts only if 1.2 * 16,384 * 128^2 I - G G^T is positive semidefinite.
    pub fn short(&self) -> bool {
        let mut a = vec![0; MASKS * MASKS];
        for i in 0..MASKS {
            for j in 0..i + 1 {
                let entry = (if i == j { BOUND } else { 0 } - 5 * inner(self.row(i), self.row(j))) << SCALE;
                (a[MASKS * i + j], a[MASKS * j + i]) = (entry, entry);
            }
        }
        match factor(&a) {
            Some(l) => dominant(&a, &l),
            None => false,
        }
    }

    /// G v over the integers, for secret entries below 2^60 in size.
    pub fn times(&self, v: &[i64]) -> Secret<Vec<i128>> {
        let (mut low, mut high) = (Secret::new(vec![0i32; self.n]), Secret::new(vec![0i32; self.n]));
        for c in 0..self.n {
            (low[c], high[c]) = ((v[c] & ((1 << 30) - 1)) as i32, (v[c] >> 30) as i32);
        }
        let mut out = Secret::new(vec![0; MASKS]);
        for r in 0..MASKS {
            // Each sum adds at most 2^14 products of 10 and 30 bits.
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
        // Six pieces of 22 bits, each summed over 48 rows.
        let mut sums = vec![0i64; 6 * self.n];
        for r in 0..MASKS {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn words_at_the_ends_of_the_table() {
        let at = |high: u32, sign| value(high << 1 | sign, &starts());
        assert_eq!(
            [at(0, 1), at(SIZES[0] - 1, 0), at(SIZES[0], 0), at(SIZES[0], 1)],
            [0, 0, 1, -1].map(Some)
        );
        assert_eq!(
            [at(SIZES[733] - 1, 1), at(SIZES[733], 0), at((1 << 31) - 1, 1)],
            [Some(-733), None, None]
        );
        assert!(
            (0..733).all(|s| at(SIZES[s] - 1, 0) == Some(s as i16) && at(SIZES[s], 0) == Some(s as i16 + 1))
        );
    }

    /// The identity times d, with x and y beside entry (0, 0).
    fn near_diagonal(d: i128, x: i128, y: i128) -> Vec<i128> {
        let mut a = vec![0; MASKS * MASKS];
        (0..MASKS).for_each(|i| a[MASKS * i + i] = d);
        (a[1], a[MASKS], a[47], a[47 * MASKS]) = (x, x, y, y);
        a
    }

    #[test]
    fn the_rest_must_be_dominant_in_each_row() {
        let (mut l, none) = (vec![0; MASKS * MASKS], vec![0; MASKS * MASKS]);
        for (x, y) in [(4, 6), (-4, 6), (4, -6), (-4, -6)] {
            assert!(dominant(&near_diagonal(10, x, y), &none) && !dominant(&near_diagonal(9, x, y), &none));
        }
        // The last entry of the last row counts too.
        l[MASKS * MASKS - 1] = 3;
        assert!(dominant(&near_diagonal(9, 0, 0), &l) && !dominant(&near_diagonal(8, 0, 0), &l));
    }

    #[test]
    fn a_factor_needs_positive_pivots_and_short_entries() {
        assert!(
            factor(&near_diagonal(ROOM + 1, 0, 0)).is_some() && factor(&near_diagonal(ROOM, 0, 0)).is_none()
        );
        for sign in [1, -1] {
            let mut a = near_diagonal(1 << 74, sign * LARGEST, 0);
            a[0] = ROOM + 1;
            assert!(factor(&a).is_some());
            (a[1], a[MASKS]) = (sign * (LARGEST + 1), sign * (LARGEST + 1));
            assert!(factor(&a).is_none());
        }
        for place in [0, 20, MASKS - 1] {
            let mut a = near_diagonal(1 << 74, 0, 0);
            a[MASKS * place + place] = ROOM;
            assert!(factor(&a).is_none());
            a[MASKS * place + place] = ROOM + 1;
            assert!(factor(&a).is_some());
        }
    }
}
