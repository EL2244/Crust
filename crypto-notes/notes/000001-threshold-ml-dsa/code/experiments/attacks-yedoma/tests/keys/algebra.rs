//! Linear systems, and the key from values that show.
use crate::kit::Made;
use crate::kit::common::replay::{power, recorded};
use mldsa::{Matrix, Poly, ring};
use seed_engine::k::K;
use seed_engine::{roots, wire};

/// Solves rows (n coefficients, then the right side) modulo a prime under 2^23. None if the rank is under n.
pub fn solve(rows: &[Vec<u32>], n: usize, m: u32) -> Option<Vec<u32>> {
    let (m, mut done) = (m as u64, Vec::<Vec<u32>>::new());
    let mut rows: Vec<Vec<u64>> = rows.iter().map(|r| r.iter().map(|&x| x as u64).collect()).collect();
    for c in 0..n {
        let at = rows.iter().position(|r| r[c] % m != 0)?;
        let row = rows.swap_remove(at);
        let inverse = power(row[c], m - 2, m);
        let pivot: Vec<u32> = row.iter().map(|&x| (x % m * inverse % m) as u32).collect();
        // A row takes under 2^12 products under 2^46 before it is reduced.
        for row in &mut rows {
            let k = (m - row[c] % m) as u32;
            for (x, &p) in row[c..].iter_mut().zip(&pivot[c..]) {
                *x = x.wrapping_add((k as u64).wrapping_mul(p as u64));
            }
        }
        done.push(pivot);
    }
    let mut x = vec![0u32; n];
    for c in (0..n).rev() {
        let sum = (c + 1..n).fold(0, |s, i| s + done[c][i] as u64 * x[i] as u64) % m;
        x[c] = ((done[c][n] as u64 + m - sum) % m) as u32;
    }
    Some(x)
}

/// Solves rows over K (n factors, then the right side) for n bits. Each row is 256 equations.
pub fn solve_bits(wide: &[Vec<K>], n: usize) -> Option<Vec<bool>> {
    let (mut rows, bit) = (Vec::new(), |row: &[u64], i: usize| row[i / 64] >> (i % 64) & 1 == 1);
    for row in wide {
        let mut block = vec![vec![0u64; n / 64 + 1]; 256];
        for (i, x) in row.iter().enumerate() {
            (0..256).for_each(|b| block[b][i / 64] |= (x.0[b / 64] >> (b % 64) & 1) << (i % 64));
        }
        rows.extend(block);
    }
    for c in 0..n {
        let at = (c..rows.len()).find(|&r| bit(&rows[r], c))?;
        rows.swap(c, at);
        let (done, rest) = rows.split_at_mut(c + 1);
        for row in rest.iter_mut().filter(|row| bit(row, c)) {
            row[c / 64..].iter_mut().zip(&done[c][c / 64..]).for_each(|(a, b)| *a ^= b);
        }
    }
    let mut x = vec![0u64; n / 64 + 1];
    x[n / 64] |= 1 << (n % 64);
    for c in (0..n).rev() {
        let ones: u32 = rows[c].iter().zip(&x).map(|(a, b)| (a & b).count_ones()).sum();
        x[c / 64] |= (ones as u64 & 1) << (c % 64);
    }
    Some((0..n).map(|c| bit(&x, c)).collect())
}

/// Values of this many bits in a message, whatever follows the last one.
pub fn values(b: &[u8], count: usize, bits: usize) -> Vec<u32> {
    let mut b = b.to_vec();
    *b.last_mut().unwrap() &= 255 >> ((8 - count * bits % 8) % 8);
    wire::take_values(&b, count, bits).unwrap()
}

/// A matrix on coefficients.
pub struct Rows([[Poly; 6]; 5]);

impl Rows {
    pub fn of(a: &Matrix) -> Rows {
        Rows(core::array::from_fn(|l| {
            let (mut unit, mut column) = ([[0; 256]; 5], [[0; 256]; 6]);
            unit[l][0] = 1;
            a.times(&unit, &mut column);
            column
        }))
    }

    /// The factors of the 1,280 coefficients of s in coefficient n of A s.
    pub fn row(&self, n: usize) -> Vec<u32> {
        let (i, k) = (n / 256, n % 256);
        let at = |c: usize| {
            let (a, j) = (&self.0[c / 256][i], c % 256);
            if j <= k { a[k - j] } else { ring::sub(0, a[256 + k - j]) }
        };
        (0..1280).map(at).collect()
    }
}

/// The inner product over the places at which a value is known.
pub fn known_part(row: &[u32], values: &[Option<u32>]) -> u32 {
    row.iter().zip(values).fold(0, |s, (&a, x)| x.map_or(s, |x| ring::add(s, ring::mul(a, x))))
}

/// The lanes of the candidates that became the key, from the recorded tops (one slot).
pub fn kept(m: &Made) -> Vec<usize> {
    let (plan, l) = m.host.layout();
    let n = l.slots[0].lines[1].count();
    let tops: Vec<_> = l.slots[0].digits[6..].iter().map(|&p| recorded(plan, &m.rec, p, n, 1)).collect();
    (0..n).filter(|&i| tops.iter().any(|t| t[i] != 0)).take(2816).collect()
}

/// s_1 from the residues under the trits and the recorded cubes (one slot).
pub fn key_from_residues(m: &Made, a: &[u32]) -> Vec<u32> {
    let (plan, l) = m.host.layout();
    let (n, squares) = (l.slots[0].lines[1].count(), a.iter().map(|&x| ring::mul(x, x)).collect::<Vec<_>>());
    let cubes = recorded(plan, &m.rec, l.slots[0].trits.2, a.len(), 23);
    let trits = roots::trits(a, &squares, &cubes, 2 * n).unwrap();
    kept(m)[..1280].iter().map(|&i| ring::add(trits[i], ring::mul(3, trits[n + i]))).collect()
}
