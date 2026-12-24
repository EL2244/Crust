//! Linear equations on bits.
#![allow(dead_code)]
use seed_engine::k::K;

/// Rows on n unknowns, each with its right side at place n.
pub struct Bits {
    n: usize,
    /// The row whose first unknown is number i.
    rows: Vec<Option<Vec<u64>>>,
    pub rank: usize,
    /// Whether two rows contradict each other.
    pub broken: bool,
}

impl Bits {
    pub fn new(n: usize) -> Bits {
        Bits { n, rows: vec![None; n], rank: 0, broken: false }
    }

    fn add(&mut self, mut row: Vec<u64>) {
        for w in 0..row.len() {
            while row[w] != 0 {
                let at = 64 * w + row[w].trailing_zeros() as usize;
                match self.rows.get(at) {
                    Some(Some(other)) => row[w..].iter_mut().zip(&other[w..]).for_each(|(a, b)| *a ^= b),
                    Some(None) => {
                        self.rows[at] = Some(row);
                        self.rank += 1;
                        return;
                    }
                    None => {
                        self.broken = true;
                        return;
                    }
                }
            }
        }
    }

    /// One equation over K, with a factor for each unknown, is 256 equations on bits.
    pub fn add_wide(&mut self, factors: &[K], right: &K) {
        let mut rows = vec![vec![0u64; self.n / 64 + 1]; 256];
        for (i, x) in factors.iter().chain([right]).enumerate() {
            (0..256).for_each(|b| rows[b][i / 64] |= (x.0[b / 64] >> (b % 64) & 1) << (i % 64));
        }
        rows.into_iter().for_each(|row| self.add(row));
    }

    /// The one solution, if there is one.
    pub fn solved(&self) -> Option<Vec<bool>> {
        if self.rank < self.n || self.broken {
            return None;
        }
        let mut x = vec![0u64; self.n / 64 + 1];
        x[self.n / 64] |= 1 << (self.n % 64);
        for i in (0..self.n).rev() {
            let ones: u32 = self.rows[i].as_ref()?.iter().zip(&x).map(|(a, b)| (a & b).count_ones()).sum();
            x[i / 64] |= (ones as u64 & 1) << (i % 64);
        }
        Some((0..self.n).map(|i| x[i / 64] >> (i % 64) & 1 == 1).collect())
    }
}
