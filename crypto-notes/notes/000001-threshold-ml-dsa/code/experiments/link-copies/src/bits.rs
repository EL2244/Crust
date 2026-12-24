//! Linear systems over GF(2).
use seed_engine::k::K;

/// Words of a row that are cleared together, so that the tables stay in the cache.
const CHUNK: usize = 32;

/// Equations on n bits. A row has one bit for each unknown, and then one word whose lowest bit is the right side.
pub struct System {
    n: usize,
    rows: Vec<u64>,
}

fn transpose(a: &mut [u64; 64]) {
    let (mut step, mut mask) = (32, 0x0000_0000_ffff_ffffu64);
    while step > 0 {
        for i in (0..64).filter(|i| i & step == 0) {
            let t = (a[i] >> step ^ a[i + step]) & mask;
            a[i] ^= t << step;
            a[i + step] ^= t;
        }
        step >>= 1;
        mask ^= mask << step;
    }
}

impl System {
    /// With room for this many equations over K.
    pub fn new(n: usize, count: usize) -> System {
        System { n, rows: vec![0; 256 * count * (n.div_ceil(64) + 1)] }
    }

    fn width(&self) -> usize {
        self.n.div_ceil(64) + 1
    }

    fn equations(&self) -> usize {
        self.rows.len() / self.width()
    }

    /// Puts the 256 coordinates of equation number at: the factors of the bits that are set sum to right.
    pub fn put(&mut self, at: usize, factors: &[K], right: &K) {
        let (width, first) = (self.width(), 256 * at);
        for (word, part) in factors.chunks(64).enumerate() {
            for i in 0..4 {
                let mut block = core::array::from_fn(|l| part.get(l).map_or(0, |x| x.0[i]));
                transpose(&mut block);
                (0..64).for_each(|b| self.rows[(first + 64 * i + b) * width + word] = block[b]);
            }
        }
        (0..256).for_each(|b| self.rows[(first + b + 1) * width - 1] = right.0[b / 64] >> (b % 64) & 1);
    }

    fn xor(&mut self, to: usize, from: usize, start: usize) {
        let width = self.width();
        (start..width).for_each(|w| self.rows[to * width + w] ^= self.rows[from * width + w]);
    }

    /// Gives each column of word p a pivot, from row 64 p on, with zeros at the other pivots of this word.
    fn pivots(&mut self, p: usize) -> Option<usize> {
        let (width, count, first) = (self.width(), (self.n - 64 * p).min(64), 64 * p);
        let mut words: Vec<_> = (first..self.equations()).map(|r| self.rows[r * width + p]).collect();
        for c in 0..count {
            let set = |w: u64| (0..c).filter(move |k| w >> k & 1 == 1);
            let left = |w: u64| set(w).fold(w, |x, k| x ^ self.rows[(first + k) * width + p]);
            let r = (c..words.len()).find(|&r| words[r] != 0 && left(words[r]) >> c & 1 == 1)?;
            set(words[r]).for_each(|k| self.xor(first + r, first + k, p));
            (p..width).for_each(|w| self.rows.swap((first + r) * width + w, (first + c) * width + w));
            words.swap(r, c);
            for k in 0..c {
                if self.rows[(first + k) * width + p] >> c & 1 == 1 {
                    self.xor(first + k, first + c, p);
                }
            }
        }
        Some(count)
    }

    /// Clears word p of all later rows, with one table of sums for each eight pivots, on four threads.
    fn clear(&mut self, p: usize, count: usize) {
        let width = self.width();
        let (head, rest) = self.rows.split_at_mut((64 * p + count) * width);
        let mut parts: [Vec<_>; 4] = Default::default();
        let set = rest.chunks_exact_mut(width).filter(|row| row[p] != 0);
        set.enumerate().for_each(|(i, row)| parts[i % 4].push(row));
        let head = &head[64 * p * width..];
        let work = |mut rows: Vec<&mut [u64]>| {
            let mut tables = vec![[0u64; CHUNK]; 8 * 256];
            for from in (p + 1..width).step_by(CHUNK) {
                let len = CHUNK.min(width - from);
                for i in (0..8 * 256usize).filter(|i| i % 256 > 0) {
                    let (at, mut sum) = (i / 256 * 8 + i.trailing_zeros() as usize, tables[i & (i - 1)]);
                    if at < count {
                        sum.iter_mut().zip(&head[at * width + from..][..len]).for_each(|(x, y)| *x ^= y);
                    }
                    tables[i] = sum;
                }
                for row in rows.iter_mut() {
                    let t: [_; 8] =
                        core::array::from_fn(|k| &tables[256 * k + (row[p] >> (8 * k) & 255) as usize]);
                    for (w, x) in row[from..from + len].iter_mut().enumerate() {
                        *x ^= t[0][w] ^ t[1][w] ^ t[2][w] ^ t[3][w] ^ t[4][w] ^ t[5][w] ^ t[6][w] ^ t[7][w];
                    }
                }
            }
        };
        std::thread::scope(|s| parts.into_iter().for_each(|rows| drop(s.spawn(|| work(rows)))));
    }

    /// The one solution. None if the equations do not fix all bits, or contradict each other.
    pub fn solve(mut self) -> Option<Vec<bool>> {
        let width = self.width();
        for p in 0..width - 1 {
            let count = self.pivots(p)?;
            self.clear(p, count);
        }
        if (self.n..self.equations()).any(|r| self.rows[r * width + width - 1] != 0) {
            return None;
        }
        let mut x = vec![0u64; width - 1];
        for r in (0..self.n).rev() {
            let row = &self.rows[r * width..(r + 1) * width];
            let sum = (r / 64 + 1..width - 1).fold(row[width - 1], |s, w| s ^ row[w] & x[w]);
            x[r / 64] |= (sum.count_ones() as u64 & 1) << (r % 64);
        }
        Some((0..self.n).map(|i| x[i / 64] >> (i % 64) & 1 == 1).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use harness::seed::fixed;

    fn system(n: usize, count: u64, x: &[bool], bend: u64) -> System {
        let mut out = System::new(n, count as usize);
        for r in 0..count {
            let factors: Vec<_> = (0..n as u64).map(|i| K::decode(&fixed::<32>("f", r << 32 | i))).collect();
            let sum = factors.iter().zip(x).filter(|y| *y.1).fold(K([bend, 0, 0, 0]), |s, y| s.plus(y.0));
            out.put(r as usize, &factors, &sum);
        }
        out
    }

    #[test]
    fn enough_true_equations_fix_the_bits_and_others_do_not() {
        let x: Vec<_> = (0..2500).map(|i| fixed::<1>("x", i)[0] & 1 == 1).collect();
        assert_eq!(system(2500, 10, &x, 0).solve(), Some(x.clone()));
        assert_eq!(system(2500, 9, &x, 0).solve(), None);
        assert_eq!(system(2500, 10, &x, 1).solve(), None);
    }
}
