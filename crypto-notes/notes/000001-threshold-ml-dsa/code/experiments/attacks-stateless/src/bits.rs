//! Linear systems over GF(2) with tens of thousands of unknowns.
//!
//! The matrix lies in strips of 512 columns. For each strip in turn, the solver picks rows that are independent on
//! it, makes them the identity on their pivots, and clears these columns in all later rows by tables of sums.

/// 512 bits of one row.
pub type Line = [u64; 8];
const ZERO: Line = [0; 8];
const WIDE: usize = 512;

/// A system of rows in blocks of 256. The last strip holds the right sides.
pub struct System {
    rows: usize,
    unknowns: usize,
    strips: Vec<Vec<Line>>,
}

/// What a system fixes.
pub struct Solved {
    /// The value of each unknown that the rows fix.
    pub values: Vec<Option<bool>>,
    /// The unknowns less the rank.
    pub free: usize,
    /// Whether the rows agree with each other.
    pub fits: bool,
}

/// The threads that a play may use.
pub fn threads() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get()).min(8)
}

fn xor(a: &mut Line, b: &Line) {
    for k in 0..8 {
        a[k] ^= b[k];
    }
}

fn bit(a: &Line, i: usize) -> bool {
    (a[i / 64] >> (i % 64)) & 1 == 1
}

fn lowest(a: &Line) -> Option<usize> {
    (0..8).find(|&k| a[k] != 0).map(|k| 64 * k + a[k].trailing_zeros() as usize)
}

/// Transposes 64 by 64 bits: bit j of word i becomes bit i of word j.
fn transpose(m: &mut [u64; 64]) {
    let (mut step, mut mask) = (32, 0x0000_0000_ffff_ffffu64);
    while step > 0 {
        for i in (0..64).filter(|i| i & step == 0) {
            let t = ((m[i] >> step) ^ m[i + step]) & mask;
            m[i] ^= t << step;
            m[i + step] ^= t;
        }
        step /= 2;
        mask ^= mask << step;
    }
}

/// The 256 rows that a block of columns of 256 bits gives, strip after strip, and then their right sides.
pub fn lines(columns: &[[u64; 4]], right: &[u64; 4]) -> Vec<[Line; 256]> {
    let mut out = vec![[ZERO; 256]; columns.len().div_ceil(WIDE) + 1];
    for (group, chunk) in columns.chunks(64).enumerate() {
        for word in 0..4 {
            let mut m = [0; 64];
            for (i, column) in chunk.iter().enumerate() {
                m[i] = column[word];
            }
            transpose(&mut m);
            for i in 0..64 {
                out[group / 8][64 * word + i][group % 8] = m[i];
            }
        }
    }
    let last = out.len() - 1;
    for i in 0..256 {
        out[last][i][0] = (right[i / 64] >> (i % 64)) & 1;
    }
    out
}

/// The sums of each set among 8 lines, for 32 groups of 8 lines.
fn tables(from: &[Line], table: &mut [Line; 8192]) {
    for group in 0..32 {
        let t = &mut table[256 * group..256 * group + 256];
        t[0] = ZERO;
        for i in 0..8 {
            for v in 0..1 << i {
                let mut sum = t[v];
                xor(&mut sum, &from[8 * group + i]);
                t[(1 << i) + v] = sum;
            }
        }
    }
}

/// Adds to each row the lines that the bits of its selector name.
fn add(rows: &mut [Line], selectors: &[Line], from: &[Line], table: &mut [Line; 8192]) {
    for half in 0..2 {
        tables(&from[256 * half..256 * half + 256], table);
        for (row, selector) in rows.iter_mut().zip(selectors) {
            let mut sum = *row;
            for w in 0..4 {
                let word = selector[4 * half + w];
                for b in 0..8 {
                    xor(&mut sum, &table[256 * (8 * w + b) + ((word >> (8 * b)) & 255) as usize]);
                }
            }
            *row = sum;
        }
    }
}

impl System {
    /// A system of blocks times 256 rows, all zero.
    pub fn new(blocks: usize, unknowns: usize) -> System {
        let rows = 256 * blocks;
        System { rows, unknowns, strips: vec![vec![ZERO; rows]; unknowns.div_ceil(WIDE) + 1] }
    }

    /// Sets the rows of one block, as [lines] gives them.
    pub fn put(&mut self, block: usize, lines: &[[Line; 256]]) {
        for (strip, part) in self.strips.iter_mut().zip(lines) {
            strip[256 * block..256 * block + 256].copy_from_slice(part);
        }
    }

    /// Rows from top on that are independent on strip p, and for each pivot the reduced line, the rows that it sums
    /// and its column.
    fn pick(&self, p: usize, top: usize) -> (Vec<usize>, Vec<(Line, Line, usize)>) {
        let width = WIDE.min(self.unknowns - WIDE * p);
        let (mut chosen, mut basis, mut at) =
            (Vec::new(), Vec::<(Line, Line, usize)>::new(), [usize::MAX; WIDE]);
        for i in top..self.rows {
            if chosen.len() == width {
                break;
            }
            let (mut v, mut sum) = (self.strips[p][i], ZERO);
            while let Some(c) = lowest(&v) {
                if at[c] == usize::MAX {
                    sum[chosen.len() / 64] ^= 1 << (chosen.len() % 64);
                    at[c] = basis.len();
                    basis.push((v, sum, c));
                    chosen.push(i);
                    break;
                }
                xor(&mut v, &basis[at[c]].0);
                xor(&mut sum, &basis[at[c]].1);
            }
        }
        for c in (0..WIDE).rev().filter(|&c| at[c] != usize::MAX) {
            let (v, sum, _) = basis[at[c]];
            for other in basis.iter_mut().filter(|o| o.2 != c && bit(&o.0, c)) {
                xor(&mut other.0, &v);
                xor(&mut other.1, &sum);
            }
        }
        (chosen, basis)
    }

    /// The solution in which the free unknowns have the values of x, on the right sides or on zeros.
    fn back(&self, pivots: &[(usize, usize)], mut x: Vec<Line>, right: bool) -> Vec<Line> {
        let last = self.strips.len() - 1;
        for (row, &(p, c)) in pivots.iter().enumerate().rev() {
            let mut sum = if right { self.strips[last][row][0] } else { 0 };
            for j in p..last {
                for k in 0..8 {
                    sum ^= self.strips[j][row][k] & x[j][k];
                }
            }
            x[p][c / 64] ^= u64::from(sum.count_ones() & 1) << (c % 64);
        }
        x
    }

    /// Solves the system. With more than 300 free unknowns it counts none as fixed.
    pub fn solve(mut self, threads: usize) -> Solved {
        let (last, mut pivots) = (self.strips.len() - 1, Vec::new());
        for p in 0..last {
            let top = pivots.len();
            let (chosen, basis) = self.pick(p, top);
            let k = chosen.len();
            for strip in &mut self.strips[p..] {
                for (i, &row) in chosen.iter().enumerate() {
                    strip.swap(top + i, row);
                }
            }
            let (done, later) = self.strips.split_at_mut(p + 1);
            let selectors = &done[p][top + k..];
            let sums: Vec<Line> = basis.iter().map(|b| b.1).collect();
            let share = later.len().div_ceil(threads);
            std::thread::scope(|scope| {
                for part in later.chunks_mut(share) {
                    let (basis, sums) = (&basis, &sums);
                    scope.spawn(move || {
                        let table = vec![ZERO; 8192].into_boxed_slice();
                        let mut table: Box<[Line; 8192]> = table.try_into().expect("a table");
                        for strip in part {
                            let (mut rows, mut by_column) = (vec![ZERO; WIDE], vec![ZERO; WIDE]);
                            rows[..k].copy_from_slice(&strip[top..top + k]);
                            strip[top..top + k].fill(ZERO);
                            add(&mut strip[top..top + k], sums, &rows, &mut table);
                            for i in 0..k {
                                by_column[basis[i].2] = strip[top + i];
                            }
                            add(&mut strip[top + k..], selectors, &by_column, &mut table);
                        }
                    });
                }
            });
            for i in 0..k {
                self.strips[p][top + i] = basis[i].0;
                pivots.push((p, basis[i].2));
            }
        }
        let fits = self.strips[last][pivots.len()..].iter().all(|r| r[0] == 0);
        let free = self.unknowns - pivots.len();
        if free > 300 {
            return Solved { values: vec![None; self.unknowns], free, fits };
        }
        let x = self.back(&pivots, vec![ZERO; last], true);
        let mut values: Vec<_> = (0..self.unknowns).map(|i| Some(bit(&x[i / WIDE], i % WIDE))).collect();
        let mut pivot = vec![false; self.unknowns];
        pivots.iter().for_each(|&(p, c)| pivot[WIDE * p + c] = true);
        for f in (0..self.unknowns).filter(|&i| !pivot[i]) {
            let mut start = vec![ZERO; last];
            start[f / WIDE][f % WIDE / 64] = 1 << (f % 64);
            let kernel = self.back(&pivots, start, false);
            for i in (0..self.unknowns).filter(|&i| bit(&kernel[i / WIDE], i % WIDE)) {
                values[i] = None;
            }
        }
        Solved { values, free, fits }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A random system on a known solution, with two equal columns if twins is true and one false right side if lie is.
    fn solved(unknowns: usize, blocks: usize, twins: bool, lie: bool) -> (Vec<bool>, Solved) {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state.wrapping_mul(0x2545_f491_4f6c_dd1d)
        };
        let x: Vec<bool> = (0..unknowns).map(|_| next() >> 40 & 1 == 1).collect();
        let mut system = System::new(blocks, unknowns);
        for block in 0..blocks {
            let mut columns: Vec<[u64; 4]> =
                (0..unknowns).map(|_| [next(), next(), next(), next()]).collect();
            if twins {
                columns[700] = columns[3];
            }
            let mut right = [u64::from(lie && block == 2), 0, 0, 0];
            for i in (0..unknowns).filter(|&i| x[i]) {
                (0..4).for_each(|k| right[k] ^= columns[i][k]);
            }
            system.put(block, &lines(&columns, &right));
        }
        (x, system.solve(3))
    }

    #[test]
    fn a_system_gives_its_solution_its_free_unknowns_and_its_contradictions() {
        let (x, s) = solved(1300, 6, false, false);
        assert!(s.fits && s.free == 0 && (0..1300).all(|i| s.values[i] == Some(x[i])));
        let (x, s) = solved(1300, 6, true, false);
        assert!(s.fits && s.free == 1);
        assert!((0..1300).all(|i| s.values[i] == (i != 3 && i != 700).then_some(x[i])));
        assert!(!solved(1300, 6, false, true).1.fits);
    }
}
