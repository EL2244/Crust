//! The circuits on bits in the clear, 64 cases to a word.
use super::*;
use crate::profile::{Form as Kind, Profile};
use crate::values;
use mldsa::Q;

#[derive(Default)]
struct Clear {
    bits: Vec<(u64, usize)>,
    kept: usize,
}

impl Clear {
    fn put(&mut self, x: u64, ready: usize) -> usize {
        self.bits.push((x, ready));
        self.bits.len() - 1
    }

    /// The digits of 64 numbers, from digit from on.
    fn word(&mut self, v: &[u32], from: usize, n: usize) -> Vec<usize> {
        (from..from + n).map(|b| self.put(values::planes(v, 32)[b][0], 1)).collect()
    }

    fn number(&self, digits: &[usize], lane: usize) -> u64 {
        digits.iter().enumerate().map(|(i, &d)| (self.bits[d].0 >> lane & 1) << i).sum()
    }
}

impl Gates for Clear {
    type Bits = usize;
    type Shown = u64;
    fn ready(&self, a: usize) -> usize {
        self.bits[a].1
    }
    fn xor(&mut self, a: usize, b: usize) -> usize {
        self.put(self.bits[a].0 ^ self.bits[b].0, self.ready(a).max(self.ready(b)))
    }
    fn not(&mut self, a: usize) -> usize {
        self.put(!self.bits[a].0, self.ready(a))
    }
    fn and(&mut self, a: usize, p: u64) -> usize {
        self.put(self.bits[a].0 & p, self.ready(a))
    }
    fn flip(&mut self, a: usize, p: u64) -> usize {
        self.put(self.bits[a].0 ^ p, self.ready(a))
    }
    fn keep(&mut self, products: Vec<(usize, usize)>, linear: Option<usize>) -> usize {
        self.kept += 1;
        let start = linear.map_or((0, 0), |l| self.bits[l]);
        let (x, ready) = products.iter().fold(start, |(x, r), &(a, b)| {
            (x ^ (self.bits[a].0 & self.bits[b].0), r.max(self.ready(a)).max(self.ready(b)))
        });
        self.put(x, ready + 1)
    }
}

fn draws(label: &str, i: u64) -> impl FnMut() -> u32 {
    let mut s = seed_engine::hash::oracle("nunatak-cores/test", &[label.as_bytes(), &i.to_le_bytes()]);
    move || u32::from_le_bytes([s.byte(), s.byte(), s.byte(), s.byte()])
}

fn rows() -> Vec<Profile> {
    let all = [Kind::Exact, Kind::Coarse].map(|form| [1, 2, 3, 4, 6, 8].map(|f| (form, f)));
    all.iter().flatten().map(|&(form, f)| Profile::row(form, f, 2 * f + 1, 3).unwrap()).collect()
}

#[test]
fn additions_add_and_keep_the_counted_carries() {
    for (words, n) in [(2, 4), (3, 22), (4, 23), (9, 5)] {
        let (mut c, mut next) = (Clear::default(), draws("add", words as u64));
        let v: Vec<Vec<u32>> = (0..words).map(|_| (0..64).map(|_| next() >> (32 - n)).collect()).collect();
        let w: Vec<_> = v.iter().map(|x| c.word(x, 0, n)).collect();
        let out = add(&mut c, (0..n).map(|i| w.iter().map(|x| x[i]).collect()).collect());
        for lane in 0..64 {
            assert_eq!(c.number(&out, lane), v.iter().map(|x| x[lane] as u64).sum::<u64>() % (1 << n));
        }
        let carries = (0..n - 2).scan(0, |carry, _| {
            *carry = (words + *carry) / 2;
            Some(*carry)
        });
        assert_eq!(c.kept, carries.sum::<usize>() + 1);
    }
}

#[test]
fn the_carry_is_that_of_the_sum() {
    for n in [5, 6, 13, 14] {
        let (mut c, mut next) = (Clear::default(), draws("carry", n as u64));
        let y: Vec<u32> = (0..64).map(|_| next() >> (32 - n)).collect();
        // Half of the cases lie at the edge, where the carry runs through all digits.
        let j: Vec<u32> = (0..64)
            .map(|i| if i < 32 { next() >> (32 - n) } else { (1 << n) - 1 - y[i] + i as u32 % 2 })
            .collect();
        let digits = c.word(&y, 0, n);
        let pairs: Vec<_> =
            (0..n / 2).map(|i| c.keep(vec![(digits[2 * i], digits[2 * i + 1])], None)).collect();
        let public: Vec<u64> = (0..n).map(|b| values::planes(&j, 32)[b][0]).collect();
        let out = carry(&mut c, &digits, &pairs, &public);
        for lane in 0..64 {
            assert_eq!(c.number(&[out], lane), ((y[lane] + j[lane] % (1 << n)) >> n) as u64);
        }
        assert_eq!(c.kept, n / 2 + n.div_ceil(2) - 1);
    }
}

/// The counts of calc/variants/_cores.py: kept carries for all lines on 19 and on 22 digits, and 21 rounds on 22.
#[test]
fn chains_keep_the_priced_carries() {
    for (f, counts) in [(4, [156, 183]), (6, [278, 326]), (8, [346, 406])] {
        let chain = Profile::row(Kind::Exact, f, 2 * f + 1, 3).unwrap().chain();
        for (n, count) in [19, 22].into_iter().zip(counts) {
            let mut c = Clear::default();
            let words = (0..chain.summands).map(|_| c.word(&[0], 0, n)).collect();
            let out = lines(&mut c, &chain, words, &vec![Vec::new(); chain.lines.len()]);
            let last = out.iter().flatten().map(|&d| c.ready(d)).max().unwrap();
            assert!(c.kept == count && (n != 22 || last == 1 + 21));
        }
    }
}

/// The least and the greatest lift of each line, over dealers at random places or at the ends of their cells. J lies
/// on the grid of the middle digits, less off.
fn lifts(p: &Profile, block: bool, runs: u64, off: i64) -> Vec<(i64, i64)> {
    let (chain, q) = (p.chain(), Q as i64);
    let (b, top) = if block { (p.block_digits, 4) } else { (p.nonce_digits, 3) };
    let (matrix, mut out) = (chain.matrix().0, vec![(i64::MAX, i64::MIN); chain.lines.len()]);
    for run in 0..runs {
        let (mut c, mut next) = (Clear::default(), draws("lift", run));
        // In three of four lanes the dealers push line r toward one end: each sits at an end of its cell, and one picks
        // its cell so that the low digits of the index are all ones or all zeros.
        let (cell, r, high) = ((1u32 << (23 - b)) - 1, run as usize / 2 % matrix.len(), run % 2 == 1);
        let mut bits: Vec<Vec<u32>> =
            (0..chain.summands).map(|_| (0..64).map(|_| values::preimage(next() % Q)).collect()).collect();
        let picks = (0..chain.summands).find(|&i| matrix[r][i] == 1).unwrap();
        for lane in 16..64 {
            let mut index = -chain.matrix().1[r];
            for i in 0..chain.summands {
                let x = bits[i][lane];
                bits[i][lane] = if (matrix[r][i] > 0) == high { x | cell } else { x & !cell };
                index += matrix[r][i] as i64 * (x >> (23 - b)) as i64;
            }
            let moved = ((-index - high as i64).rem_euclid(1 << b) as u32) << (23 - b);
            bits[picks][lane] = (bits[picks][lane] + moved) % (1 << 23);
        }
        let xi: Vec<Vec<u32>> = bits.iter().map(|v| v.iter().map(|x| x - (x >> 10)).collect()).collect();
        let words = (0..chain.summands).map(|i| {
            let arcs: Vec<u32> = xi[i].iter().map(|x| x.wrapping_neg()).collect();
            [c.word(&bits[i], 23 - b, b), c.word(&arcs, 0, top)].concat()
        });
        let words: Vec<_> = words.collect();
        let digits = lines(&mut c, &chain, words, &vec![Vec::new(); chain.lines.len()]);
        for r in 0..digits.len() {
            for lane in 0..64 {
                let sum: i64 = (0..chain.summands).map(|i| matrix[r][i] as i64 * xi[i][lane] as i64).sum();
                let index = c.number(&digits[r], lane) as i64;
                // The shift is 16 D with its remainder, or 16 Gamma J, and puts the index next to a cut.
                let (mut shift, mut arc, mut rest) = (0, index >> b, 0);
                if block {
                    let m = p.middle;
                    let j = ((next() as i64 % 16) << m)
                        + (-(index >> (b - m)) - next() as i64 % 2).rem_euclid(1 << m);
                    arc = ((index >> (b - m)) + j) >> m;
                    if p.form == Kind::Coarse {
                        shift = 16 * ((q - 1) >> (m + 4)) * j + off;
                    } else {
                        let d = ((j * q) >> (m + 4)) + next() as i64 % 9 - 4;
                        let d = d.rem_euclid(q) as u32;
                        let (exact, ceiling) = values::grid(d, m);
                        arc = ((index >> (b - m)) + exact as i64) >> m;
                        (shift, rest) = (16 * d as i64 + off, ceiling);
                    }
                }
                // X is the sum modulo q and 0 modulo 2^top, and the lift is X - q arc.
                let (k, x) = (1 << top, (sum + shift).rem_euclid(q));
                let lift = (x + q * (-x).rem_euclid(k) - q * arc + k * q / 2).rem_euclid(k * q) - k * q / 2;
                out[r] = (out[r].0.min(lift - rest), out[r].1.max(lift - rest));
            }
        }
    }
    out
}

#[test]
fn lifts_lie_in_the_ranges_and_come_near_their_ends() {
    for p in rows() {
        for block in [false, true] {
            for (range, (low, high)) in p.ranges().iter().zip(lifts(&p, block, 80, 0)) {
                let (minus, plus) = if block { range.block } else { range.nonce };
                assert!(low >= -minus && high < Q as i64 + plus, "{p:?} {block} {low} {high}");
                assert!(low < 24 - minus && high > Q as i64 + plus - 24, "{p:?} {block} {low} {high}");
            }
        }
        let moved = lifts(&p, true, 60, 16 * 4092);
        assert!(moved.iter().zip(p.ranges()).any(|(found, range)| found.1 >= Q as i64 + range.block.1));
    }
}
