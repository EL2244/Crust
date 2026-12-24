//! The public factors w^eta + 1 of the leaves. Exponents are public, so tables may be read at them.
use crate::k::K;
use crate::k::square_into;
use crate::k::times_each;
use crate::k::times_into;

/// Lanes that go together: one word of a plane.
pub const LANES: usize = 64;
/// One element for each lane.
pub type Row = [K; LANES];

/// Tables of g_t^v and g_t^(v 2^w) and so on, for windows of w bits of an exponent of 23 or 10 bits.
pub struct Tables {
    width: usize,
    windows: usize,
    entries: Vec<K>,
}

impl Tables {
    /// For these bases, with wide windows if many numbers read them.
    pub fn new(bases: &[K], bits: usize, numbers: usize) -> Tables {
        let many = if bits == 23 { 8192 } else { 1024 };
        let (count, windows) = (bases.len(), bits.div_ceil(12) + if numbers < many { 1 } else { 0 });
        let width = bits.div_ceil(windows);
        let mut entries = vec![K::ONE; (count * windows) << width];
        for t in 0..count {
            let mut power = bases[t];
            for bit in 0..bits {
                let (at, half) = ((t * windows + bit / width) << width, 1 << (bit % width));
                for x in 0..half {
                    entries[at + half + x] = entries[at + x].times(&power);
                }
                power = power.square();
            }
        }
        Tables { width, windows, entries }
    }

    /// Multiplies each lane by g_t to its exponent, or by one past the last. At t = 0 it starts the product.
    pub fn apply(&self, t: usize, exponents: &[u32], out: &mut [Row]) {
        let (mask, mut row) = ((1 << self.width) - 1, [K::ONE; LANES]);
        for w in 0..self.windows {
            let table = &self.entries[(t * self.windows + w) << self.width..][..mask + 1];
            for word in 0..out.len() {
                let rest = &exponents[LANES * word..];
                let here = if rest.len() < LANES { rest.len() } else { LANES };
                // The entries are fetched first, so that the reads overlap.
                for a in 0..here {
                    row[a] = table[(rest[a] >> (w * self.width)) as usize & mask];
                }
                row[here..].fill(K::ONE);
                if t + w == 0 {
                    out[word] = row;
                } else {
                    times_each(&mut out[word], &row);
                }
            }
        }
    }
}

/// A chain of squares and products from a base to its powers by a list of weights. Row 0 holds the base, and step i
/// writes row i + 1 as the product of two earlier rows.
pub struct Chain {
    steps: Vec<(usize, usize)>,
    exponents: Vec<u32>,
    /// The row of each weight. The weight 0 has none.
    pub rows: Vec<Option<usize>>,
}

/// The first place of w in the list, or the length of the list.
fn place(list: &[u32], w: u32) -> usize {
    let mut at = 0;
    while at < list.len() && list[at] != w {
        at += 1;
    }
    at
}

/// One of two exponents that sum to w. An odd w = v (2^k + 1) with v < 2^k < 4096 gives v. Other odd w lose their top bit.
fn part(w: u32) -> u32 {
    let mut low = if w.is_multiple_of(2) { w / 2 } else { w - (1 << (31 - w.leading_zeros())) };
    for k in 2..12 {
        let v = w & ((1 << k) - 1);
        if !w.is_multiple_of(2) && w >> k == v && v.count_ones() > 1 {
            low = v;
        }
    }
    low
}

impl Chain {
    /// For these weights.
    pub fn new(weights: &[u32]) -> Chain {
        let mut c = Chain { steps: Vec::new(), exponents: vec![1], rows: Vec::with_capacity(weights.len()) };
        for i in 0..weights.len() {
            let row = if weights[i] == 0 { None } else { Some(c.reach(weights[i])) };
            c.rows.push(row);
        }
        c
    }

    /// The row of w.
    fn reach(&mut self, w: u32) -> usize {
        let found = place(&self.exponents, w);
        if found < self.exponents.len() {
            return found;
        }
        let low = part(w);
        let a = self.reach(low);
        let b = self.reach(w - low);
        self.steps.push((a, b));
        self.exponents.push(w);
        self.exponents.len() - 1
    }

    /// Room for all rows.
    pub fn room(&self) -> Vec<Row> {
        vec![[K::ZERO; LANES]; self.exponents.len()]
    }

    /// Fills the rows from row 0, and then adds one to each.
    pub fn run(&self, rows: &mut [Row]) {
        for i in 0..self.steps.len() {
            let (a, b) = self.steps[i];
            let (before, after) = rows.split_at_mut(i + 1);
            if a == b {
                square_into(&mut after[0], &before[a]);
            } else {
                times_into(&mut after[0], &before[a], &before[b]);
            }
        }
        for i in 0..rows.len() {
            for l in 0..LANES {
                rows[i][l].0[0] ^= 1;
            }
        }
    }
}

/// eq(u, x) for all x, where u[i] stands for bit i of x.
pub fn eq(u: &[K]) -> Vec<K> {
    let mut out = vec![K::ONE; 1 << u.len()];
    for i in 0..u.len() {
        for x in 0..1 << i {
            let high = out[x].times(&u[i]);
            out[x + (1 << i)] = high;
            out[x] = out[x].plus(&high);
        }
    }
    out
}
