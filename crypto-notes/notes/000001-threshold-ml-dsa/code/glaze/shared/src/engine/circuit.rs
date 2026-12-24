//! The circuit of the coins, round by round. A round lists the outputs of the first table, those of the second, the
//! chain, the carries and the opened bit, each group in the order of Table 2 of the proof.
use super::small::Wire;
use crate::coin::ALIASES;
use crate::coin::THRESHOLDS;
use crate::params::Row;
use crate::params::SCORE_BITS;

/// Rounds of the circuit.
pub const ROUNDS: usize = 25;
/// The round of the lowest opened bit.
pub const FIRST_OPEN: usize = 13;
/// The blocks of the rule of the first zero, and where each starts among the 43 bits.
const BLOCKS: [usize; 5] = [8, 8, 9, 9, 9];
const STARTS: [usize; 5] = [0, 8, 16, 25, 34];

/// The wires by number: for each table 16 products of cell bits, 43 fair bits, 43 prefix products, five sums V, five
/// products P and the bit that keeps the cell; then E, w, the chain, its prefix products, masks and carries.
const TABLE: usize = 16 + 43 + 43 + 5 + 5 + 1;
const E: usize = 2 * TABLE;
const W: usize = E + SCORE_BITS;
const CHAIN: usize = W + SCORE_BITS;

/// Fair bits of an attempt.
pub fn fair(row: &Row) -> usize {
    94 + row.chain
}

/// The carries out of each column: entry l + 1 counts those out of column l.
fn carries(row: &Row) -> [usize; SCORE_BITS] {
    let mut o = [0; SCORE_BITS];
    for l in 1..SCORE_BITS {
        o[l] = (row.active + o[l - 1]) / 2;
    }
    o
}

/// The outputs of round r.
pub fn outputs(row: &Row, r: usize) -> usize {
    let mut table = [0, 6, 5, 0][if r < 3 { r } else { 3 }];
    for b in 0..5 {
        table += (r < BLOCKS[b]) as usize + (b > 0 && r == BLOCKS[b]) as usize;
    }
    table += (8 <= r && r <= 10) as usize + (r == 11) as usize + 4 * (r == 12) as usize;
    let carried = if r < SCORE_BITS { carries(row)[r] } else { 0 };
    2 * table + (r < row.chain) as usize + carried + (r >= FIRST_OPEN) as usize
}

/// The products of all outputs of an attempt: 103 for each table, one less than the chain, the carries, and 12 for d.
pub fn products(row: &Row) -> usize {
    let (o, mut sum) = (carries(row), 0);
    for l in 0..SCORE_BITS {
        sum += o[l];
    }
    217 + row.chain + sum
}

/// An output: a sum of products and a linear part, and the wire that takes the shown value, if it is masked.
pub struct Output {
    /// The factors.
    pub products: Vec<(Wire, Wire)>,
    /// The linear part.
    pub linear: Wire,
    /// The number of the new wire, or None at an open output. With the box, None leaves no unset byte.
    pub out: Option<Box<usize>>,
}

/// For each bit of sixteen values, lowest first, the products of cell bits whose sum it is, one bit for each product.
fn forms(values: &[u64; 16], width: usize) -> Vec<u16> {
    let mut out = Vec::with_capacity(width);
    for b in 0..width {
        let mut f = 0u16;
        for c in 0..16 {
            f |= ((values[c] >> b) as u16 & 1) << c;
        }
        f ^= (f & 0x5555) << 1;
        f ^= (f & 0x3333) << 2;
        f ^= (f & 0x0f0f) << 4;
        f ^= (f & 0x00ff) << 8;
        out.push(f);
    }
    out
}

/// A signer's points of all wires so far.
pub struct Circuit {
    row: Row,
    far: usize,
    words: usize,
    wires: Vec<Wire>,
    /// The opened bits, lowest first.
    pub shown: Vec<Vec<u64>>,
}

impl Circuit {
    /// From the points of the fair bits (for each table four bits of the cell and 43 more, then the chain) and of the
    /// masks of scores. far is the word of the last case of the chain, divided by 256.
    pub fn new(row: &Row, far: usize, words: usize, fair: Vec<Wire>, masks: Vec<Wire>) -> Circuit {
        let mut wires = Vec::new();
        for _ in 0..CHAIN + 2 * row.chain + 1 {
            wires.push(Wire::zero(words));
        }
        for t in 0..2 {
            wires[t * TABLE] = Wire::one(words);
            for b in 0..4 {
                wires[t * TABLE + (1 << b)] = fair[47 * t + b].copy();
            }
            for s in 0..43 {
                wires[t * TABLE + 16 + s] = fair[47 * t + 4 + s].copy();
            }
            for b in 0..5 {
                wires[t * TABLE + 59 + STARTS[b]] = fair[47 * t + 4 + STARTS[b]].copy();
            }
        }
        for s in 0..row.chain {
            wires[CHAIN + s] = fair[94 + s].copy();
        }
        wires[CHAIN + row.chain] = Wire::one(words);
        wires[CHAIN + row.chain + 1] = fair[94].copy();
        wires.extend(masks);
        let o = carries(row);
        for l in 0..SCORE_BITS {
            for _ in 0..o[l] {
                wires.push(Wire::zero(words));
            }
        }
        Circuit { row: *row, far, words, wires, shown: Vec::new() }
    }

    /// Keeps a shown value.
    pub fn set(&mut self, wire: usize, value: Wire) {
        self.wires[wire] = value;
    }

    fn product(&self, x: usize, y: usize, out: usize) -> Output {
        let products = vec![(self.wires[x].copy(), self.wires[y].copy())];
        Output { products, linear: Wire::zero(self.words), out: Some(Box::new(out)) }
    }

    /// The sum of the products of cell bits that a form lists.
    fn form(&self, t: usize, f: u16) -> Wire {
        let mut out = Wire::zero(self.words);
        for x in 0..16 {
            if (f >> x) & 1 == 1 {
                out.add(&self.wires[t * TABLE + x]);
            }
        }
        out
    }

    /// The products (h_(s - 1) + h_s) theta_s of a block.
    fn first_zero(&self, t: usize, b: usize) -> Vec<(Wire, Wire)> {
        let (digits, h) = (forms(&THRESHOLDS[t], 43), t * TABLE + 59 + STARTS[b]);
        let mut out = Vec::with_capacity(BLOCKS[b]);
        for s in 0..BLOCKS[b] {
            let before = if s == 0 { t * TABLE } else { h + s - 1 };
            out.push((self.wires[before].plus(&self.wires[h + s]), self.form(t, digits[42 - STARTS[b] - s])));
        }
        out
    }

    fn table(&self, t: usize, r: usize, out: &mut Vec<Output>) {
        let (m, bits, h) = (t * TABLE, t * TABLE + 16, t * TABLE + 59);
        let (v, p, keep) = (t * TABLE + 102, t * TABLE + 107, t * TABLE + 112);
        for x in 0..16usize {
            let ones = x.count_ones() as usize;
            if ones > 1 && r == ones.div_ceil(2) {
                let low = if x == 15 { 3 } else { x & x.wrapping_neg() };
                out.push(self.product(m + low, m + (x ^ low), m + x));
            }
        }
        for b in 0..5 {
            if r < BLOCKS[b] {
                out.push(self.product(h + STARTS[b] + r - 1, bits + STARTS[b] + r, h + STARTS[b] + r));
            }
        }
        for b in 1..5 {
            if r == BLOCKS[b] {
                out.push(Output {
                    products: self.first_zero(t, b),
                    linear: Wire::zero(self.words),
                    out: Some(Box::new(v + b)),
                });
            }
        }
        // Wire p + b says that the blocks up to b have no zero; for b = 0 that is the last prefix product of block 0.
        let none = [h + 7, p + 1, p + 2, p + 3];
        if 8 <= r && r <= 10 {
            let b = r - 7;
            out.push(self.product(none[b - 1], h + STARTS[b] + BLOCKS[b] - 1, p + b));
        }
        if r == 11 {
            let mut products = self.first_zero(t, 0);
            for b in 1..5 {
                products.push((self.wires[none[b - 1]].copy(), self.wires[v + b].copy()));
            }
            out.push(Output { products, linear: Wire::zero(self.words), out: Some(Box::new(keep)) });
        }
        if r == 12 {
            let alias = forms(&ALIASES[t], 4);
            for b in 0..4 {
                let linear = self.form(t, alias[b]);
                let products = vec![(self.wires[keep].copy(), self.wires[m + (1 << b)].plus(&linear))];
                out.push(Output { products, linear, out: Some(Box::new(E + 4 * t + b)) });
            }
        }
    }

    /// Adds up column l of the masks, and shows its carries.
    fn column(&mut self, l: usize, out: &mut Vec<Output>) {
        let (o, masks) = (carries(&self.row), CHAIN + 2 * self.row.chain + 1);
        let mut carried = masks + SCORE_BITS * self.row.active;
        for j in 0..l {
            carried += o[j];
        }
        let mut list = Vec::new();
        for a in 0..self.row.active {
            list.push(masks + SCORE_BITS * a + l);
        }
        for j in 0..o[l] {
            list.push(carried + j);
        }
        let (mut u, zero) = (self.wires[list[0]].copy(), Wire::zero(self.words));
        for j in 0..list.len() / 2 {
            let x = &self.wires[list[2 * j + 1]];
            let y = if 2 * j + 2 < list.len() { &self.wires[list[2 * j + 2]] } else { &zero };
            if l + 1 < SCORE_BITS {
                let products = vec![(u.plus(y), x.plus(y))];
                out.push(Output { products, linear: y.copy(), out: Some(Box::new(carried + o[l] + j)) });
            }
            u.add(x);
            u.add(y);
        }
        self.wires[W + l] = u;
    }

    /// The open output of bit l.
    fn open(&mut self, l: usize) -> Output {
        if l >= 8 {
            let (q, mut top) = (CHAIN + self.row.chain, Wire::zero(self.words));
            for s in 0..self.row.chain {
                if (s >> (l - 8)) & 1 == 1 {
                    top.add(&self.wires[q + s]);
                    top.add(&self.wires[q + s + 1]);
                }
            }
            if (self.far >> (l - 8)) & 1 == 1 {
                top.add(&self.wires[q + self.row.chain]);
            }
            self.wires[E + l] = top;
        }
        let (mut linear, mut products) = (self.wires[W + l].plus(&self.wires[E + l]), Vec::new());
        if l > 0 {
            let (w, e) = (&self.wires[W + l - 1], &self.wires[E + l - 1]);
            linear.add_unless(&w.plus(e), &self.shown[l - 1]);
            products.push((w.copy(), e.copy()));
        }
        Output { products, linear, out: None }
    }

    /// The outputs of round r, from 1 to ROUNDS, once the replies of the earlier rounds are in.
    pub fn round(&mut self, r: usize) -> Vec<Output> {
        let mut out = Vec::new();
        self.table(0, r, &mut out);
        self.table(1, r, &mut out);
        if r < self.row.chain {
            let q = CHAIN + self.row.chain;
            out.push(self.product(q + r, CHAIN + r, q + r + 1));
        }
        if r <= SCORE_BITS {
            self.column(r - 1, &mut out);
        }
        if r >= FIRST_OPEN {
            out.push(self.open(r - FIRST_OPEN));
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::Layout;

    /// What an unset byte holds depends on the build, and their count does not. Two lists and a pointer fill an output.
    #[test]
    fn an_output_has_no_unset_byte() {
        assert_eq!(size_of::<Output>(), 7 * size_of::<usize>());
    }

    /// The counts by formula are those of the circuit that round builds, and the products are 217 + n_E + carries.
    #[test]
    fn counts_equal_the_circuit() {
        for row in crate::params::ROWS {
            let zeros = |n: usize| (0..n).map(|_| Wire::zero(1)).collect();
            let mut c = Circuit::new(&row, 0, 1, zeros(fair(&row)), zeros(SCORE_BITS * row.active));
            c.shown = vec![vec![0]; SCORE_BITS];
            let mut all = 0;
            for r in 1..=ROUNDS {
                let built = c.round(r);
                assert_eq!(
                    built.len(),
                    crate::engine::message_bits(&row, Layout { blocks: 1, attempts: 1 }, r)
                );
                all += built.iter().map(|p| p.products.len()).sum::<usize>();
            }
            let carried: usize = carries(&row).iter().sum();
            assert_eq!((all, all), (products(&row), 217 + row.chain + carried));
        }
    }
}
