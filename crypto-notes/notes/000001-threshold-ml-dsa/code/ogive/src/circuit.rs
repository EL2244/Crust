//! The circuit of a kit, as a straight-line program on shared bits. It follows from the row alone.
use crate::params::Row;

/// The bits of a threshold of the alias table.
const BITS: usize = 80;
/// The ideal masses of the low part times 2^(80 + g), rounded down, for g = 3 and g = 4.
const EIGHT: [u128; 8] = [
    0x153f391822dbc6d12fd28,
    0x137bca1d0686ce3a9686e,
    0x11ddd2b981969016fb7bb,
    0x106236dd5b287658e4ad4,
    0xf061c8a488d2b9a3cc00,
    0xdc6e65823988f7ad6105,
    0xca22e6da32cd2884ac8c,
    0xb95c1e3ea8bd6e6fbe46,
];
const SIXTEEN: [u128; 16] = [
    0x15b505d5b6f267a708c5e,
    0x14c96c5a8ec525fb56df2,
    0x13e7cff7651eb03b93a9c,
    0x130fc442a7eeec3999641,
    0x1240e16b6e31d420aee21,
    0x117ac40794fb4c0d48156,
    0x10bd0ce3f9f5483d2b536,
    0x100760d6bc5ba4749e072,
    0xf5968936e7a337c1ff9c,
    0xeb2d08122a023b859865,
    0xe1348923f604e78f858c,
    0xd7a841e07d0d07cb3c7f,
    0xce839bbc54dcc726dac9,
    0xc5c231f810bd89e27e4e,
    0xbd5fcf83c86b7a46c360,
    0xb5586cf9890f6298b92b,
];

/// One step of the program, which gives one wire.
pub(crate) enum Op {
    /// Random bit number f.
    Fresh(usize),
    /// The constant 1, as a piece of group 0.
    One,
    /// The piece of a wire that one group holds, with zeros at the other groups.
    Only(usize, usize),
    /// A sum of wires.
    Sum(Vec<usize>),
    /// A gate: a sum of products, for which each party sends a bit.
    Dot(Vec<[usize; 2]>),
}

/// The program, with the layer of each wire.
pub(crate) struct Program {
    pub ops: Vec<Op>,
    pub layer: Vec<usize>,
    /// The numbers of random bits and of layers, and the wire of each gate.
    pub fresh: usize,
    pub layers: usize,
    pub gates: Vec<usize>,
    /// The wires of the masks, low bit first, and of the verdict bits.
    pub masks: Vec<usize>,
    pub verdicts: Vec<usize>,
    /// The empty list of products.
    none: Vec<[usize; 2]>,
}

/// The thresholds and aliases of the low part.
pub(crate) fn alias(g: u32) -> (Vec<u128>, Vec<u128>) {
    let mut n = if g == 3 { EIGHT.to_vec() } else { SIXTEEN.to_vec() };
    let (one, mut sum) = (1u128 << BITS, 0);
    for i in 0..n.len() {
        sum += n[i];
    }
    n[0] += (one << g) - sum;
    let (mut thr, mut other, mut small, mut large) = (vec![0; n.len()], Vec::new(), Vec::new(), Vec::new());
    for i in 0..n.len() {
        other.push(i as u128);
        if n[i] < one { small.push(i) } else { large.push(i) }
    }
    while !small.is_empty() {
        let (s, big) = (small[small.len() - 1], large[large.len() - 1]);
        small.truncate(small.len() - 1);
        large.truncate(large.len() - 1);
        thr[s] = n[s];
        other[s] = big as u128;
        n[big] -= one - n[s];
        if n[big] < one { small.push(big) } else { large.push(big) }
    }
    (thr, other)
}
/// Bit b of each value.
fn column(values: &[u128], b: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..values.len() {
        out.push((values[i] >> b) as u8 & 1);
    }
    out
}
/// The table of size entries that is 1 from index from on and below index to.
fn span(size: usize, from: usize, to: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..size {
        out.push(u8::from(from <= i && i < to));
    }
    out
}
/// The lowest count set bits of m.
fn lowest(m: usize, count: u32) -> usize {
    let (mut rest, mut out) = (m, 0);
    for _ in 0..count {
        out |= rest & rest.wrapping_neg();
        rest &= rest - 1;
    }
    out
}

impl Program {
    fn push(&mut self, op: Op, layer: usize) -> usize {
        self.ops.push(op);
        self.layer.push(layer);
        self.ops.len() - 1
    }
    fn random(&mut self) -> usize {
        self.fresh += 1;
        self.push(Op::Fresh(self.fresh - 1), 0)
    }
    fn randoms(&mut self, count: usize) -> Vec<usize> {
        let mut out = Vec::new();
        for _ in 0..count {
            out.push(self.random());
        }
        out
    }
    fn sum(&mut self, x: &[usize]) -> usize {
        let mut layer = 0;
        for a in 0..x.len() {
            layer = layer.max(self.layer[x[a]]);
        }
        self.push(Op::Sum(x.to_vec()), layer)
    }
    fn dot(&mut self, x: &[[usize; 2]]) -> usize {
        let mut layer = 0;
        for a in 0..x.len() {
            layer = layer.max(self.layer[x[a][0]]).max(self.layer[x[a][1]]);
        }
        self.layers = self.layers.max(layer + 1);
        let wire = self.push(Op::Dot(x.to_vec()), layer + 1);
        self.gates.push(wire);
        wire
    }
    /// 1, then the products of the first 1 to count of count new random bits.
    fn prefixes(&mut self, count: usize) -> Vec<usize> {
        let mut out = vec![0, self.random()];
        for j in 1..count {
            let next = self.random();
            out.push(self.dot(&[[out[j], next]]));
        }
        out
    }
    /// The product of the bits of x that m names, at place m.
    fn monomials(&mut self, x: &[usize]) -> Vec<usize> {
        let mut out = vec![0];
        for m in 1..1usize << x.len() {
            let low = lowest(m, m.count_ones() / 2);
            let wire =
                if low == 0 { x[m.trailing_zeros() as usize] } else { self.dot(&[[out[low], out[m ^ low]]]) };
            out.push(wire);
        }
        out
    }
    /// A public function of the bits behind the monomials, from its values.
    fn table(&mut self, mono: &[usize], values: &[u8]) -> usize {
        let (mut a, mut step, mut terms) = (values.to_vec(), 1, Vec::new());
        while step < a.len() {
            for i in 0..a.len() {
                if i & step != 0 {
                    a[i] ^= a[i ^ step];
                }
            }
            step *= 2;
        }
        for i in 0..a.len() {
            if a[i] == 1 {
                terms.push(mono[i]);
            }
        }
        self.sum(&terms)
    }
    /// The bits of x + y and the last carry, which is the carry out of the top place only if out is set.
    fn adder(&mut self, x: &[usize], y: &[usize], out: bool) -> (Vec<usize>, usize) {
        let mut s = vec![self.sum(&[x[0], y[0]])];
        let mut carry = self.dot(&[[x[0], y[0]]]);
        for j in 1..x.len() {
            s.push(self.sum(&[x[j], y[j], carry]));
            if j < x.len() - 1 || out {
                let both = [self.sum(&[x[j], carry]), self.sum(&[y[j], carry])];
                let product = self.dot(&[both]);
                carry = self.sum(&[product, carry]);
            }
        }
        (s, carry)
    }
    /// Block m of the coin: the bit of the threshold at its first zero, and the product of its eight bits.
    fn block(&mut self, mono: &[usize], thr: &[u128], m: usize) -> (usize, usize) {
        let (prefix, mut terms) = (self.prefixes(8), Vec::new());
        for j in 0..8 {
            let first = self.sum(&[prefix[j], prefix[j + 1]]);
            terms.push([first, self.table(mono, &column(thr, BITS - 1 - 8 * m - j))]);
        }
        (self.dot(&terms), prefix[8])
    }
    /// The bit that keeps the index, with the chance that its threshold names.
    fn coin(&mut self, mono: &[usize], thr: &[u128]) -> usize {
        let (mut values, mut full) = (Vec::new(), Vec::new());
        for m in 0..BITS / 8 {
            let (value, all) = self.block(mono, thr, m);
            values.push(value);
            full.push(all);
        }
        let mut terms = vec![[full[0], values[1]]];
        for m in 1..BITS / 8 - 1 {
            let before = self.dot(&[[terms[m - 1][0], full[m]]]);
            terms.push([before, values[m + 1]]);
        }
        let later = self.dot(&terms);
        self.sum(&[values[0], later])
    }
    /// The g bits of the low part.
    fn low(&mut self, g: usize) -> Vec<usize> {
        let (thr, other) = alias(g as u32);
        let index = self.randoms(g);
        let mono = self.monomials(&index);
        let (keep, mut out) = (self.coin(&mono, &thr), Vec::new());
        for b in 0..g {
            let instead = self.table(&mono, &column(&other, b));
            let differ = self.sum(&[index[b], instead]);
            let kept = self.dot(&[[keep, differ]]);
            out.push(self.sum(&[instead, kept]));
        }
        out
    }
    /// The bits of E + lo.
    fn number(&mut self, g: usize, bits: usize, a: usize) -> Vec<usize> {
        let (low, chain) = (self.low(g), (1 << (bits - g)) - a);
        let run = self.prefixes(chain);
        let (mut out, mut hot) = (Vec::new(), Vec::new());
        for b in 0..g {
            let both = self.dot(&[[low[b], run[chain]]]);
            out.push(self.sum(&[low[b], run[chain], both]));
        }
        for j in 0..chain - 1 {
            hot.push(self.sum(&[run[j], run[j + 1]]));
        }
        hot.push(run[chain - 1]);
        for b in 0..bits - g {
            let mut terms = Vec::new();
            for j in 0..chain {
                if ((j + a) >> b) & 1 == 1 {
                    terms.push(hot[j]);
                }
            }
            out.push(self.sum(&terms));
        }
        out
    }
    /// The bits of the sum of the three masks.
    fn masked(&mut self, bits: usize) -> Vec<usize> {
        self.masks = self.randoms(bits);
        let (masks, mut carry) = (self.masks.clone(), Vec::new());
        for j in 0..bits - 1 {
            let x = [self.push(Op::Only(masks[j], 0), 0), self.push(Op::Only(masks[j], 1), 0)];
            let last = self.push(Op::Only(masks[j], 2), 0);
            let both = [self.sum(&[x[0], last]), self.sum(&[x[1], last])];
            let product = self.dot(&[both]);
            carry.push(self.sum(&[product, last]));
        }
        let mut out = vec![masks[0]];
        out.extend_from_slice(&self.adder(&masks[1..], &carry, false).0);
        out
    }
    /// The tables that are 1 below t + more, or at t alone if point is set, for each t.
    fn tables(&mut self, mono: &[usize], more: usize, point: bool) -> Vec<usize> {
        let mut out = Vec::new();
        for t in 0..mono.len() {
            out.push(self.table(mono, &span(mono.len(), if point { t } else { 0 }, t + more)));
        }
        out
    }

    /// The program of a row of three signers. Wire 0 is the constant 1.
    pub(crate) fn new(row: &Row) -> Self {
        let (g, bits) = (row.g as usize, row.bits as usize);
        let mut p = Self {
            ops: Vec::new(),
            layer: Vec::new(),
            fresh: 0,
            layers: 0,
            gates: Vec::new(),
            masks: Vec::new(),
            verdicts: Vec::new(),
            none: Vec::new(),
        };
        p.push(Op::One, 0);
        let number = p.number(g, bits, row.a as usize);
        let from = p.masked(bits);
        let (to, wrap) = p.adder(&from, &number, true);
        let cut = bits - bits / 2;
        let (fh, fl) = (p.monomials(&from[cut..]), p.monomials(&from[..cut]));
        let (th, tl) = (p.monomials(&to[cut..]), p.monomials(&to[..cut]));
        let under = [p.tables(&fh, 0, false), p.tables(&th, 0, false)];
        let at = [p.tables(&fh, 1, true), p.tables(&th, 1, true)];
        let upto = [p.tables(&fl, 1, false), p.tables(&tl, 0, false)];
        for v in 0..1usize << bits {
            let (high, low) = (v >> cut, v % (1 << cut));
            let inside = p.dot(&[[at[0][high], upto[0][low]], [at[1][high], upto[1][low]]]);
            let bit = p.sum(&[under[0][high], under[1][high], wrap, inside]);
            p.verdicts.push(bit);
        }
        p
    }
    /// The number of gates in a layer.
    pub(crate) fn width(&self, layer: usize) -> usize {
        let mut count = 0;
        for t in 0..self.gates.len() {
            count += usize::from(self.layer[self.gates[t]] == layer);
        }
        count
    }
    /// The products of gate t.
    pub(crate) fn products(&self, t: usize) -> &[[usize; 2]] {
        match &self.ops[self.gates[t]] {
            Op::Dot(x) => x,
            _ => &self.none,
        }
    }
    /// The slots of the relations of one kit: two for each product.
    pub(crate) fn slots(&self) -> usize {
        let mut count = 0;
        for t in 0..self.gates.len() {
            count += 2 * self.products(t).len();
        }
        count
    }
}
