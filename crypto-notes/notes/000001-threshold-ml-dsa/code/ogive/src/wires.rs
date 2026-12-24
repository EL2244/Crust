//! A party's two pieces of each wire of the circuit, for all kits of a pool side by side: kit n is bit n mod 8 of byte
//! n / 8. Side 0 is the group that the party leads, and side 1 the group that it holds.
use crate::circuit::Op;
use crate::circuit::Program;
use crate::link::Link;
use crate::pool::Kit;
use crate::wipe::Wiped;
use nunatak::params::LANES;
use nunatak::proof::Shape;

pub(crate) struct Wires {
    pub program: Program,
    /// The groups of the two sides, and the bytes of a piece.
    groups: [usize; 2],
    w: usize,
    values: Wiped<Vec<u8>>,
    /// The random bits and the bits eta of the gates, for each side.
    fresh: [Wiped<Vec<u8>>; 2],
    blinds: [Wiped<Vec<u8>>; 2],
}

impl Wires {
    pub(crate) fn new(program: Program, at: usize, kits: usize, links: &[Link]) -> Self {
        let w = kits / 8;
        let (random, gates) = (program.fresh * w, program.gates.len() * w);
        Self {
            groups: [at, (at + 2) % 3],
            w,
            values: Wiped::new(vec![0; 2 * w * program.ops.len()]),
            fresh: [links[0].stream(b"pool/bit").stream(random), links[1].stream(b"pool/bit").stream(random)],
            blinds: [
                links[0].stream(b"pool/blind").stream(gates),
                links[1].stream(b"pool/blind").stream(gates),
            ],
            program,
        }
    }
    /// The number of kits.
    pub(crate) fn count(&self) -> usize {
        8 * self.w
    }
    /// Where a piece starts.
    fn at(&self, wire: usize, side: usize) -> usize {
        (2 * wire + side) * self.w
    }
    /// Adds a piece of wire x to that of a later wire.
    fn add(&mut self, wire: usize, x: usize, side: usize) {
        let (to, from, w) = (self.at(wire, side), self.at(x, side), self.w);
        let (before, after) = self.values.0.split_at_mut(to);
        for b in 0..w {
            after[b] ^= before[from + b];
        }
    }
    /// One piece of a wire that needs no message.
    fn linear(&mut self, wire: usize, side: usize) {
        let (to, w) = (self.at(wire, side), self.w);
        let terms = match &self.program.ops[wire] {
            Op::Fresh(f) => {
                self.values.0[to..to + w].copy_from_slice(&self.fresh[side].0[f * w..f * w + w]);
                Vec::new()
            }
            Op::One => {
                self.values.0[to..to + w].fill(if self.groups[side] == 0 { 255 } else { 0 });
                Vec::new()
            }
            Op::Only(x, g) => vec![*x; usize::from(self.groups[side] == *g)],
            Op::Sum(x) => x.clone(),
            Op::Dot(_) => Vec::new(),
        };
        for a in 0..terms.len() {
            self.add(wire, terms[a], side);
        }
    }
    /// Both pieces of the wires of a layer that need no message, once both pieces of its gates stand.
    pub(crate) fn settle(&mut self, layer: usize) {
        for wire in 0..self.program.ops.len() {
            if self.program.layer[wire] == layer {
                self.linear(wire, 0);
                self.linear(wire, 1);
            }
        }
    }
    /// The bits that the party sends for gate t.
    fn term(&self, t: usize, out: &mut [u8]) {
        let (w, v, list) = (self.w, &self.values.0, self.program.products(t));
        for b in 0..w {
            out[b] = self.blinds[0].0[t * w + b] ^ self.blinds[1].0[t * w + b];
        }
        for a in 0..list.len() {
            let (x, xh) = (self.at(list[a][0], 0), self.at(list[a][0], 1));
            let (y, yh) = (self.at(list[a][1], 0), self.at(list[a][1], 1));
            for b in 0..w {
                out[b] ^= (v[x + b] & (v[y + b] ^ v[yh + b])) ^ (v[xh + b] & v[y + b]);
            }
        }
    }
    /// Bytes of the message of a layer.
    pub(crate) fn len(&self, layer: usize) -> usize {
        self.program.width(layer) * self.w
    }
    /// The bits that the party sends in a layer, by gate.
    pub(crate) fn terms(&self, layer: usize) -> Wiped<Vec<u8>> {
        let (mut out, mut at) = (Wiped::new(vec![0; self.len(layer)]), 0);
        for t in 0..self.program.gates.len() {
            if self.program.layer[self.program.gates[t]] == layer {
                self.term(t, &mut out.0[at..at + self.w]);
                at += self.w;
            }
        }
        out
    }
    /// Keeps the bits of a layer as the pieces of its gates on one side.
    pub(crate) fn keep(&mut self, layer: usize, side: usize, bits: &[u8]) {
        let (mut at, w) = (0, self.w);
        for t in 0..self.program.gates.len() {
            let wire = self.program.gates[t];
            if self.program.layer[wire] == layer {
                let to = self.at(wire, side);
                self.values.0[to..to + w].copy_from_slice(&bits[at..at + w]);
                at += w;
            }
        }
    }
    /// The pieces of all gates on one side, by gate: all bits that the leader of this group sent.
    pub(crate) fn sent(&self, side: usize) -> Wiped<Vec<u8>> {
        let w = self.w;
        let mut out = Wiped::new(vec![0; self.program.gates.len() * w]);
        for t in 0..self.program.gates.len() {
            let from = self.at(self.program.gates[t], side);
            out.0[t * w..t * w + w].copy_from_slice(&self.values.0[from..from + w]);
        }
        out
    }
    fn bit(&self, wire: usize, side: usize, n: usize) -> u8 {
        (self.values.0[self.at(wire, side) + n / 8] >> (n % 8)) & 1
    }

    /// The shape of a lane: the gates of one kit after another.
    pub(crate) fn shape(&self) -> Shape {
        let mut products = Vec::new();
        for _ in 0..8 * self.w / LANES {
            for t in 0..self.program.gates.len() {
                products.push(2 * self.program.products(t).len() as u32);
            }
        }
        Shape { products }
    }
    /// The kit at place m of the tables, which go lane by lane. Kit n lies in lane n mod 16.
    fn kit_at(&self, m: usize) -> usize {
        let rows = 8 * self.w / LANES;
        LANES * (m % rows) + m / rows
    }
    /// The factors on one side: x then y of each product for the first verifier (turn 0), and y then x for the second.
    pub(crate) fn factors(&self, side: usize, turn: usize) -> Wiped<Vec<u8>> {
        let mut out = Wiped::new(Vec::with_capacity(8 * self.w * self.program.slots()));
        for m in 0..8 * self.w {
            let n = self.kit_at(m);
            for t in 0..self.program.gates.len() {
                let list = self.program.products(t);
                for a in 0..list.len() {
                    out.0.push(self.bit(list[a][turn], side, n));
                    out.0.push(self.bit(list[a][1 - turn], side, n));
                }
            }
        }
        out
    }
    /// The linear term of gate t at kit n: eta for the first verifier, which reads side 0, and eta, the sent bit and
    /// the products of its own pieces for the second, which reads side 1.
    fn rest(&self, side: usize, t: usize, n: usize) -> u8 {
        let mut x = (self.blinds[side].0[t * self.w + n / 8] >> (n % 8)) & 1;
        if side == 1 {
            let list = self.program.products(t);
            x ^= self.bit(self.program.gates[t], 1, n);
            for a in 0..list.len() {
                x ^= self.bit(list[a][0], 1, n) & self.bit(list[a][1], 1, n);
            }
        }
        x
    }
    pub(crate) fn rests(&self, side: usize) -> Wiped<Vec<u8>> {
        let mut out = Wiped::new(Vec::with_capacity(8 * self.w * self.program.gates.len()));
        for m in 0..8 * self.w {
            for t in 0..self.program.gates.len() {
                out.0.push(self.rest(side, t, self.kit_at(m)));
            }
        }
        out
    }
    /// The number whose bits are the pieces of these wires at kit n.
    fn gather(&self, wires: &[usize], side: usize, n: usize) -> u128 {
        let mut x = 0;
        for v in 0..wires.len() {
            x |= u128::from(self.bit(wires[v], side, n)) << v;
        }
        x
    }
    /// The kits, once all layers are settled.
    pub(crate) fn kits(&self) -> Wiped<Vec<Kit>> {
        let mut out = Wiped::new(Vec::with_capacity(8 * self.w));
        for n in 0..8 * self.w {
            let (masks, bits) = (&self.program.masks, &self.program.verdicts);
            out.0.push(Kit {
                mask: [self.gather(masks, 0, n) as u8, self.gather(masks, 1, n) as u8],
                bits: [self.gather(bits, 0, n), self.gather(bits, 1, n)],
            });
        }
        out
    }
}
