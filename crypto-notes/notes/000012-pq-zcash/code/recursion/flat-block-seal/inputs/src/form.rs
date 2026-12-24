//! A gate form of the verifier with advice (Construction 1): which values are committed, the layers, the lengths, and the test of consistency.
//! A committed value is advice with one check wire for each bit. A product sits in the layer above its highest operand bit.
use crate::{call::*, claims::{self, Claim}, trace::*};
use prover::{block::J_OUT, circuit::Circuit, field::F};
use std::collections::{BTreeMap, HashMap};

pub const KAPPA0: usize = 192;

/// A product's layer, whether its factors are swapped so that the first is the left operand, the index of that operand's first bit, and whether this product introduces it.
#[derive(Clone, Copy, Default)]
pub struct Place { pub layer: usize, pub swap: bool, pub chi: usize, pub first: bool }

#[derive(Clone, Copy)]
pub enum Node { Row(usize), Call(usize) }

pub struct GateForm {
    pub t: Trace,
    pub claims: [Claim; 2],
    pub call: Call,
    pub j: usize,
    /// Units are the rows, then the four output words of each call.
    pub committed: Vec<bool>,
    pub height: Vec<usize>,
    pub place: Vec<Vec<Place>>,
    /// Indices used in each layer, by calls and in all.
    pub left_calls: Vec<usize>,
    pub left: Vec<usize>,
    pub order: Vec<Node>,
}

/// The committed string: the first bit and all words in val, the calls' advice bits in adv.
#[derive(Clone)]
pub struct Witness { pub val: Vec<u64>, pub adv: Vec<Vec<u8>> }

struct Deps { products: Vec<Vec<usize>>, linear: Vec<usize> }

impl GateForm {
    pub fn unit(&self, v: u32) -> Option<usize> {
        match self.t.def[v as usize] {
            Def::Row(r) => Some(r),
            Def::Bit(w, _) => self.unit(w),
            Def::Out => Some(self.t.rows.len() + 4 * ((v as usize >> 8) - 1) + (v as usize & 255) - J_OUT),
            _ => None,
        }
    }
    fn units<'a>(&self, f: impl Iterator<Item = &'a Form>) -> Vec<usize> {
        let mut u: Vec<usize> = f.flatten().filter_map(|e| self.unit(e.0)).collect();
        u.sort();
        u.dedup();
        u
    }
    /// Heights from the committed set. Returns whether all layers are within the limit and all wires in flat have height 0.
    fn heights(&mut self, deps: &[Deps], flat: &[usize], limit: usize) -> bool {
        let n = deps.len();
        for u in n..self.height.len() {
            let bits = &self.call.out[64 * ((u - n) % 4)..][..64];
            self.height[u] = if self.committed[u] { 0 } else { bits.iter().map(|o| self.call.height[*o as usize] as usize).max().unwrap() };
        }
        for (r, d) in deps.iter().enumerate() {
            let top = |v: &[usize]| v.iter().map(|u| self.height[*u]).max().unwrap_or(0);
            let layer = d.products.iter().map(|p| 1 + top(p)).max().unwrap_or(0);
            if layer > limit { return false; }
            self.height[r] = if self.committed[r] { 0 } else { layer.max(top(&d.linear)) };
        }
        flat.iter().all(|u| self.height[*u] == 0)
    }
    /// Brings a unit down to the given height: through its operands if it is linear in them, otherwise by committing it.
    fn lower(&mut self, deps: &[Deps], u: usize, to: usize) {
        if self.height[u] <= to { return; }
        if u < deps.len() && deps[u].products.is_empty() {
            for v in deps[u].linear.clone() { self.lower(deps, v, to); }
            self.height[u] = to;
        } else {
            self.committed[u] = true;
            self.height[u] = 0;
        }
    }

    /// Advice in the calls every period bit positions, depth j, and field products in layers up to limit.
    pub fn new(trace: &Trace, period: usize, j: usize, limit: usize) -> GateForm {
        let mut t = trace.clone();
        let claims = claims::build(&mut t, j);
        let n = t.rows.len() + 4 * t.calls.len();
        let mut g = GateForm { t, claims, call: Call::new(period), j, committed: vec![false; n], height: vec![0; n], place: vec![], left_calls: vec![], left: vec![], order: vec![] };
        let deps: Vec<Deps> = g.t.rows.iter().map(|r| Deps { products: r.products.iter().map(|p| g.units([&p.0, &p.1].into_iter())).collect(), linear: g.units(r.squares.iter().chain([&r.rest])) }).collect();
        let flat = g.units(g.t.calls.iter().flatten().chain(g.claims.iter().flat_map(|c| c.wires())));
        g.heights(&deps, &[], usize::MAX);
        for u in &flat { g.lower(&deps, *u, 0); }
        for (r, d) in deps.iter().enumerate() {
            for u in d.products.iter().flatten() { g.lower(&deps, *u, limit - 1); }
            let top = |v: &[usize]| v.iter().map(|u| g.height[*u]).max().unwrap_or(0);
            let h = d.products.iter().map(|p| 1 + top(p)).max().unwrap_or(0).max(top(&d.linear));
            g.height[r] = if g.committed[r] { 0 } else { h };
        }
        for u in (0..n).rev() {
            if g.committed[u] {
                g.committed[u] = false;
                g.committed[u] = !g.heights(&deps, &flat, limit);
            }
        }
        assert!(g.heights(&deps, &flat, limit) && limit <= j && g.call.left.len() <= j && g.claims.iter().all(|c| c.groups() <= 1 << j), "not admissible");
        g.index(&deps);
        let mut seen = (vec![false; deps.len()], vec![false; g.t.calls.len()]);
        for b in 0..g.t.calls.len() { g.visit(Node::Call(b), &mut seen); }
        for r in 0..deps.len() { g.visit(Node::Row(r), &mut seen); }
        g
    }

    /// Gives each left operand its indices. Calls come first, then words of 64 bits, then single bits.
    fn index(&mut self, deps: &[Deps]) {
        let key = |l: usize, f: &Form| (l, f.iter().map(|e| (e.0, e.1 .0)).collect::<Vec<_>>());
        let layer = |p: &[usize]| 1 + p.iter().map(|u| self.height[*u]).max().unwrap_or(0);
        let mut uses = HashMap::new();
        for (r, d) in self.t.rows.iter().zip(deps) {
            for (p, u) in r.products.iter().zip(&d.products) { for f in [&p.0, &p.1] { *uses.entry(key(layer(u), f)).or_insert(0usize) += 1; } }
        }
        self.left_calls = (0..self.j).map(|l| self.t.calls.len() * self.call.left.get(l).unwrap_or(&0)).collect();
        self.left = self.left_calls.iter().map(|n| n.next_multiple_of(64)).collect();
        self.place = deps.iter().map(|d| vec![Place::default(); d.products.len()]).collect();
        let mut at = HashMap::new();
        for bits in [false, true] {
            for (r, d) in deps.iter().enumerate() {
                for (i, (a, b)) in self.t.rows[r].products.iter().enumerate() {
                    let (l, wa, wb) = (layer(&d.products[i]), self.t.width(a), self.t.width(b));
                    if (wa.min(wb) == 1) != bits { continue; }
                    let (ka, kb) = (key(l, a), key(l, b));
                    let swap = if bits { wa > 1 } else if at.contains_key(&ka) || at.contains_key(&kb) { !at.contains_key(&ka) } else { wb * uses[&ka] < wa * uses[&kb] };
                    let (k, w) = if swap { (kb, wb) } else { (ka, wa) };
                    let first = !at.contains_key(&k);
                    if first { at.insert(k.clone(), self.left[l - 1]); self.left[l - 1] += w; }
                    self.place[r][i] = Place { layer: l, swap, chi: at[&k], first };
                }
            }
        }
    }

    fn visit(&mut self, n: Node, seen: &mut (Vec<bool>, Vec<bool>)) {
        let (mark, reads) = match n {
            Node::Row(r) => { let w = &self.t.rows[r]; (&mut seen.0[r], self.units(w.products.iter().flat_map(|p| [&p.0, &p.1]).chain(&w.squares).chain([&w.rest]))) }
            Node::Call(b) => (&mut seen.1[b], self.units(self.t.calls[b].iter())),
        };
        if std::mem::replace(mark, true) { return; }
        for u in reads { let r = self.t.rows.len(); self.visit(if u < r { Node::Row(u) } else { Node::Call((u - r) / 4) }, seen); }
        self.order.push(n);
    }

    /// The committed words with their kind and number of bits.
    pub fn words(&self) -> Vec<(u32, Kind, usize)> {
        (0..self.t.def.len() as u32).filter_map(|v| match self.t.def[v as usize] {
            Def::Input(k) => Some((v, k, 64)),
            Def::Out if self.committed[self.unit(v).unwrap()] => Some((v, Kind::CallOutput, 64)),
            Def::Row(r) if self.committed[r] => Some((v, if self.t.rows[r].monomial { Kind::Monomial } else { Kind::Product }, self.t.rows[r].width.min(64))),
            _ => None,
        }).collect()
    }
    pub fn committed_bits(&self) -> (usize, BTreeMap<Kind, usize>) {
        let mut m = BTreeMap::new();
        for (_, k, n) in self.words() { *m.entry(k).or_insert(0) += n; }
        (1 + self.t.calls.len() * self.call.advice + m.values().sum::<usize>(), m)
    }
    pub fn check_wires(&self) -> usize {
        let rows = self.t.rows.iter().enumerate().filter(|(r, w)| w.out.is_empty() || self.committed[*r]).map(|x| x.1.width).sum::<usize>();
        let outs = self.committed[self.t.rows.len()..].iter().filter(|c| **c).count();
        rows + 64 * outs + self.t.calls.len() * self.call.advice + self.t.zero_bits.iter().map(|z| z.1.count_ones() as usize).sum::<usize>()
    }
    /// Least nu_l, with room for the products of each claim's groups, taken two at a time.
    pub fn nu(&self) -> Vec<u32> {
        let mut g = [self.claims[0].groups(), self.claims[1].groups()];
        (0..self.j).map(|l| {
            let products = g[0] / 2 + g[1] / 2;
            g = g.map(|x| x.div_ceil(2));
            (self.left[l] + KAPPA0 * products).next_power_of_two().trailing_zeros()
        }).collect()
    }

    pub fn call_input(&self, val: &[u64], b: usize) -> [u64; INPUT_WORDS] {
        std::array::from_fn(|i| self.t.eval(val, &self.t.calls[b][i]).0[0])
    }
    /// The string w of the traced run, which must be a run of the same circuit.
    pub fn witness(&self) -> Witness {
        let mut val = vec![0; self.t.def.len()];
        val[self.t.one as usize] = 1;
        for (v, ..) in self.words() { val[v as usize] = self.t.value[v as usize]; }
        let mut wires = vec![];
        let adv = (0..self.t.calls.len()).map(|b| {
            let mut a = vec![0; self.call.advice];
            self.call.run(1, &self.call_input(&self.t.value, b), &mut a, true, &mut wires);
            a
        }).collect();
        Witness { val, adv }
    }
    /// All values derived from w, and the number of check wires that are not zero.
    pub fn derive(&self, w: &Witness) -> (Vec<u64>, usize) {
        let (mut val, mut bad, mut wires) = (w.val.clone(), 0, vec![]);
        let ones = |x: F| x.0.iter().map(|y| y.count_ones() as usize).sum::<usize>();
        for n in &self.order {
            let (out, x, unit): (Vec<u32>, Vec<u64>, usize) = match *n {
                Node::Row(r) => {
                    let x = self.t.eval_row(&val, &self.t.rows[r]);
                    if self.t.rows[r].out.is_empty() { bad += ones(x); }
                    (self.t.rows[r].out.clone(), x.0.to_vec(), r)
                }
                Node::Call(b) => {
                    let (o, k) = self.call.run(val[self.t.one as usize], &self.call_input(&val, b), &mut w.adv[b].clone(), false, &mut wires);
                    bad += k;
                    ((0..4).map(|i| var(b, J_OUT + i)).collect(), o.to_vec(), self.t.rows.len() + 4 * b)
                }
            };
            for (i, v) in out.iter().enumerate() {
                let u = if let Node::Call(_) = n { unit + i } else { unit };
                if self.committed[u] { bad += (val[*v as usize] ^ x[i]).count_ones() as usize } else { val[*v as usize] = x[i] }
            }
        }
        bad += self.t.zero_bits.iter().map(|z| (val[z.0 as usize] & z.1).count_ones() as usize).sum::<usize>();
        (val, bad)
    }
    /// Nonzero check wires, and whether each matrix claim holds.
    pub fn test(&self, w: &Witness, registered: &Circuit) -> (usize, [bool; 2]) {
        let (val, bad) = self.derive(w);
        (bad, claims::hold(&self.t, &val, &self.claims, registered))
    }
    pub fn consistent(&self, w: &Witness, registered: &Circuit) -> bool {
        self.test(w, registered) == (0, [true; 2])
    }
}
