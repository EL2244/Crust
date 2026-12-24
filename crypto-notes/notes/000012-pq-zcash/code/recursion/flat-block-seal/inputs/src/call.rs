//! One BLAKE3 call as a list of XOR and AND gates, with advice every `period` bit positions.
use prover::hash::{GI, IV, LF, SCHED};
use std::collections::HashMap;

pub const ZERO: u32 = 0;
pub const ONE: u32 = 1;
/// Input wires follow the constants: key (4 words), message (8), counter (1).
pub const INPUT_WORDS: usize = 13;
pub const FIRST: usize = 2 + 64 * INPUT_WORDS;

#[derive(Clone, Copy)]
pub enum Gate {
    Xor(u32, u32),
    And(u32, u32),
    /// A committed bit. Its check wire is the sum of this wire and the named one.
    Advice(u32),
}

pub struct Call {
    pub gates: Vec<Gate>,
    pub out: Vec<u32>,
    pub height: Vec<u8>,
    pub advice: usize,
    pub ands: usize,
    /// Number of distinct first operands in layers 1, 2, ...
    pub left: Vec<usize>,
    /// For each AND gate: index of its first operand in its layer, and whether it is the first gate to use it.
    pub chi: Vec<(u32, bool)>,
}

type Word = [u32; 32];

impl Call {
    fn gate(&mut self, g: Gate, h: u8) -> u32 {
        self.gates.push(g);
        self.height.push(h);
        self.height.len() as u32 - 1
    }
    fn h(&self, a: u32, b: u32) -> u8 {
        self.height[a as usize].max(self.height[b as usize])
    }
    fn xor(&mut self, a: u32, b: u32) -> u32 {
        if a == ZERO || b == ZERO { a + b } else { self.gate(Gate::Xor(a, b), self.h(a, b)) }
    }
    fn and(&mut self, a: u32, b: u32) -> u32 {
        if a == ZERO || b == ZERO { ZERO } else { self.gate(Gate::And(a, b), self.h(a, b) + 1) }
    }
    fn advise(&mut self, a: u32) -> u32 {
        if a == ZERO { ZERO } else { self.gate(Gate::Advice(a), 0) }
    }
    fn add(&mut self, x: &Word, y: &Word, period: usize) -> Word {
        let mut c = ZERO;
        std::array::from_fn(|i| {
            let a = self.xor(x[i], c);
            let z = self.xor(a, y[i]);
            if i < 31 {
                let b = self.xor(y[i], c);
                let g = self.and(a, b);
                c = self.xor(g, c);
                if (i + 1) % period == 0 {
                    c = self.advise(c);
                }
            }
            z
        })
    }
    /// (x + y) rotated right by r. A bit that lands in a lower plane becomes advice, unless only outputs read it.
    fn xor_rot(&mut self, x: &Word, y: &Word, r: usize, period: usize, last: bool) -> Word {
        std::array::from_fn(|i| {
            let z = self.xor(x[(i + r) % 32], y[(i + r) % 32]);
            if !last && (i + r) % period > i % period { self.advise(z) } else { z }
        })
    }

    pub fn new(period: usize) -> Call {
        let mut c = Call { gates: vec![], out: vec![], height: vec![0; FIRST], advice: 0, ands: 0, left: vec![], chi: vec![] };
        let input = |q: usize| -> Word { std::array::from_fn(|i| (2 + 32 * q + i) as u32) };
        let constant = |k: u32| -> Word { std::array::from_fn(|i| if k >> i & 1 == 1 { ONE } else { ZERO }) };
        let mut v: Vec<Word> = (0..8).map(input).collect();
        v.extend(IV[..4].iter().map(|k| constant(*k)));
        v.extend([input(24), input(25), constant(LF as u32), constant((LF >> 32) as u32)]);
        for r in 0..7 {
            for g in 0..8 {
                let [a, b, cc, d] = GI[g];
                for half in 0..2 {
                    let s = c.add(&v[a], &v[b], period);
                    v[a] = c.add(&s, &input(8 + SCHED[r][2 * g + half]), period);
                    v[d] = c.xor_rot(&v[d], &v[a], [16, 8][half], period, false);
                    v[cc] = c.add(&v[cc], &v[d], period);
                    v[b] = c.xor_rot(&v[b], &v[cc], [12, 7][half], period, r == 6 && g >= 4 && half == 1);
                }
            }
        }
        for i in 0..256 {
            let o = c.xor(v[i / 32][i % 32], v[8 + i / 32][i % 32]);
            c.out.push(o);
        }
        let mut seen = HashMap::new();
        for (i, g) in c.gates.iter().enumerate() {
            match *g {
                Gate::And(a, _) => {
                    let l = c.height[FIRST + i] as usize;
                    c.left.resize(c.left.len().max(l), 0);
                    let fresh = !seen.contains_key(&(l, a));
                    if fresh {
                        seen.insert((l, a), c.left[l - 1] as u32);
                        c.left[l - 1] += 1;
                    }
                    c.chi.push((seen[&(l, a)], fresh));
                    c.ands += 1;
                }
                Gate::Advice(_) => c.advice += 1,
                _ => {}
            }
        }
        c
    }

    /// Evaluates all wires into v. With fill, the advice is written; otherwise it is read. Returns the outputs and the number of nonzero check wires.
    pub fn run(&self, one: u64, input: &[u64; INPUT_WORDS], adv: &mut [u8], fill: bool, v: &mut Vec<u8>) -> ([u64; 4], usize) {
        v.clear();
        v.extend([0, one as u8]);
        v.extend((0..64 * INPUT_WORDS).map(|i| (input[i / 64] >> (i % 64) & 1) as u8));
        let (mut k, mut bad) = (0, 0);
        for g in &self.gates {
            let x = match *g {
                Gate::Xor(a, b) => v[a as usize] ^ v[b as usize],
                Gate::And(a, b) => v[a as usize] & v[b as usize],
                Gate::Advice(a) => {
                    if fill {
                        adv[k] = v[a as usize];
                    }
                    bad += (adv[k] ^ v[a as usize]) as usize;
                    k += 1;
                    adv[k - 1]
                }
            };
            v.push(x);
        }
        (std::array::from_fn(|w| (0..64).fold(0, |s, i| s | (v[self.out[64 * w + i] as usize] as u64) << i)), bad)
    }
}
