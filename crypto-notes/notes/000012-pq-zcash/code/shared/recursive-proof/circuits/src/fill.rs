//! The honest values of the words that the compiler placed.
use crate::compile::{shift, Compiled, Source};
use crate::program::*;
use prover::field::kmul;

/// The witness of a circuit's parts.
pub trait Inputs {
    /// Variable `index` of the part `name` in copy `copy`. For a relation, index 6 i + j is limb j < 4 of word i,
    /// 6 i + 4 is number i and 6 i + 5 is bit i.
    fn var(&self, name: &str, copy: usize) -> Box<dyn Fn(u32) -> u64 + '_>;
    /// A virtual column of the inner proof's verifier.
    fn column(&self, c: u32) -> u64;
}

/// What the prover keeps of a compiled circuit: which registers fill blocks, and where each word comes from.
pub struct Plan {
    pub owned: Vec<Vec<(u32, u32)>>,
    pub words: Vec<(u32, Source, bool)>,
    pub virtual_blocks: Vec<(u32, u32)>,
    pub first: u32,
    pub copies: u32,
}

impl Plan {
    pub fn new(c: &Compiled, (first, copies): (u32, u32)) -> Plan {
        let owned = c.layouts.iter().map(|l| l.owned.clone()).collect();
        Plan { owned, words: c.words.clone(), virtual_blocks: c.virtual_blocks.clone(), first, copies }
    }

    pub fn to_words(&self) -> Vec<u64> {
        let pairs = |o: &mut Vec<u64>, l: &[(u32, u32)]| {
            o.push(2 * l.len() as u64);
            o.extend(l.iter().flat_map(|p| [p.0 as u64, p.1 as u64]));
        };
        let mut o = vec![self.first as u64, self.copies as u64, self.owned.len() as u64];
        self.owned.iter().for_each(|l| pairs(&mut o, l));
        pairs(&mut o, &self.virtual_blocks);
        o.push(self.words.len() as u64);
        for &(c, s, rep) in &self.words {
            let [k, part, x, j] = match s {
                Source::Var { part, index } => [0, part as u64, index as u64, 0],
                Source::Fresh { part, reg, j } => [1, part as u64, reg as u64, j as u64],
                Source::Reg { part, reg } => [2, part as u64, reg as u64, 0],
                Source::Virtual(x) => [3, 0, x as u64, 0],
            };
            o.extend([c as u64 | k << 32 | (rep as u64) << 36 | j << 40 | part << 48, x]);
        }
        o
    }

    pub fn read(r: &mut Reader) -> Plan {
        let pairs = |r: &mut Reader| r.list().chunks(2).map(|p| (p[0], p[1])).collect::<Vec<_>>();
        let (first, copies) = (r.word() as u32, r.word() as u32);
        let owned = (0..r.word()).map(|_| pairs(r)).collect();
        let virtual_blocks = pairs(r);
        let word = |r: &mut Reader| {
            let (a, x) = (r.word(), r.word() as u32);
            let part = (a >> 48) as u16;
            let s = match a >> 32 & 15 {
                0 => Source::Var { part, index: x },
                1 => Source::Fresh { part, reg: x, j: (a >> 40) as u8 },
                2 => Source::Reg { part, reg: x },
                _ => Source::Virtual(x),
            };
            (a as u32, s, a >> 36 & 1 == 1)
        };
        Plan { owned, words: (0..r.word()).map(|_| word(r)).collect(), virtual_blocks, first, copies }
    }

    /// Calls `set(column, value)` for every word of the parts. Fails with the name of a part whose statement is false.
    pub fn fill(&self, parts: &[Part], inputs: &dyn Inputs, set: &mut dyn FnMut(u32, u64)) -> Result<(), String> {
        let mut fault = Ok(());
        for &(v, b) in &self.virtual_blocks {
            for j in if v >> 20 > 0 { 188..193 } else { 166..188 } {
                set(256 * b + j, inputs.column(256 * v + j));
            }
        }
        for w in &self.words {
            if let Source::Virtual(c) = w.1 {
                set(w.0, inputs.column(c));
            }
        }
        for (i, p) in parts.iter().enumerate() {
            let of = |s: &Source| match *s {
                Source::Var { part, .. } | Source::Fresh { part, .. } | Source::Reg { part, .. } => part as usize == i,
                Source::Virtual(_) => false,
            };
            let mine: Vec<_> = self.words.iter().filter(|w| of(&w.1)).collect();
            if p.kind == Kind::Calls || p.kind == Kind::Whole && mine.is_empty() && self.owned[i].is_empty() {
                continue;
            }
            for copy in 0..if p.repeated { self.copies } else { 1 } {
                let var =
                    if p.kind == Kind::Relation { inputs.var(&p.name, copy as usize) } else { Box::new(|c| inputs.column(c)) };
                let v = p.eval(&var);
                if let Some(z) = p.zeros.iter().position(|&z| v[p.at[z as usize] as usize] != 0) {
                    fault = fault.and(Err(format!("part {}, copy {copy}: term {z} is not zero", p.name)));
                }
                let moved = |c: u32, rep: bool| if rep { shift(c, self.first, copy) } else { c };
                for &&(c, s, rep) in &mine {
                    let x = match s {
                        Source::Var { index, .. } => var(index),
                        Source::Fresh { reg, j, .. } => p.fresh(&v, reg as usize, j as usize),
                        Source::Reg { reg, .. } => v[p.at[reg as usize] as usize],
                        Source::Virtual(_) => unreachable!(),
                    };
                    set(moved(c, rep), x);
                }
                for &(r, b) in &self.owned[i] {
                    block(p, &v, r as usize, moved(256 * b, p.repeated), set);
                }
            }
        }
        fault
    }
}

/// The words of the block that register `r` takes.
fn block(p: &Part, v: &[u64], r: usize, b: u32, set: &mut dyn FnMut(u32, u64)) {
    let a = p.args(r);
    let g = |i: usize| a.get(i).map_or(0, |&s| v[p.at[s as usize] as usize]);
    let out = &v[p.at[r] as usize..p.at[r + 1] as usize];
    let mut run = |word: u32, n: usize, f: &dyn Fn(usize) -> u64| (0..n).for_each(|i| set(b + word + i as u32, f(i)));
    let (ctl, message): (u64, [usize; 2]) = match p.codes[r] {
        Code::Call { len, flags, high } => (control(len, flags, 1 | (high as u64) << 7), [5, 9]),
        Code::Node(flags) => (control(64, flags, 0x19) ^ kmul(g(5), SELECT_SIDE), if g(5) == 1 { [10, 6] } else { [6, 10] }),
        Code::Tri(flags) => (control(64, flags, 7) ^ kmul(g(13), SELECT_1) ^ kmul(g(14), SELECT_2), [5, 9]),
        code => {
            let (x, y, carry) = match code {
                Code::Test(j) => (g(0), 1 << j, 0),
                Code::Alu => (g(0), g(1), g(2)),
                _ => (g(0), g(1), 0),
            };
            let s = x as u128 + y as u128 + carry as u128;
            let w = [x, y, s as u64 ^ x ^ y, (s >> 64) as u64 | carry << 1, x & y];
            return run(188, 5, &|i| w[i]);
        }
    };
    run(166, 2, &|i| [g(0), ctl][i]);
    run(168, 8, &|i| g(message[i / 4] + i % 4));
    run(176, 4, &|i| g(1 + i));
    run(184, 4, &|i| out[i]);
    match p.codes[r] {
        Code::Node(_) => run(180, 4, &|i| g(6 + i)),
        Code::Call { high: false, .. } => {}
        _ => run(180, 4, &|i| out[4 + i]),
    }
}
