//! The relations of a circuit as op lists, exported from the Lean statements that the mechanical checks look for
//! (`lean/systems/recursive-machine-checks/tools/Parts.lean`), and their meaning on values (`sem` in `LimbTerms.lean`).
use prover::field::{kinv, kmul, F};
use prover::hash::compress64;

/// A linear form over K: (column or symbol, coefficient), sorted, without zeros.
pub type Form = Vec<(u32, u64)>;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Code {
    Var(u32),
    Bit(u32),
    Cst(u64),
    Xor,
    Scale(u64),
    Dot,
    Gate,
    Not,
    IsZero,
    Test(u8),
    Call {
        len: u8,
        flags: u8,
        high: bool,
    },
    Node(u8),
    Alu,
    Ext(u32),
    FDot,
    Bits,
    Digits(u32),
    Bit1(u32),
    Tri(u8),
    And,
    /// Output `j` of the single argument.
    Out(u8),
}

impl Code {
    /// The number of outputs.
    pub fn outputs(self) -> usize {
        match self {
            Code::Call { high: true, .. } | Code::Tri(_) => 8,
            Code::Call { .. } | Code::Node(_) => 4,
            Code::Alu | Code::FDot => 3,
            Code::Bits => 64,
            Code::Digits(_) => 7,
            _ => 1,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// A statement on variables of its own.
    Relation,
    /// The calls of an inner proof's verifier, as rows on virtual columns.
    Calls,
    /// The arithmetic of that verifier; its variables are the virtual columns.
    Pure,
    /// The whole verifier again, which must be found among the rows of the two parts before.
    Whole,
}

/// A sum of products equal to a form.
pub type RawRow = (Vec<(Form, Form)>, Form);

pub struct Part {
    pub name: String,
    pub kind: Kind,
    /// Laid out once, and repeated in every copy.
    pub repeated: bool,
    pub codes: Vec<Code>,
    arg_end: Vec<u32>,
    args: Vec<u32>,
    /// Place of each register's first output in the vector of values.
    pub at: Vec<u32>,
    pub zeros: Vec<u32>,
    pub public: Vec<u32>,
    /// (register, name)
    pub ports: Vec<(u32, u32)>,
    pub rows: Vec<RawRow>,
    pub blocks: Vec<u32>,
    /// The op list as exported, for the advice file.
    pub image: Vec<u64>,
}

pub struct Reader<'a>(pub &'a [u64], pub usize);
impl Reader<'_> {
    pub fn word(&mut self) -> u64 {
        self.1 += 1;
        self.0[self.1 - 1]
    }
    pub fn list(&mut self) -> Vec<u32> {
        (0..self.word()).map(|_| self.word() as u32).collect()
    }
    pub fn form(&mut self) -> Form {
        (0..self.word()).map(|_| (self.word() as u32, self.word())).collect()
    }
}

pub fn words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// Reads the file `p.ID`.
pub fn parse(w: &[u64]) -> Vec<Part> {
    let r = &mut Reader(w, 0);
    let parts = (0..r.word()).map(|_| part(r)).collect();
    assert!(r.1 == w.len(), "words after the last part");
    parts
}

fn part(r: &mut Reader) -> Part {
    let name = r.list().iter().map(|&c| c as u8 as char).collect();
    let kind = [Kind::Relation, Kind::Calls, Kind::Pure, Kind::Whole][r.word() as usize];
    let repeated = r.word() == 1;
    let start = r.1;
    let n = r.word() as usize;
    let (mut codes, mut arg_end, mut args, mut at) = (Vec::with_capacity(n), Vec::with_capacity(n), vec![], vec![0u32]);
    for _ in 0..n {
        let c = r.word();
        let below = |r: &mut Reader, n: u64| Some(r.word()).filter(|&x| x < n).expect("a parameter in range") as u8;
        let code = match c {
            0 => Code::Var(r.word() as u32),
            1 => Code::Bit(r.word() as u32),
            2 => Code::Cst(r.word()),
            3 => Code::Xor,
            4 => Code::Scale(r.word()),
            5 => Code::Dot,
            6 => Code::Gate,
            7 => Code::Not,
            8 => Code::IsZero,
            9 => Code::Test(below(r, 64)),
            10 => Code::Call { len: below(r, 256), flags: below(r, 256), high: r.word() == 1 },
            11 => Code::Node(below(r, 256)),
            12 => Code::Alu,
            13 => Code::Ext(r.word() as u32),
            14 => Code::FDot,
            15 => Code::Bits,
            16 => Code::Digits(r.word() as u32),
            17 => Code::Bit1(r.word() as u32),
            18 => Code::Tri(below(r, 256)),
            19 => Code::And,
            20 => Code::Out(below(r, 256)),
            _ => panic!("no op has the code {c}"),
        };
        if c == 20 {
            args.push(r.word() as u32);
        } else {
            args.extend(r.list());
        }
        codes.push(code);
        arg_end.push(args.len() as u32);
        at.push(at.last().unwrap() + code.outputs() as u32);
    }
    let (zeros, public) = (r.list(), r.list());
    let image = r.0[start..r.1].to_vec();
    let ports = r.list().chunks(2).map(|p| (p[0], p[1])).collect();
    let rows = (0..r.word()).map(|_| ((0..r.word()).map(|_| (r.form(), r.form())).collect(), r.form())).collect();
    Part { name, kind, repeated, codes, arg_end, args, at, zeros, public, ports, rows, blocks: r.list(), image }
}

pub const SELECT_1: u64 = 0x1e << 56;
pub const SELECT_2: u64 = 0x66 << 56;
pub const SELECT_SIDE: u64 = 0x78 << 56;

/// The control word of a call: length, flags and control bits.
pub fn control(len: u8, flags: u8, bits: u64) -> u64 {
    len as u64 | (flags as u64) << 32 | bits << 56
}

/// The file `p.ID` of parts that are relations.
pub fn write(parts: &[Part]) -> Vec<u64> {
    let mut o = vec![parts.len() as u64];
    let list = |o: &mut Vec<u64>, l: &mut dyn ExactSizeIterator<Item = u64>| {
        o.push(l.len() as u64);
        o.extend(l);
    };
    for p in parts {
        assert!(p.kind == Kind::Relation);
        list(&mut o, &mut p.name.bytes().map(u64::from));
        o.extend([0, p.repeated as u64]);
        o.extend(&p.image);
        list(&mut o, &mut p.ports.iter().flat_map(|q| [q.0 as u64, q.1 as u64]).collect::<Vec<_>>().into_iter());
        o.extend([0, 0]);
    }
    o
}

impl Part {
    /// Exchanges the two halves of the message in every call under the constant chaining value cv. Returns how many there are.
    pub fn swap_halves(&mut self, cv: &[u64; 4]) -> usize {
        let (mut at, mut n) = (1, 0);
        for r in 0..self.codes.len() {
            let a = self.args(r).to_vec();
            let head = match self.codes[r] {
                Code::Out(_) => 2,
                Code::Call { .. } => 5,
                Code::Xor
                | Code::Dot
                | Code::Gate
                | Code::Not
                | Code::IsZero
                | Code::Alu
                | Code::FDot
                | Code::Bits
                | Code::And => 2,
                _ => 3,
            };
            if matches!(self.codes[r], Code::Call { .. }) && (0..4).all(|i| self.codes[a[1 + i] as usize] == Code::Cst(cv[i])) {
                let end = self.arg_end[r] as usize;
                self.args[end - 8..end].rotate_left(4);
                self.image[at + head + 5..at + head + 13].rotate_left(4);
                n += 1;
            }
            at += head + a.len();
        }
        n
    }

    pub fn args(&self, r: usize) -> &[u32] {
        &self.args[if r == 0 { 0 } else { self.arg_end[r - 1] as usize }..self.arg_end[r] as usize]
    }

    /// The first op whose rows have their meaning only if an argument is a bit, and where no row makes it one.
    /// These are the side conditions of `symb`.
    pub fn loose_selector(&self) -> Option<usize> {
        let mut bit = vec![false; *self.at.last().unwrap() as usize];
        for (r, &code) in self.codes.iter().enumerate() {
            let (a, o) = (self.args(r), self.at[r] as usize);
            let b = |i: usize| a.get(i).is_some_and(|&s| bit[self.at[s as usize] as usize]);
            let needs: &[usize] = match code {
                Code::Gate => &[1],
                Code::Not => &[0],
                Code::Node(_) => &[5],
                Code::Alu => &[2],
                Code::Tri(_) => &[13, 14],
                _ => &[],
            };
            if !needs.iter().all(|&i| b(i)) {
                return Some(r);
            }
            match code {
                Code::Bit(_) | Code::Bit1(_) | Code::Not | Code::IsZero | Code::Test(_) => bit[o] = true,
                Code::Cst(c) => bit[o] = c < 2,
                Code::Xor => bit[o] = (0..a.len()).all(b),
                Code::Gate => bit[o] = b(0),
                Code::Alu => bit[o + 1] = true,
                Code::Bits | Code::Digits(_) => bit[o..o + code.outputs()].fill(true),
                Code::Out(j) => {
                    let s = a[0] as usize;
                    bit[o] = (j as usize) < self.codes[s].outputs() && bit[self.at[s] as usize + j as usize];
                }
                _ => {}
            }
        }
        None
    }

    /// The values of all registers, for the given values of the variables.
    pub fn eval(&self, var: &dyn Fn(u32) -> u64) -> Vec<u64> {
        let mut v = vec![0u64; *self.at.last().unwrap() as usize];
        let mut x: Vec<u64> = Vec::with_capacity(64);
        for (r, &code) in self.codes.iter().enumerate() {
            let (a, o) = (self.args(r), self.at[r] as usize);
            if let Code::Out(j) = code {
                let s = a[0] as usize;
                v[o] = if (j as usize) < self.codes[s].outputs() { v[self.at[s] as usize + j as usize] } else { 0 };
                continue;
            }
            x.clear();
            x.extend(a.iter().map(|&s| v[self.at[s as usize] as usize]));
            let g = |i: usize| x.get(i).copied().unwrap_or(0);
            let d = |i: usize| [g(i), g(i + 1), g(i + 2), g(i + 3)];
            let call = |p: usize, q: usize, len: u8, flags: u8| {
                let mut m = [0u64; 8];
                m[..4].copy_from_slice(&d(p));
                m[4..].copy_from_slice(&d(q));
                let [lo, hi] = compress64(&d(1), &m, g(0), control(len, flags, 0));
                [lo[0], lo[1], lo[2], lo[3], hi[0], hi[1], hi[2], hi[3]]
            };
            match code {
                Code::Var(i) => v[o] = var(i),
                Code::Bit(i) | Code::Bit1(i) => v[o] = (var(i) == 1) as u64,
                Code::Cst(c) => v[o] = c,
                Code::Xor => v[o] = x.iter().fold(0, |s, y| s ^ y),
                Code::Scale(c) => v[o] = kmul(g(0), c),
                Code::Dot => v[o] = x.chunks(2).fold(0, |s, p| s ^ if p.len() == 2 { kmul(p[0], p[1]) } else { p[0] }),
                Code::Gate => v[o] = if g(1) == 1 { g(0) } else { 0 },
                Code::Not => v[o] = (g(0) != 1) as u64,
                Code::IsZero => v[o] = (g(0) == 0) as u64,
                Code::Test(j) => v[o] = g(0) >> j & 1,
                Code::Call { len, flags, high } => {
                    let n = if high { 8 } else { 4 };
                    v[o..o + n].copy_from_slice(&call(5, 9, len, flags)[..n]);
                }
                Code::Node(flags) => {
                    let (p, q) = if g(5) == 1 { (10, 6) } else { (6, 10) };
                    v[o..o + 4].copy_from_slice(&call(p, q, 64, flags)[..4]);
                }
                Code::Tri(flags) => {
                    v[o..o + 4].copy_from_slice(&call(5, 9, 64, flags)[..4]);
                    v[o + 4..o + 8].copy_from_slice(&d(if g(14) == 1 {
                        9
                    } else if g(13) == 1 {
                        5
                    } else {
                        1
                    }));
                }
                Code::Alu => {
                    let s = g(0) as u128 + g(1) as u128 + (g(2) == 1) as u128;
                    v[o..o + 3].copy_from_slice(&[s as u64, (s >> 64) as u64, g(0) & g(1)]);
                }
                Code::And => v[o] = g(0) & g(1),
                Code::FDot => {
                    let n = x.len() / 6 * 6;
                    let mut s = F([g(n), g(n + 1), g(n + 2)]);
                    for p in x[..n].chunks_exact(6) {
                        s += F([p[0], p[1], p[2]]) * F([p[3], p[4], p[5]]);
                    }
                    v[o..o + 3].copy_from_slice(&s.0);
                }
                Code::Bits => (0..64).for_each(|j| v[o + j] = g(0) >> j & 1),
                Code::Digits(i) => {
                    let [p, q, r] = [0, 1, 2].map(|k| var(i + k) == 1);
                    let y = [p, q, r, if q && r { p } else { r }, q && !r, p && !(q && r), q && r];
                    (0..7).for_each(|j| v[o + j] = y[j] as u64);
                }
                Code::Ext(n) => panic!("part {} calls the function {n}, which no row computes", self.name),
                Code::Out(_) => unreachable!(),
            }
        }
        v
    }

    /// The value of fresh form `j` of register `r`: one of its outputs, or the inverse that a zero test needs.
    pub fn fresh(&self, v: &[u64], r: usize, j: usize) -> u64 {
        if self.codes[r] == Code::IsZero && j == 1 {
            kinv(v[self.at[self.args(r)[0] as usize] as usize])
        } else {
            v[self.at[r] as usize + j]
        }
    }

    /// The places, in Lean's list of terms that must vanish, of those that do not; and the values at the ports.
    pub fn check(&self, var: &dyn Fn(u32) -> u64) -> (Vec<usize>, Vec<u64>) {
        let v = self.eval(var);
        let val = |r: u32| v[self.at[r as usize] as usize];
        ((0..self.zeros.len()).filter(|&i| val(self.zeros[i]) != 0).collect(), self.ports.iter().map(|p| val(p.0)).collect())
    }
}
