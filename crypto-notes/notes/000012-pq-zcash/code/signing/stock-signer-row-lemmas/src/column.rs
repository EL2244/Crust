//! Form X, product constraints: the last column of E is NTT(-2^13 t1) (Lemma R).
use mldsa::native::Q;
use prover::field::F;
use prover::product::{Leaf, Xl};
use prover::product_rows::{ex, ix, prim, pw};
use prover::region::Region;
use std::collections::HashMap;

/// A digit: its lowest bit, its width, and for each group of 64 integers the first plane and the first product of bits.
type Digit = (usize, usize, [[u32; 2]; 4]);
/// Four integers, side by side in the 32-bit parts of an exponent.
type Limbs = [i64; 4];

/// 256 integers in planes; integer 64u + l is at bit l of the words first[u] + b.
#[derive(Clone)]
struct Var {
    first: [u32; 4],
    bits: usize,
    digits: Vec<Digit>,
}

impl Var {
    /// Cuts existing planes into digits, and commits the products of the bits of each digit.
    fn over(r: &mut Region, first: [u32; 4], bits: usize, count: usize) -> Var {
        let mut low = 0;
        let mut digits = vec![];
        for i in 0..count {
            let n = bits / count + (i < bits % count) as usize;
            let at = first.map(|w| {
                let (w, o) = (w + low as u32, r.io.len() as u32);
                for (x, y) in [(w, w + 1), (w, w + 2), (w + 1, w + 2), (o, w + 2)].into_iter().take([0, 0, 1, 4][n]) {
                    let (x, y) = (r.id(x), r.id(y));
                    r.and(x, y, 0);
                }
                [w, o]
            });
            digits.push((low, n, at));
            low += n;
        }
        Var { first, bits, digits }
    }

    fn fresh(r: &mut Region, bits: usize, count: usize) -> Var {
        let first = std::array::from_fn(|_| {
            let w = r.io.len() as u32;
            for _ in 0..bits {
                r.word(false);
            }
            w
        });
        Var::over(r, first, bits, count)
    }

    fn read(&self, w: &[u64], p: usize) -> i64 {
        (0..self.bits).map(|b| ((w[self.first[p / 64] as usize + b] >> (p % 64) & 1) as i64) << b).sum()
    }

    fn write(&self, w: &mut [u64], p: usize, v: i64) {
        for b in 0..self.bits {
            let x = &mut w[self.first[p / 64] as usize + b];
            *x = *x & !(1 << (p % 64)) | ((v >> b & 1) as u64) << (p % 64);
        }
    }
}

/// Two levels of butterflies: m[l][u] holds the weights of input u in the four outputs of constraint l.
fn butterflies(stage: usize) -> Vec<[Limbs; 4]> {
    let column = |l: usize, u: usize| {
        let mut a = [0; 4];
        a[u] = 1;
        for h in [2, 1] {
            for j in (0..4).filter(|j| j & h == 0) {
                let t = a[j | h] * pw(1753, ex(ix(stage, 64 * j + l), 2 * stage + 2 - h) / 2) % Q;
                (a[j], a[j | h]) = ((a[j] + t) % Q, (a[j] + Q - t) % Q);
            }
        }
        a
    };
    (0..64).map(|l| std::array::from_fn(|u| column(l, u))).collect()
}

/// Where output j of constraint l of a stage is stored.
fn target(stage: usize, j: usize, l: usize) -> usize {
    (0..256).find(|p| ix((stage + 1).min(3), *p) == ix(stage, 64 * j + l)).unwrap()
}

struct Poly {
    /// t1, then the outputs of the first three stages
    input: Vec<Var>,
    entry: Var,
    quotient: Var,
}

pub struct Column {
    mask: i64,
    m: Vec<Vec<[Limbs; 4]>>,
    to: Vec<Vec<usize>>,
    polys: Vec<Poly>,
}

struct Tables {
    powers: Vec<F>,
    known: HashMap<Vec<Limbs>, u32>,
}

impl Tables {
    fn new() -> Tables {
        let g = prim(3);
        let row = |i: usize| (0..256).scan(F::ONE, move |s, _| Some(std::mem::replace(s, *s * g.frob(8 * i))));
        Tables { powers: (0..16).flat_map(row).collect(), known: HashMap::new() }
    }

    fn power(&self, e: &Limbs) -> F {
        (0..16).fold(F::ONE, |s, i| s * self.powers[256 * i + (e[i / 4] >> (8 * (i % 4)) & 255) as usize])
    }

    /// A factor of 64 constraints. Constraint l reads the digit of integer at(l), and raises g to value(l, digit).
    fn lookup(&mut self, x: &mut Xl, d: &Digit, at: impl Fn(usize) -> usize, value: impl Fn(usize, i64) -> Limbs) -> Leaf {
        let mut lanes = vec![];
        for l in 0..64 {
            let e: Vec<Limbs> = (0..1 << d.1).map(|y| value(l, y)).collect();
            assert!(e.iter().flatten().all(|v| (0..1 << 31).contains(v)));
            let id = match self.known.get(&e) {
                Some(id) => *id,
                None => {
                    let id = x.table(&e.iter().map(|v| self.power(v)).collect::<Vec<_>>());
                    self.known.insert(e, id);
                    id
                }
            };
            lanes.push(((at(l) / 64) as u8, (at(l) % 64) as u8, id));
        }
        Leaf::D(x.class(d.1 as u8, lanes), d.2)
    }
}

fn limb(j: usize, v: i64) -> Limbs {
    std::array::from_fn(|i| if i == j { v } else { 0 })
}

/// One group of 64 product constraints, with at most 40 lookups on each side.
fn push(x: &mut Xl, sides: [Vec<Leaf>; 2]) {
    let one = x.one();
    let mut gates = [[Leaf::Z; 9]; 10];
    for (s, side) in sides.iter().enumerate() {
        assert!(side.len() <= 40);
        for j in 0..5 {
            let part = side.chunks(8).nth(j);
            gates[s + 2 * j] = std::array::from_fn(|i| match part {
                Some(p) if i < 8 => *p.get(i).unwrap_or(&one),
                None if i == 8 => one,
                _ => Leaf::Z,
            });
        }
    }
    x.rows.push(gates);
}

impl Column {
    /// The reduced table entry of digit value y, at bit sh of input u, in constraint l of a stage.
    fn entry(&self, stage: usize, l: usize, u: usize, sh: usize, y: i64) -> Limbs {
        let scale = if stage == 0 { Q - (1 << 13) } else { 1 };
        let add = if stage == 3 && u == 0 && sh == 0 { self.mask } else { 0 };
        self.m[stage][l][u].map(|c| (((y << sh) * scale + add) % Q * c) % Q)
    }

    /// The four sums of constraint l, where digit picks the value of each digit.
    fn sums(&self, stage: usize, l: usize, v: &Var, digit: impl Fn(usize, &Digit) -> Vec<i64>) -> Limbs {
        let mut s = [0; 4];
        for u in 0..4 {
            for d in &v.digits {
                let e: Vec<Limbs> = digit(u, d).iter().map(|y| self.entry(stage, l, u, d.0, *y)).collect();
                for j in 0..4 {
                    s[j] += e.iter().map(|x| x[j]).max().unwrap();
                }
            }
        }
        s
    }

    /// t1[i] and e[i] are the first planes of t1 and of the last column of E in row i; mask is N_7.
    pub fn new(r: &mut Region, t1: &[[u32; 4]], e: &[[u32; 4]], mask: i64) -> Column {
        let to = (0..4).map(|s| (0..256).map(|p| target(s, p / 64, p % 64)).collect()).collect();
        let mut c = Column { mask, m: (0..4).map(butterflies).collect(), to, polys: vec![] };
        assert!(c.m[3].iter().all(|m| m[0] == [1; 4]));
        let (mut x, mut t) = (r.x.take().unwrap(), Tables::new());
        for (t1, e) in t1.iter().zip(e) {
            let mut input = vec![Var::over(r, *t1, 10, 4)];
            let (entry, quotient) = (Var::over(r, *e, 23, 8), Var::fresh(r, 6, 2));
            for s in 0..4 {
                let (v, mut left, mut right) = (input[s].clone(), vec![], vec![]);
                for u in 0..4 {
                    for d in &v.digits {
                        left.push(t.lookup(&mut x, d, |l| 64 * u + l, |l, y| c.entry(s, l, u, d.0, y)));
                    }
                }
                let most = (0..64).flat_map(|l| c.sums(s, l, &v, |_, d| (0..1 << d.1).collect())).max().unwrap();
                assert!(most < 40 * Q);
                if s < 3 {
                    input.push(Var::fresh(r, 64 - most.leading_zeros() as usize, 10));
                }
                for j in 0..4 {
                    let at = |l: usize| c.to[s][64 * j + l];
                    if s < 3 {
                        for d in &input[s + 1].digits {
                            right.push(t.lookup(&mut x, d, at, |_, y| limb(j, y << d.0)));
                        }
                    } else {
                        for d in &entry.digits {
                            let flip = mask >> d.0 & (1 << d.1) - 1;
                            right.push(t.lookup(&mut x, d, at, |_, y| limb(j, (y ^ flip) << d.0)));
                        }
                        for d in &quotient.digits {
                            right.push(t.lookup(&mut x, d, at, |_, y| limb(j, (y << d.0) * Q)));
                        }
                    }
                }
                push(&mut x, [left, right]);
            }
            c.polys.push(Poly { input, entry, quotient });
        }
        r.x = Some(x);
        c
    }

    /// Fills the sums and quotients, given t1 and E.
    pub fn fill(&self, w: &mut [u64]) {
        for p in &self.polys {
            for s in 0..4 {
                let v = &p.input[s];
                let x: Vec<i64> = (0..256).map(|i| v.read(w, i)).collect();
                for l in 0..64 {
                    let sums = self.sums(s, l, v, |u, d| vec![x[64 * u + l] >> d.0 & (1 << d.1) - 1]);
                    for j in 0..4 {
                        let at = self.to[s][64 * j + l];
                        if s < 3 {
                            p.input[s + 1].write(w, at, sums[j]);
                        } else {
                            let k = (sums[j] - (p.entry.read(w, at) ^ self.mask)) / Q;
                            p.quotient.write(w, at, k);
                        }
                    }
                }
            }
        }
    }
}
