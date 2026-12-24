//! The test circuit. Each row takes one step up a Merkle path by a Poseidon2 permutation, and runs two gates over E.
//! Values pass between rows through a memory: one bus of tuples (address, word of five elements), 13 terms a row.
//! Statement: the prover knows paths of 16 steps to a public root, the first of them from a public leaf.
use crate::expr::*;
use crate::field::*;
use crate::hash::*;

pub const FIRST: usize = 0; // selectors
pub const LAST: usize = 1;
pub const STEP: usize = 2;
const CUR: usize = 0;
const SIB: usize = 9;
const LEFT: usize = 18;
const BIT: usize = 27;
pub const POS: usize = 28;
const GATE: usize = 29; // seven words: a b + c = d and e f = g
const SBOX: usize = 64; // 215 outputs of S-boxes
const ADDR: usize = 279; // with secret wiring: the address of a, and how often each of the six writes is read
pub const MULT: usize = 280;
const DEPTH: usize = 16;

#[derive(Clone)]
pub struct Circuit {
    pub logn: usize,
    pub width: usize,
    pub pubs: Vec<Vec<F>>,
    pub constraints: Vec<Ex>,
    pub terms: Vec<Term>,
    pub rows: Vec<usize>,
    secret: bool,
}
pub struct Forest {
    levels: Vec<Vec<Digest>>,
}
impl Forest {
    pub fn new() -> Forest {
        let mut r = Rng::test(1);
        let mut levels: Vec<Vec<Digest>> =
            vec![(0..1 << DEPTH).map(|_| std::array::from_fn(|_| r.element())).collect()];
        for i in 0..DEPTH {
            let l = levels[i].chunks(2).map(|c| compress(&c[0], &c[1])).collect();
            levels.push(l)
        }
        Forest { levels }
    }
    /// The root, then the first leaf.
    pub fn instance(&self) -> Vec<F> {
        [self.levels[DEPTH][0], self.levels[0][0]].concat()
    }
}
fn address(row: usize, slot: usize) -> usize {
    6 * row + slot
}
impl Circuit {
    /// The paths use the given rows in order, in runs of eight. With secret wiring the first operand is read at a
    /// secret address.
    pub fn new(logn: usize, rows: Vec<usize>, secret: bool) -> Circuit {
        let n = 1 << logn;
        let (addr, from, link, act, end, cont, head, read, mult) = (0, 1, 2, 3, 4, 5, 6, 7, 12);
        let mut pubs = vec![vec![F::ZERO; n]; if secret { 11 } else { 18 }];
        let f = |x: usize| F::new(x as u32);
        for r in 0..n {
            pubs[addr][r] = f(address(r, 0))
        }
        let mut rng = Rng::test(2);
        let mut count = vec![0; 6 * n];
        for (i, &r) in rows.iter().enumerate() {
            pubs[act][r] = F::ONE;
            if i % DEPTH > 0 {
                let a = address(rows[i - 1], 0);
                pubs[link][r] = F::ONE;
                pubs[from][r] = f(a);
                count[a] += 1;
                count[a + 1] += 1
            }
            if i % DEPTH == DEPTH - 1 {
                pubs[end][r] = F::ONE
            }
            if i % 8 == 0 {
                pubs[head][r] = F::ONE
            }
            if i % 8 != 7 {
                pubs[cont][r] = F::ONE
            }
            for k in 0..if secret { 4 } else { 5 } {
                let a = if k == 0 && i > 0 { address(rows[i - 1], 4) } else { earlier(&rows, i, &mut rng) };
                pubs[read + k][r] = f(a);
                count[a] += 1
            }
        }
        if !secret {
            for r in 0..n {
                for k in 0..6 {
                    pubs[mult + k][r] = f(count[address(r, k)])
                }
            }
        }

        let mut c = vec![main(BIT) * (main(BIT) - int(1))];
        let mut x = [int(0); T];
        for i in 0..9 {
            c.push(main(LEFT + i) - main(CUR + i) - main(BIT) * (main(SIB + i) - main(CUR + i)));
            x[i] = main(LEFT + i);
            x[9 + i] = main(CUR + i) + main(SIB + i) - main(LEFT + i)
        }
        let mut k = SBOX;
        rounds(&mut x, |a| {
            c.push(main(k) - a * a * a);
            k += 1;
            main(k - 1)
        });
        let word = |j: usize| Ext::<Ex>(std::array::from_fn(|i| main(GATE + D * j + i)));
        c.extend((word(0) * word(1) + word(2) - word(3)).0);
        c.extend((word(4) * word(5) - word(6)).0);
        for i in 0..9 {
            c.push(public(end) * (x[i] - instance(i)));
            c.push(selector(FIRST) * (main(CUR + i) - instance(9 + i)))
        }
        c.push(public(cont) * (next(POS) - main(POS) - main(POS) - main(BIT)));
        c.push(public(head) * main(POS));

        let term = |count: Ex, a: Ex, v: &[Ex]| {
            let mut tuple = vec![a];
            tuple.extend(v);
            tuple.resize(1 + D, int(0));
            Term { bus: 0, count, tuple }
        };
        let cols = |a: usize, n: usize| (a..a + n).map(main).collect::<Vec<_>>();
        let mut terms = vec![
            term(public(link), public(from), &cols(CUR, 5)),
            term(public(link), public(from) + int(1), &cols(CUR + 5, 4)),
        ];
        let first = if secret { main(ADDR) } else { public(read + 4) };
        for (a, j) in
            [(first, 0), (public(read + 1), 1), (public(read), 2), (public(read + 2), 4), (public(read + 3), 5)]
        {
            terms.push(term(public(act), a, &word(j).0))
        }
        let written =
            [x[..5].to_vec(), x[5..9].to_vec(), cols(SIB, 5), cols(SIB + 5, 4), word(3).0.to_vec(), word(6).0.to_vec()];
        for (k, v) in written.iter().enumerate() {
            terms.push(term(-if secret { main(MULT + k) } else { public(mult + k) }, public(addr) + int(k as i64), v))
        }
        Circuit { logn, width: if secret { MULT + 6 } else { ADDR }, pubs, constraints: c, terms, rows, secret }
    }
    /// A trace, as columns. The seed picks the leaves after the first and the secret addresses. The first step starts
    /// from leaf.
    pub fn trace(&self, t: &Forest, leaf: &[F], seed: u8) -> Vec<Vec<F>> {
        let n = 1 << self.logn;
        let (mut cols, mut rng) = (vec![vec![F::ZERO; n]; self.width], Rng::test(seed));
        let mut memory = vec![E::ZERO; 6 * n];
        let mut count = vec![0u32; 6 * n];
        let step = |cols: &mut Vec<Vec<F>>, r: usize, cur: &[F], sib: &[F], bit: usize| {
            let mut x = [F::ZERO; T];
            for i in 0..9 {
                (x[i], x[9 + i]) = if bit == 1 { (sib[i], cur[i]) } else { (cur[i], sib[i]) };
                cols[CUR + i][r] = cur[i];
                cols[SIB + i][r] = sib[i];
                cols[LEFT + i][r] = x[i]
            }
            cols[BIT][r] = F::new(bit as u32);
            let mut k = SBOX;
            rounds(&mut x, |a| {
                let y = a * a * a;
                cols[k][r] = y;
                k += 1;
                y
            });
            x
        };
        step(&mut cols, 0, &[F::ZERO; 9], &[F::ZERO; 9], 0);
        for c in &mut cols {
            let x = c[0];
            c.fill(x)
        } // idle rows hash zeros
        let (mut at, mut pos) = (0, F::ZERO);
        for (i, &r) in self.rows.iter().enumerate() {
            let level = i % DEPTH;
            if level == 0 {
                at = if i == 0 { 0 } else { rng.below(1 << DEPTH) }
            }
            let (cur, sib) = (if i == 0 { leaf } else { &t.levels[level][at][..] }, &t.levels[level][at ^ 1]);
            let x = step(&mut cols, r, cur, sib, at & 1);
            if i % 8 == 0 {
                pos = F::ZERO
            }
            cols[POS][r] = pos;
            pos = pos + pos + cols[BIT][r];
            at >>= 1;
            let pad = |v: &[F]| E::of(&[v, &[F::ZERO]].concat());
            for (k, v) in [pad(&x[..5]), pad(&x[5..9]), pad(&sib[..5]), pad(&sib[5..])].into_iter().enumerate() {
                memory[address(r, k)] = v
            }
            let public = |c: usize| self.pubs[c][r].value() as usize;
            let first = if self.secret { earlier(&self.rows, i, &mut rng) } else { public(11) };
            let a = [first, public(8), public(7), public(9), public(10)];
            let v = a.map(|a| memory[a]);
            let w = [v[0], v[1], v[2], v[0] * v[1] + v[2], v[3], v[4], v[3] * v[4]];
            for j in 0..7 {
                for l in 0..D {
                    cols[GATE + D * j + l][r] = w[j].0[l]
                }
            }
            memory[address(r, 4)] = w[3];
            memory[address(r, 5)] = w[6];
            for a in a {
                count[a] += 1
            }
            if level > 0 {
                count[public(1)] += 1;
                count[public(1) + 1] += 1
            }
            if self.secret {
                cols[ADDR][r] = F::new(first as u32)
            }
        }
        if self.secret {
            for r in 0..n {
                for k in 0..6 {
                    cols[MULT + k][r] = F::new(count[address(r, k)])
                }
            }
        }
        cols
    }
}
/// An address that is written before the gates of the i-th row run. The first row's digest is read only by its path.
fn earlier(rows: &[usize], i: usize, rng: &mut Rng) -> usize {
    let j = rng.below(i + 1);
    address(rows[j], if j == 0 { 2 + rng.below(2) } else { rng.below(if j == i { 4 } else { 6 }) })
}
/// Sixteen consecutive rows of each column from row r, wrapping around or repeating the last row.
pub fn lanes(cols: &[Vec<F>], r: usize, wrap: bool) -> Vec<V> {
    cols.iter()
        .map(|c| {
            let n = c.len();
            V::from(|k| c[if wrap { (r + k) % n } else { (r + k).min(n - 1) }])
        })
        .collect()
}
