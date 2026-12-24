//! Circuits and witnesses from the baseline's builder, in the places of a shape.
use crate::block::{self, moved, Kind, ADVICE_WORDS};
use crate::shape::Shape;
use prover::block::{J_IO, J_M};
use prover::circuit::{Count, Csr, Cx, Mode, NS};
use prover::field::*;
use prover::hash::*;
use prover::verify::{cmul, dot, marg};

/// The glue matrices are the builder's: rep[s] repeats over 2^kb copies, which shift its columns in blocks from tb on.
/// A column is 256 block + word.
#[derive(Clone)]
pub struct Circuit {
    pub sh: Shape,
    pub kb: usize,
    pub tb: usize,
    pub rep: Vec<Csr>,
    pub top: Vec<Csr>,
    pub vk: Dg,
    pub id: u64,
}
pub struct Witness {
    pub w: Vec<u64>,
    pub ab: Vec<Vec<(F, F)>>,
    pub used: usize,
    pub x: [u64; 8],
    pub ok: bool,
}

impl Shape {
    pub fn kind(&self) -> Kind {
        if self.opt.layered {
            Kind::Layered
        } else if self.opt.whole_output {
            Kind::FullWholeOutput
        } else {
            Kind::Full
        }
    }
    /// the first word of a block that glue may read
    pub fn first_glue(&self) -> usize {
        if self.opt.layered {
            ADVICE_WORDS
        } else {
            J_IO
        }
    }
    /// index, as (word, block), of the public word 1
    pub fn one(&self) -> usize {
        self.zb() << self.wb() | if self.opt.layered { moved(J_M) } else { J_M }
    }
}

/// Records the matrices of the gadget code f.
pub fn setup(sh: &Shape, id: u64, f: impl FnOnce(&mut Cx)) -> (Circuit, Count) {
    sh.check();
    let mut c = Cx::new(Mode::Setup, &sh.builder());
    c.id = id;
    f(&mut c);
    let n = c.n.clone();
    let b = c.finish().1.unwrap();
    let mut ci = Circuit { sh: sh.clone(), kb: b.kb, tb: b.tb, rep: b.rep, top: b.top, vk: b.vk, id };
    if sh.opt.layered {
        for e in ci.rep.iter_mut().chain(&mut ci.top).flat_map(|m| &mut m.ent) {
            e.0 = (((e.0 as usize >> 8) + sh.zb()) << 8 | moved(e.0 as usize & 255)) as u32;
        }
        ci.tb += sh.zb() * (ci.kb > 0) as usize;
    }
    if !sh.is_baseline() {
        let w = [&block::matrices(sh.kind()).digest()[..], &sh.encode()].concat();
        ci.vk = w
            .chunks(8)
            .enumerate()
            .fold(ci.vk, |s, (i, c)| h(tweak(T_TR, 11, 1, i as u64), &s, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0))));
    }
    (ci, n)
}
/// Runs the gadget code f on values.
pub fn witness<T>(ci: &Circuit, f: impl FnOnce(&mut Cx) -> T) -> (Witness, T) {
    let (sh, b) = (&ci.sh, ci.sh.builder());
    let mut c = Cx::new(Mode::Witness, &b);
    c.id = ci.id;
    let r = f(&mut c);
    let x = c.finish().0;
    let mut w = Witness { w: x.w, ab: x.ab, used: x.used, x: x.x, ok: x.ok };
    if sh.opt.layered {
        let (from, to) = (b.stride(), sh.stride());
        let mut z = vec![0; to << sh.nb];
        for (o, i) in z[sh.zb() * to..].chunks_mut(to).zip(w.w.chunks(from)).take(w.used) {
            for j in J_IO..b.words() {
                o[moved(j)] = i[j];
            }
        }
        (w.w, w.used) = (z, w.used + sh.zb());
    }
    (w, r)
}

impl Circuit {
    pub fn empty(sh: &Shape) -> Circuit {
        Circuit { sh: sh.clone(), kb: 0, tb: 0, rep: vec![Csr::default(); NS], top: vec![Csr::default(); NS], vk: [0; 4], id: 0 }
    }
    /// first row of top[s]
    pub fn base(&self, s: usize) -> usize {
        self.rep[s].ptr.len() << self.kb
    }
    /// Visits coef er^T M_s entry by entry, as (column, local, value). A local entry stands for the columns
    /// shifted by each copy, with the low factors of er; rh holds its high factors.
    pub fn left(&self, s: usize, coef: F, er: &[F], rh: &[F], mut f: impl FnMut(u32, bool, F)) {
        for n in 0..self.rep[s].ptr.len() {
            let u = coef * rh[n];
            for e in self.rep[s].row(n) {
                f(e.0, e.0 as usize >> 8 >= self.tb, cmul(&e.1, &u));
            }
        }
        for n in 0..self.top[s].ptr.len() {
            let u = coef * er[self.base(s) + n];
            for e in self.top[s].row(n) {
                f(e.0, false, cmul(&e.1, &u));
            }
        }
    }
    /// M_s v for every slot s, where v has entry word[j] blk[b].
    pub fn right(&self, word: &[F], blk: &[F]) -> Right {
        let (g0, kb) = (self.sh.first_glue(), self.kb);
        let cw = self.sh.words - g0;
        let (high, low) = marg(blk, kb);
        let table = |e: &[F]| -> Vec<F> { e.iter().flat_map(|b| word[g0..g0 + cw].iter().map(move |j| *j * *b)).collect() };
        let (shared, single) = (table(&high[..self.sh.cap() >> kb]), table(&blk[..self.tb]));
        let at = |b: usize, v: u32| b * cw + (v as usize & 255) - g0;
        let local = |v: u32| &shared[at(v as usize >> 8 >> kb, v)];
        let rep_row = |row: &[(u32, F)]| {
            let mut s = (F::ZERO, F::ZERO);
            for e in row {
                if e.0 as usize >> 8 < self.tb {
                    s.1 += cmul(&e.1, &single[at(e.0 as usize >> 8, e.0)]);
                } else {
                    s.0 += cmul(&e.1, local(e.0));
                }
            }
            s
        };
        let top_row = |row: &[(u32, F)]| {
            row.iter().fold(F::ZERO, |s, e| {
                let b = e.0 as usize >> 8;
                s + if kb == 0 {
                    cmul(&e.1, local(e.0))
                } else if b < self.tb {
                    cmul(&e.1, &single[at(b, e.0)])
                } else {
                    cmul(&e.1, local(e.0)) * low[b & (low.len() - 1)]
                }
            })
        };
        let rep = self.rep.iter().map(|m| (0..m.ptr.len()).map(|n| rep_row(m.row(n))).collect()).collect();
        let top = self.top.iter().map(|m| (0..m.ptr.len()).map(|n| top_row(m.row(n))).collect()).collect();
        Right { low, rep, top }
    }
}
/// Row r 2^kb + c of the repeated part of slot s is rep[s][r].0 low[c] + rep[s][r].1, and top[s] follows.
#[derive(Default)]
pub struct Right {
    low: Vec<F>,
    rep: Vec<Vec<(F, F)>>,
    top: Vec<Vec<F>>,
}
impl Right {
    pub fn block(kind: Kind, word: &[F], blk: &[F]) -> Right {
        Right { low: vec![F::ONE], rep: vec![vec![]; 3], top: block::right(kind, &[(blk, word)]).into() }
    }
    /// sum over slots of coef[s] <er, M_s v>
    pub fn dot(&self, coef: &[F], er: &[F]) -> F {
        let k = self.low.len();
        let (rh, rl) = marg(er, k.trailing_zeros() as usize);
        let u = dot(&rl, &self.low);
        (0..self.top.len()).fold(F::ZERO, |s, i| {
            let (mut a, mut b) = (Wide::zero(), Wide::zero());
            for (x, e) in self.rep[i].iter().zip(&rh) {
                a.acc(x.0.wide(e));
                b.acc(x.1.wide(e));
            }
            s + coef[i] * (a.red() * u + b.red() + dot(&self.top[i], &er[self.rep[i].len() * k..]))
        })
    }
    /// n += sum over slots of coef[s] M_s v
    pub fn expand(&self, coef: &[F], n: &mut [F]) {
        let k = self.low.len();
        let mut t = vec![(F::ZERO, F::ZERO); self.rep.iter().map(|r| r.len()).max().unwrap()];
        for i in (0..self.top.len()).filter(|i| !coef[*i].is_zero()) {
            for (a, x) in t.iter_mut().zip(&self.rep[i]) {
                a.0 += coef[i] * x.0;
                a.1 += coef[i] * x.1;
            }
            for (a, x) in n[self.rep[i].len() * k..].iter_mut().zip(&self.top[i]) {
                *a += coef[i] * *x;
            }
        }
        for (c, x) in n.chunks_mut(k).zip(&t) {
            for (a, e) in c.iter_mut().zip(&self.low) {
                *a += x.0 * *e + x.1;
            }
        }
    }
}
