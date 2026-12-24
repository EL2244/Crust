//! Chk as a straight-line program on 64-bit words. It is the text of RowVerifier/Blake3Verifier.lean, term for term, so that
//! the check in Lean can match a circuit compiled from it. Names follow that file.
use crate::field::{self, kmul, point, tables, CANTOR, TAU6, W};
use crate::format::*;
use crate::hash::*;
use crate::joint::variable;
use std::cell::RefCell;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Code {
    Var(u32),
    Cst(u64),
    Xor,
    /// times a constant
    Sc(u64),
    /// a sum of products in K, plus an odd last argument
    Dot,
    /// the same in K[y]/(y^3 + y + 1), three limbs to an element
    Fdot,
    /// a keyed call on (counter, key, block); true shows the upper half too
    Call(bool),
    /// a keyed call on (counter, key, bit, current, sibling)
    Node,
    /// sum, carry and AND of (x, y, carry)
    Alu,
    Bits,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    App(Code, Vec<u32>),
    /// output j of a register
    Out(u32, u32),
}

/// What a test is for, with the slot of its key proof.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Check {
    JointGrinding,
    Grinding(usize),
    /// the sum, given the claimed weights
    Sum(usize),
    Roots(usize),
    /// the claimed weights
    Weights(usize),
    Columns(usize),
    Cap(usize),
}

/// Registers that must vanish, what each is for, and the registers of (f, u) for each key proof.
pub struct Text {
    pub ops: Vec<Op>,
    pub zero: Vec<u32>,
    pub check: Vec<Check>,
    pub port: Vec<u32>,
}

/// Which row a lone product takes: Fdot (true) or a pair of Dot. The two settings are for products outside and inside muT.
#[derive(Clone, Copy)]
pub struct Lanes(pub bool, pub bool);

type T = u32;
type E = (T, T);
type Rd = (Vec<E>, E);
type St = (Vec<T>, usize);
type Level = Vec<(E, usize)>;
const Z: T = 0;
const E0: E = (0, 0);
const E1: E = (1, 0);
const HI: u64 = 0xffffffff00000000;
/// the inverse of x
const XINV: u64 = 0x800000000000000d;

fn g(l: &[E], i: usize) -> E {
    l.get(i).copied().unwrap_or(E0)
}
fn es(l: &[T]) -> Vec<E> {
    l.chunks_exact(2).map(|x| (x[0], x[1])).collect()
}
fn zip<A: Copy, B: Copy>(a: &[A], b: &[B]) -> Vec<(A, B)> {
    a.iter().copied().zip(b.iter().copied()).collect()
}
fn sl<A>(l: &[A], a: usize, n: usize) -> &[A] {
    &l[a.min(l.len())..(a + n).min(l.len())]
}
fn coins(q: &[Rd]) -> Vec<E> {
    q.iter().map(|x| x.1).collect()
}
/// groups by key, in order of first appearance
fn by<A>(l: Vec<(usize, A)>) -> Vec<(usize, Vec<A>)> {
    let mut o: Vec<(usize, Vec<A>)> = vec![];
    for (k, x) in l {
        match o.iter_mut().find(|y| y.0 == k) {
            Some(y) => y.1.push(x),
            None => o.push((k, vec![x])),
        }
    }
    o
}

struct Builder<'a> {
    fmt: &'a Format,
    lanes: Lanes,
    count: usize,
    ops: RefCell<Vec<Op>>,
    seen: RefCell<HashMap<Op, T>>,
}

impl Builder<'_> {
    fn op(&self, o: Op) -> T {
        let mut ops = self.ops.borrow_mut();
        *self.seen.borrow_mut().entry(o).or_insert_with_key(|o| {
            ops.push(o.clone());
            ops.len() as T - 1
        })
    }
    fn ap(&self, c: Code, a: Vec<T>) -> T {
        self.op(Op::App(c, a))
    }
    fn out(&self, j: usize, t: T) -> T {
        self.op(Op::Out(j as u32, t))
    }
    fn outs(&self, n: usize, t: T) -> Vec<T> {
        (0..n).map(|j| self.out(j, t)).collect()
    }
    fn c(&self, c: u64) -> T {
        self.ap(Code::Cst(c), vec![])
    }
    fn v(&self, g: usize, j: usize, i: usize) -> T {
        self.ap(Code::Var(variable(g, j, i) as u32), vec![])
    }
    fn vs(&self, g: usize, j: usize, n: usize) -> Vec<T> {
        (0..n).map(|i| self.v(g, j, i)).collect()
    }
    fn x(&self, l: impl IntoIterator<Item = T>) -> T {
        let a: Vec<T> = l.into_iter().filter(|&t| t != Z).collect();
        match a[..] {
            [] => Z,
            [t] => t,
            _ => self.ap(Code::Xor, a),
        }
    }
    fn s(&self, c: u64, a: T) -> T {
        match (c, a) {
            (0, _) | (_, Z) => Z,
            (1, _) => a,
            (_, 1) => self.c(c),
            _ => self.ap(Code::Sc(c), vec![a]),
        }
    }
    fn and(&self, a: T, c: u64) -> T {
        self.out(2, self.ap(Code::Alu, vec![a, self.c(c), Z]))
    }

    // arithmetic of E on limbs
    fn ad(&self, l: &[E]) -> E {
        (self.x(l.iter().map(|e| e.0)), self.x(l.iter().map(|e| e.1)))
    }
    fn ez(&self, e: E) -> E {
        (self.s(W, e.1), self.x([e.0, e.1]))
    }
    fn cm(&self, c: field::E, e: E) -> E {
        let y = self.ez(e);
        (self.x([self.s(c.0, e.0), self.s(c.1, y.0)]), self.x([self.s(c.0, e.1), self.s(c.1, y.1)]))
    }
    fn ck(&self, c: u64, e: E) -> E {
        self.cm(field::E(c, 0), e)
    }
    fn fold3(&self, f: [T; 3]) -> E {
        (self.x([f[0], self.s(W, f[2])]), self.x([f[1], f[2]]))
    }
    fn dot_in(&self, lane: bool, p: &[(E, E)], c: E) -> E {
        let c = p.iter().fold(c, |c, x| {
            if x.0 == E1 {
                self.ad(&[c, x.1])
            } else if x.1 == E1 {
                self.ad(&[c, x.0])
            } else {
                c
            }
        });
        let p = p.iter().copied().filter(|x| ![x.0, x.1].iter().any(|&e| e == E0 || e == E1));
        let (k, p): (Vec<_>, Vec<_>) = p.partition(|x| x.0 .1 == Z);
        let limb = |e: E, i: usize| [e.0, e.1][i];
        let dk = |i, q: &[(E, E)], c| match c == Z && q.iter().all(|x| limb(x.1, i) == Z) {
            true => Z,
            false => self.ap(Code::Dot, q.iter().flat_map(|x| [x.0 .0, limb(x.1, i)]).chain([c]).collect()),
        };
        let de = |i, q: &[(E, E)], c| {
            self.ap(Code::Dot, q.iter().flat_map(|x| [x.0 .0, limb(x.1, i), x.0 .1, limb(self.ez(x.1), i)]).chain([c]).collect())
        };
        let c = k.chunks(8).fold(c, |c, q| (dk(0, q, c.0), dk(1, q, c.1)));
        self.fold3(p.chunks(8).fold([c.0, c.1, Z], |f, q| {
            if q.len() > 4 || p.len() == 1 && lane {
                let t = self.ap(Code::Fdot, q.iter().flat_map(|x| [x.0 .0, x.0 .1, Z, x.1 .0, x.1 .1, Z]).chain(f).collect());
                [self.out(0, t), self.out(1, t), self.out(2, t)]
            } else {
                let c = self.fold3(f);
                [de(0, q, c.0), de(1, q, c.1), Z]
            }
        }))
    }
    fn dot(&self, p: &[(E, E)], c: E) -> E {
        self.dot_in(self.lanes.0, p, c)
    }
    fn mu(&self, a: E, b: E) -> E {
        self.dot(&[(a, b)], E0)
    }
    /// squares of words, three to a row
    fn sqs(&self, l: &[T]) -> Vec<T> {
        let three = |w: &[T]| {
            let a = [w[0], *w.get(1).unwrap_or(&Z), *w.get(2).unwrap_or(&Z)];
            let q = self.ap(Code::Fdot, [a, a].concat());
            [self.out(0, q), self.x([self.out(1, q), self.out(2, q)]), self.out(1, q)][..w.len()].to_vec()
        };
        l.chunks(3).flat_map(three).collect()
    }
    fn cj(&self, e: E, n: usize) -> E {
        let z = tables().z_frob[n % 128];
        (self.x([e.0, self.s(z.0, e.1)]), self.s(z.1, e.1))
    }
    /// level s holds the words of element i squared min(s, n_i) times
    fn lvls(&self, l: Level, n: usize) -> Vec<Level> {
        let mut o = vec![l];
        for s in 0..n {
            let mut v =
                es(&self.sqs(&o[s].iter().filter(|x| s < x.1).flat_map(|x| [x.0 .0, x.0 .1]).collect::<Vec<_>>())).into_iter();
            let next = o[s].iter().map(|x| if s < x.1 { (v.next().unwrap(), x.1) } else { *x }).collect();
            o.push(next);
        }
        o
    }
    fn fr(&self, l: &[Level], i: usize, k: usize) -> E {
        self.cj(l.get(k % 64).and_then(|x| x.get(i)).map_or(E0, |x| x.0), k)
    }
    fn sq_step(&self, r: &[E]) -> Vec<E> {
        let l = self.lvls(r.iter().map(|&e| (e, 1)).collect(), 1);
        (0..r.len()).map(|i| self.fr(&l, i, 1)).collect()
    }
    fn eq(&self, r: &[E]) -> Vec<E> {
        r.iter().fold(vec![E1], |t, &y| {
            let p: Vec<E> = t.iter().map(|&a| self.mu(y, a)).collect();
            t.iter().zip(&p).map(|(&a, &b)| self.ad(&[a, b])).chain(p.iter().copied()).collect()
        })
    }
    fn tn(&self, a: &[E], b: &[E], n: usize) -> Vec<E> {
        a.iter().flat_map(|&y| b.iter().map(move |&x| (y, x))).take(n).map(|x| self.mu(x.0, x.1)).collect()
    }
    fn eq6(&self, r: &[E], n: usize) -> Vec<E> {
        self.tn(&self.eq(&r[3..]), &self.eq(&r[..3]), n)
    }
    fn red(&self, n: usize, mut l: Vec<E>) -> Vec<E> {
        for _ in 0..n {
            l.push(self.mu(l[0], l[1]));
            l.drain(..2);
        }
        l
    }
    fn te(&self, v: &[E], n: usize) -> Vec<E> {
        v.iter().fold(vec![E1], |t, &a| {
            let more: Vec<E> = t.iter().take(n.saturating_sub(t.len())).map(|&y| self.mu(a, y)).collect();
            [t, more].concat()
        })
    }

    // calls
    fn tg(&self, k: u64, n: usize, i: usize) -> T {
        self.c(counter(k, n, i))
    }
    fn hc(&self, t: T, k: &[T], v: &[T], hi: bool) -> Vec<T> {
        let a = [t].iter().chain(k).copied().chain((0..8).map(|i| *v.get(i).unwrap_or(&Z))).collect();
        self.outs(if hi { 8 } else { 4 }, self.ap(Code::Call(hi), a))
    }
    fn absorb(&self, k: u64, nonce: T, hi: bool, v: &[T], s: &St) -> St {
        let last = v.len().div_ceil(8) - 1;
        v.chunks(8).enumerate().fold(s.clone(), |s, (i, b)| {
            let t = self.tg(k, s.1, 0);
            (if i == last { self.hc(self.x([nonce, t]), &s.0[..4], b, hi) } else { self.hc(t, &s.0[..4], b, false) }, s.1 + 1)
        })
    }
    fn run(&self, k: u64, s: St, l: &[(Vec<T>, T, u32)]) -> Vec<St> {
        let mut o = vec![s];
        for m in l {
            o.push(self.absorb(k, m.1, true, &m.0, o.last().unwrap()));
        }
        o.split_off(1)
    }
    fn ground(&self, l: &[(Vec<T>, T, u32)], o: &[St]) -> Vec<T> {
        l.iter().zip(o).flat_map(|(m, s)| [self.and(m.1, HI), self.and(s.0[7], ((1 << m.2) - 1) << 32)]).collect()
    }
    fn more(&self, s: &St, i: usize) -> Vec<T> {
        self.hc(self.tg(SQUEEZE, s.1 - 1, i), &s.0[..4], &[], true)
    }
    fn sqn(&self, s: &St, n: usize) -> Vec<E> {
        es(&(0..n.div_ceil(4)).flat_map(|i| self.more(s, i)).collect::<Vec<_>>())[..n].to_vec()
    }
    fn constant(&self, w: &Word) -> St {
        (w.iter().map(|&x| self.c(x)).collect(), 0)
    }
    fn hd(&self, n: usize) -> St {
        self.absorb(STEP, Z, false, &self.vs(n, 0, 8), &self.constant(&self.fmt.id))
    }
    fn cap(&self, n: usize) -> St {
        (self.vs(n, 1, 4), 1 + self.fmt.shape.cap_steps())
    }
    fn msgs(&self, n: usize) -> Vec<(Vec<T>, T, u32)> {
        let m = self.fmt.shape.messages();
        m.iter().enumerate().map(|(j, x)| (self.vs(n, 2 + j, 2 * x.0), self.v(n, 2 + j, 2 * x.0), x.1)).collect()
    }
    fn amsg(&self, n: usize, j: usize) -> Vec<T> {
        self.vs(n, 100 + j, 2 * self.fmt.shape.joint_messages()[j].0)
    }

    // rounds
    fn r2(&self, r: &[E]) -> Vec<E> {
        r.iter().zip(self.sq_step(r)).map(|(&a, b)| self.ad(&[a, b])).collect()
    }
    fn plain(&self, q: &[Rd], t: E) -> E {
        q.iter().zip(self.r2(&coins(q))).fold(t, |t, (x, y)| self.dot(&[(x.1, t), (y, x.0[1])], x.0[0]))
    }
    /// the weights of the pads of plain rounds, and the product of the coins, times s
    fn pc(&self, r: &[E], s: E) -> (Vec<E>, E) {
        zip(r, &self.r2(r))
            .iter()
            .rev()
            .fold((vec![], s), |a, x| ([vec![a.1, self.mu(a.1, x.1)], a.0].concat(), self.mu(a.1, x.0)))
    }
    fn kern(&self, ga: &[E], gb: &[E], k: usize, l: usize) -> (E, u64) {
        let (mut e, mut c) = (vec![], 0);
        for q in &self.fmt.program.kinds[k] {
            let (p, o) = ((l + q.r as usize) % 64, (l + q.r as usize + 63) % 64);
            if q.m0 >> p & 1 == 1 {
                let on = q.m1 >> p & 1;
                e.extend((q.f & on == 1).then_some(ga[p]));
                e.extend((q.f >> 1 & on == 1).then_some(gb[p]));
                c ^= (q.f >> 2 & on) << p ^ (q.f >> 3 & q.m2 >> o & 1) << o;
            }
        }
        (self.ad(&e), c)
    }
    /// the public part of a row
    fn pu(&self, ga: &[E], gb: &[E], pq: E, u: &[T], row: &[(usize, usize)]) -> E {
        let p = &self.fmt.program;
        let term = |t: &(usize, usize)| {
            if t.0 < p.nw + 4 {
                let q = p.kinds[t.1][0];
                let (f, r) = (q.f / 8, q.r as u64);
                let half = self.and(u[t.0 - p.nw], if f < r { !HI } else { HI });
                self.mu((self.s(if f <= r { 1 << (r - f) } else { XINV }, half), Z), pq)
            } else {
                let q: Vec<_> =
                    (0..64).filter(|l| p.consts[t.0 - p.nw - 4] >> l & 1 == 1).map(|l| self.kern(ga, gb, t.1, l)).collect();
                self.ad(&[self.ck(q.iter().fold(0, |c, x| c ^ x.1), pq)]
                    .into_iter()
                    .chain(q.iter().map(|x| x.0))
                    .collect::<Vec<_>>())
            }
        };
        self.ad(&row.iter().filter(|t| t.0 >= p.nw).map(term).collect::<Vec<_>>())
    }
    fn kap(&self, ga: &[E], gb: &[E], pq: E, er: &[E], k: usize) -> E {
        let q: Vec<_> = (0..64).map(|l| (er[l], self.kern(ga, gb, k, l))).collect();
        let last = (pq, self.ad(&q.iter().map(|x| self.ck(x.1 .1, x.0)).collect::<Vec<_>>()));
        self.dot(&q.iter().map(|x| (x.0, x.1 .0)).chain([last]).collect::<Vec<_>>(), E0)
    }
    fn sw(&self, q: &[Rd], t: E) -> E {
        let m: Vec<E> = q.iter().map(|x| x.0[0]).collect();
        let l = self.lvls(zip(&m, &[1, 2, 4, 8, 16, 32, 0]), 32);
        self.dot(&(0..7).map(|b| (q[b].1, self.fr(&l, b, 1 << b))).collect::<Vec<_>>(), self.ad(&[&[t], &m[..]].concat()))
    }
    /// hints a_i with a_i^(2^n_i) = e_i
    fn roots(&self, e: &[(E, usize)], h: &[E]) -> (Vec<Level>, Vec<T>) {
        let l = self.lvls(e.iter().zip(h).map(|(x, &h)| (if x.1 == 0 { x.0 } else { h }, x.1)).collect(), 32);
        let test = |(i, x): (usize, &(E, usize))| self.ad(&[self.fr(&l, i, x.1), x.0]);
        let z = e.iter().enumerate().filter(|x| x.1 .1 > 0).map(test).flat_map(|e| [e.0, e.1]).collect();
        (l, z)
    }
    fn pp(&self, p: &[E], xi: &[E]) -> Vec<E> {
        let l = self.lvls(p.iter().map(|&e| (e, 63)).collect(), 63);
        (0..128).map(|k| self.red(5, (0..6).map(|j| self.ad(&[xi[j], self.fr(&l, j, 128 - k), E1])).collect())[0]).collect()
    }
    fn psi(&self, pp: &[E], xr: &[E], u: &[E], xi: &[E], tv: &[E], l: &[Level]) -> E {
        let m = self.lvls([tv[6]].iter().chain(u).map(|&e| (e, 63)).collect(), 63);
        let vv = |j: usize, k: usize| self.ad(&[self.cm(tables().tower_root[j][k], xr[j]), E1]);
        let first = |k: usize| {
            let own = (0..u.len()).map(|j| self.ad(&[xi[6 + j], self.fr(&m, 1 + j, 128 - k), E1]));
            let last = if k < 64 { vv(6, k) } else { self.mu(self.ad(&[vv(6, k - 64), xr[6]]), self.fr(&m, 0, 192 - k)) };
            let q = self.red(u.len(), [pp[k]].into_iter().chain(own).chain([last]).collect());
            (q[0], q[1])
        };
        let f: Vec<(E, E)> = (0..128).map(first).collect();
        let f: Vec<E> = (0..64).map(|k| self.dot(&[f[k], f[k + 64]], E0)).collect();
        let level = |f: Vec<E>, j: usize| {
            let high = |k: usize| self.mu(self.ad(&[vv(j, k), xr[j]]), self.fr(l, j, (1 << j) - 1 - k));
            (0..1 << j).map(|k| self.dot(&[(f[k], vv(j, k)), (f[k + (1 << j)], high(k))], E0)).collect()
        };
        (0..6).rev().fold(f, level)[0]
    }
    fn mu_t(&self, ka: &[E], el: &[E], eh: &[E], xi: &[E], r6: E) -> E {
        let (p, n) = (&self.fmt.program, 2 * self.fmt.shape.m);
        let e = self.eq6(&xi[..6], n / 2);
        let e: Vec<E> = zip(&e, &self.tn(&[r6], &e, 999)).iter().flat_map(|x| [self.ad(&[x.0, x.1]), x.1]).collect();
        let h = self.eq(&xi[6..]);
        let terms = p.rows.iter().enumerate().flat_map(|(c, r)| r.iter().filter(|t| t.0 < p.nw).map(move |t| (c, *t)));
        let z = terms.map(|(c, t)| (c / 64, (t.0 / n, (t.1, (c % 64, e[t.0 % n]))))).collect();
        let rows = |l| self.dot_in(self.lanes.1, &by(l).iter().map(|x| (el[x.0], self.ad(&x.1))).collect::<Vec<_>>(), E0);
        let over = |w: &[E], l: Vec<(usize, E)>| self.dot(&l.iter().map(|x| (w[x.0], x.1)).collect::<Vec<_>>(), E0);
        let kinds = |l| over(ka, by(l).into_iter().map(|x| (x.0, rows(x.1))).collect());
        let data = |l| over(&h, by(l).into_iter().map(|x| (x.0, kinds(x.1))).collect());
        over(eh, by(z).into_iter().map(|x| (x.0, data(x.1))).collect())
    }
    fn ip8(&self, h: &[E], l: &[E], y: &[E], n: usize) -> Vec<(E, E)> {
        (0..n).map(|a| (g(h, a), self.dot(&zip(l, sl(y, 8 * a, 8)), E0))).collect()
    }

    // columns
    fn pos(&self, ps: &[T], j: usize) -> Vec<T> {
        let (d, o) = (self.fmt.shape.d, j / 8 * 2);
        let k = ((1 << d) - 1) * 0x1000100010001;
        let b = self.ap(Code::Bits, vec![self.x([self.and(ps[o], k), self.s(256, self.and(ps[o + 1], k))])]);
        (0..d).map(|i| self.out(16 * (j % 4) + 8 * (j / 4 % 2) + i, b)).collect()
    }
    fn ix(&self, b: &[T], j: usize, l: usize) -> T {
        let d = self.fmt.shape.d;
        self.x([self.tg(if l == 0 { COLUMN } else { NODE }, l, j << (d - l))]
            .into_iter()
            .chain((0..d - l).map(|i| self.s(1 << i, b[l + i]))))
    }
    fn col(&self, n: usize, j: usize) -> Vec<T> {
        self.vs(n, 200 + j, 2 * self.fmt.shape.w + 6)
    }
    fn top(&self, n: usize, b: &[T], j: usize) -> Vec<T> {
        let (cl, i) = (self.col(n, j), self.ix(b, j, 0));
        let leaf = self.hc(self.x([i, self.c(1 << 32)]), &self.hc(i, &self.vs(n, 0, 4), &cl[..8], false), &cl[8..], false);
        (0..self.fmt.shape.d).fold(leaf, |k, l| {
            let sibling = (0..4).map(|i| self.v(n, 300 + j, 4 * l + i)).collect();
            self.outs(4, self.ap(Code::Node, [vec![self.ix(b, j, l + 1)], self.hd(n).0, vec![b[l]], k, sibling].concat()))
        })
    }
    #[allow(clippy::too_many_arguments)]
    fn col_t(&self, yg: &[E], rw: &[E], zc: &[Vec<E>], mm: E, b: &[T], j: usize, cl: &[E]) -> E {
        let s = &self.fmt.shape;
        let at = |q: usize| {
            [self.c(point(j << s.d >> q))].into_iter().chain((0..s.d.saturating_sub(q)).map(move |i| self.s(CANTOR[i], b[q + i])))
        };
        let xf: Vec<E> = (0..7).map(|q| (self.x(at(q)), Z)).collect();
        let (xl, xh) = (self.te(&xf[..3], 8), self.te(&xf[3..], s.k1().div_ceil(8)));
        let weight = |i: usize| self.dot(&xl.iter().zip(zc).map(|(&x, z)| (x, z[i])).collect::<Vec<_>>(), rw[i]);
        let p = self
            .ip8(&xh, &xl, yg, xh.len())
            .into_iter()
            .chain((0..s.w + 2).map(|i| (weight(i), cl[i])))
            .chain([(mm, cl[s.w + 2])]);
        self.dot(&p.collect::<Vec<_>>(), E0)
    }

    /// The arithmetic of one key proof: q its rounds, a its part of the joint run. Gives tests, and the weights of the rows.
    fn arith(&self, n: usize, ta: &[E], q: &[Rd], a: &[Rd], pp: &[E]) -> (Vec<T>, Vec<E>) {
        let sh = &self.fmt.shape;
        let (lr, m) = (sh.lr(), sh.m);
        let (u, h1, h2) = (&self.vs(n, 0, 8)[4..], es(&self.vs(n, 98, 24)), es(&self.vs(n, 99, 10)));
        let co = |i: usize, n: usize| coins(&q[i..i + n]);
        let (rh, s, r, sg, uu) = (co(1, 9), co(10, 6), co(17, 7), co(24, 7), co(31, lr));
        let (ab, nn, y) = (&q[16], &q[31 + lr], &q[32 + lr].0[sh.h()..]);
        let mut ta = ta.to_vec();
        ta[6] = (self.c(TAU6.0), self.c(TAU6.1));
        let rh2 = self.sq_step(&rh);
        let y1: Vec<E> = (0..9).flat_map(|j| [self.ad(&[ta[j], rh[j]]), self.ad(&[ta[j], rh2[j]])]).collect();
        let (t2, ya) = (self.sq_step(&[ab.1])[0], self.ad(&[ab.0[1], ab.1]));
        let t = self.dot(&zip(&y1, &q[1..10].iter().flat_map(|x| x.0.clone()).collect::<Vec<_>>()), E0);
        let t = self.dot(&[(ab.0[0], ya), (t2, ab.0[1])], self.plain(&q[10..16], t));
        let (l, h) = (self.eq(&s[..3]), self.eq(&s[3..]));
        let pq = self.mu(l[7], h[7]);
        let ga: Vec<E> =
            self.tn(&h, &self.tn(&[ab.1], &l, 999), 999).iter().enumerate().map(|(i, &x)| self.ck(1 << i, x)).collect();
        let gb = self.tn(&h, &self.tn(&[t2], &l, 999), 999);
        let (el, eh) = (self.eq6(&rh[..6], 999), self.eq(&rh[6..]));
        let public = |z: &[Vec<(usize, usize)>]| {
            self.dot(&zip(&el, &z.iter().map(|r| self.pu(&ga, &gb, pq, u, r)).collect::<Vec<_>>()), E0)
        };
        let t = self.dot(&zip(&eh, &self.fmt.program.rows.chunks(64).map(public).collect::<Vec<_>>()), t);
        let t = self.plain(&q[31..31 + lr], self.sw(&q[24..31], self.plain(&q[17..24], t)));
        let b2 = self.sq_step(&[nn.1])[0];
        let t = self.dot(&[(nn.1, nn.0[1]), (b2, self.dot(&[(nn.1, nn.0[2])], t))], nn.0[0]);

        // pads
        let w3 = self.pc(&r, E1);
        let (w2, w1) = (self.pc(&s, w3.1), self.pc(&uu, E1));
        let rw = self.tn(&[nn.1], &self.eq(&uu), sh.w);
        let class = |k: usize, l: &[E]| l.iter().map(|&e| (k, e)).collect::<Vec<_>>();
        let pads = [
            class(0, &w1.0),
            class(1, &y1),
            class(0, &w2.0),
            class(0, &w3.0),
            class(2, &[ya, self.ad(&[ab.0[0], t2]), E1]),
            class(0, &[E1; 7]),
            class(0, &sg),
        ];
        let place = |(i, x): (usize, (usize, E))| {
            let (i, j) = (i + 1, sh.ns() - 2 - i);
            (
                3 * if i < 1 + 2 * lr {
                    0
                } else if i < m {
                    1
                } else {
                    2 + j / m
                } + x.0,
                (x.1, y[j % m]),
            )
        };
        let outer = [&[E1, w1.1], &rw[..]].concat();
        let group = |x: &(usize, Vec<(E, E)>)| (self.mu(g(&outer, x.0 / 3), [E1, w2.1, w3.1][x.0 % 3]), self.dot(&x.1, E0));
        let t =
            self.dot(&by(pads.concat().into_iter().enumerate().map(place).collect()).iter().map(group).collect::<Vec<_>>(), t);

        // the joint run
        let (p, xi) = (coins(&a[..6]), coins(&a[13..]));
        let b: Vec<&Rd> = a[6..13].iter().rev().collect();
        let (a6, bm, n6) = (&b[6].0, b.iter().map(|x| *x.0.last().unwrap()).collect::<Vec<E>>(), [1, 2, 4, 8, 16, 32]);
        let ip = self.dot(&self.ip8(&self.eq(&p[3..]), &self.eq(&p[..3]), y, m.div_ceil(8)), E0);
        let z1 = self.dot(&[(ip, self.mu(nn.1, a6[0]))], self.plain(&a[..6], t));
        let f = self.roots(&[zip(&bm, &n6), zip(&sg, &n6)].concat(), &h1);
        let root = |i: usize, o: usize, last: E| if i < 6 { self.fr(&f.0, o + i, 0) } else { self.cj(last, 64) };
        let t =
            self.dot(&(0..7).map(|i| (b[i].1, root(i, 0, a6[1]))).collect::<Vec<_>>(), self.ad(&[&[a6[0]], &bm[..]].concat()));
        let tv: Vec<E> = (0..7).map(|i| self.mu(b[i].1, root(i, 6, sg[6]))).collect();
        let f2 = self.roots(&zip(&tv, &[0, 1, 3, 7, 15, 31]), &[&[E0], &h2[..]].concat());
        let er = self.eq6(&r[..6], 999);
        let ka: Vec<E> = (0..self.fmt.program.kinds.len()).map(|k| self.kap(&ga, &gb, pq, &er, k)).collect();
        let xr: Vec<E> = (0..7).map(|j| self.ad(&[r[(j + 3) % 7], E1])).collect();
        let z2 =
            self.dot(&[(self.psi(pp, &xr, &uu, &xi, &tv, &f2.0), self.mu_t(&ka, &el, &eh, &xi, r[6]))], self.plain(&a[13..], t));
        ([vec![z1.0, z1.1], f.1, f2.1, vec![z2.0, z2.1]].concat(), [&rw[..], &[b2, E1]].concat())
    }

    fn row(&self, joint: &[St], pp: &[E], n: usize, o: &[St]) -> Vec<T> {
        let (s, m, coin) = (&self.fmt.shape, self.msgs(n), |s: &St| (s.0[4], s.0[5]));
        let q: Vec<Rd> = m.iter().zip(o).map(|(m, s)| (es(&m.0), coin(s))).collect();
        let a: Vec<Rd> = joint.iter().enumerate().map(|(j, s)| (es(&self.amsg(n, j)), coin(s))).collect();
        let y = self.arith(n, &self.sqn(&o[0], 9), &q, &a, pp);
        let mm = (joint[joint.len() - 1].0[0], joint[joint.len() - 1].0[1]);
        let yg: Vec<E> = (0..s.k1()).map(|i| self.dot(&[(mm, q[0].0[i])], g(&q[q.len() - 1].0, i))).collect();
        let sd = self.sqn(&self.cap(n), 2 * s.r + 2);
        let powers = |e: &[E]| (0..s.w + 1).fold(vec![self.mu(mm, e[0])], |z, i| [&z[..], &[self.mu(e[1], z[i])]].concat());
        let zc: Vec<Vec<E>> = sd.chunks(2).map(powers).collect();
        let ps = self.more(&o[o.len() - 1], 0);
        let b: Vec<Vec<T>> = (0..s.t).map(|j| self.pos(&ps, j)).collect();
        let columns = (0..s.t).map(|j| self.col_t(&yg, &y.1, &zc, mm, &b[j], j, &es(&self.col(n, j)))).flat_map(|e| [e.0, e.1]);
        let cap = self.absorb(STEP, Z, false, &(0..s.t).flat_map(|j| self.top(n, &b[j], j)).collect::<Vec<_>>(), &self.hd(n));
        [self.ground(&m, o), y.0, columns.collect(), self.cap(n).0.iter().zip(cap.0).map(|(&a, b)| self.x([a, b])).collect()]
            .concat()
    }

    fn stm(&self) -> (Vec<T>, Vec<T>) {
        let count = self.count;
        let o: Vec<Vec<St>> = (0..count).map(|n| self.run(STEP, self.cap(n), &self.msgs(n))).collect();
        let message =
            |(j, x): (usize, &(usize, u32))| ((0..count).flat_map(|n| self.amsg(n, j)).collect(), self.v(count, 0, j), x.1);
        let jm: Vec<_> = self.fmt.shape.joint_messages().iter().enumerate().map(message).collect();
        let last: Vec<T> = o.iter().flat_map(|x| [&x[x.len() - 1].0[..4], &[Z; 4]].concat()).collect();
        let joint = self.run(JOINT, self.absorb(JOINT, Z, false, &last, &self.constant(&self.fmt.joint_id(count))), &jm);
        let k: Vec<E> = joint.iter().map(|s| (s.0[4], s.0[5])).collect();
        let pp = self.pp(&k[..6], &k[13..]);
        let zero = self.ground(&jm, &joint).into_iter().chain((0..count).flat_map(|n| self.row(&joint, &pp, n, &o[n]))).collect();
        (zero, (0..count).flat_map(|n| self.vs(n, 0, 8)).collect())
    }
}

impl Text {
    /// Chk on count key proofs.
    pub fn new(fmt: &Format, count: usize, lanes: Lanes) -> Text {
        let b = Builder { fmt, lanes, count, ops: Default::default(), seen: Default::default() };
        assert_eq!((b.c(0), b.c(1)), (0, 1));
        let (mut zero, mut port) = b.stm();
        // keep the registers that are read
        let all = b.ops.into_inner();
        let mut name = vec![u32::MAX; all.len()];
        zero.iter().chain(&port).for_each(|&r| name[r as usize] = 0);
        for (r, o) in all.iter().enumerate().rev() {
            if name[r] == 0 {
                match o {
                    Op::App(_, a) => a.iter().for_each(|&x| name[x as usize] = 0),
                    Op::Out(_, x) => name[*x as usize] = 0,
                }
            }
        }
        let mut ops = vec![];
        for (r, o) in all.into_iter().enumerate() {
            if name[r] == 0 {
                name[r] = ops.len() as u32;
                ops.push(match o {
                    Op::App(c, a) => Op::App(c, a.iter().map(|&x| name[x as usize]).collect()),
                    Op::Out(j, x) => Op::Out(j, name[x as usize]),
                });
            }
        }
        zero.iter_mut().chain(&mut port).for_each(|r| *r = name[*r as usize]);
        let s = &fmt.shape;
        let slot = |n| {
            use Check::*;
            [
                (Grinding(n), 2 * s.messages().len()),
                (Sum(n), 2),
                (Roots(n), 34),
                (Weights(n), 2),
                (Columns(n), 2 * s.t),
                (Cap(n), 4),
            ]
        };
        let check = [(Check::JointGrinding, 2 * s.joint_messages().len())].into_iter().chain((0..count).flat_map(slot));
        let check: Vec<Check> = check.flat_map(|(c, n)| vec![c; n]).collect();
        assert_eq!(check.len(), zero.len());
        Text { ops, zero, check, port }
    }

    /// The op list, the tests and the ports under the names first, first + 1, .., as tools/Advice.lean of
    /// lean/systems/recursive-machine-checks writes them (putProg). Tests for which keep is false are left out.
    pub fn image(&self, first: u64, keep: impl Fn(Check) -> bool) -> Vec<u64> {
        let mut o = vec![self.ops.len() as u64];
        let list = |o: &mut Vec<u64>, l: Vec<u64>| o.extend([l.len() as u64].into_iter().chain(l));
        for op in &self.ops {
            match op {
                Op::Out(j, r) => o.extend([20, *j as u64, *r as u64]),
                Op::App(c, a) => {
                    o.extend(match *c {
                        Code::Var(i) => vec![0, i as u64],
                        Code::Cst(c) => vec![2, c],
                        Code::Xor => vec![3],
                        Code::Sc(c) => vec![4, c],
                        Code::Dot => vec![5],
                        Code::Call(hi) => vec![10, 64, 27, hi as u64],
                        Code::Node => vec![11, 27],
                        Code::Alu => vec![12],
                        Code::Fdot => vec![14],
                        Code::Bits => vec![15],
                    });
                    list(&mut o, a.iter().map(|&r| r as u64).collect());
                }
            }
        }
        list(&mut o, self.zero.iter().zip(&self.check).filter(|x| keep(*x.1)).map(|x| *x.0 as u64).collect());
        list(&mut o, vec![]);
        list(&mut o, self.port.iter().zip(first..).flat_map(|(&r, n)| [r as u64, n]).collect());
        o
    }

    /// Runs the text on values, and returns the places in the list of tests that do not vanish.
    pub fn failures(&self, var: &[u64]) -> Vec<usize> {
        let mut val: Vec<Vec<u64>> = Vec::with_capacity(self.ops.len());
        for o in &self.ops {
            val.push(match o {
                Op::Out(j, r) => vec![val[*r as usize][*j as usize]],
                Op::App(c, a) => meaning(*c, &a.iter().map(|&r| val[r as usize][0]).collect::<Vec<_>>(), var),
            });
        }
        (0..self.zero.len()).filter(|&i| val[self.zero[i] as usize][0] != 0).collect()
    }
}

/// the outputs of one operation (sem in LedgerRules/LimbTerms.lean)
pub fn meaning(c: Code, x: &[u64], var: &[u64]) -> Vec<u64> {
    let word = |o: usize| -> Word { x[o..o + 4].try_into().unwrap() };
    match c {
        Code::Var(i) => vec![var[i as usize]],
        Code::Cst(c) => vec![c],
        Code::Xor => vec![x.iter().fold(0, |s, y| s ^ y)],
        Code::Sc(c) => vec![kmul(x[0], c)],
        Code::Dot => vec![x.chunks(2).fold(0, |s, p| s ^ if p.len() == 2 { kmul(p[0], p[1]) } else { p[0] })],
        Code::Fdot => x.chunks(6).fold(vec![0; 3], |s, p| match *p {
            [a, b, c, d, e, f] => vec![
                s[0] ^ kmul(a, d) ^ kmul(b, f) ^ kmul(c, e),
                s[1] ^ kmul(a, e) ^ kmul(b, d ^ f) ^ kmul(c, e ^ f),
                s[2] ^ kmul(a, f) ^ kmul(b, e) ^ kmul(c, d ^ f),
            ],
            _ => s.iter().zip(p).map(|(s, y)| s ^ y).collect(),
        }),
        Code::Call(hi) => compress(&word(1), &pair(&word(5), &word(9)), x[0], KEYED)[..if hi { 8 } else { 4 }].to_vec(),
        Code::Node => {
            let m = if x[5] == 1 { pair(&word(10), &word(6)) } else { pair(&word(6), &word(10)) };
            compress(&word(1), &m, x[0], KEYED)[..4].to_vec()
        }
        Code::Alu => {
            let s = x[0] as u128 + x[1] as u128 + (x[2] == 1) as u128;
            vec![s as u64, (s >> 64) as u64, x[0] & x[1]]
        }
        Code::Bits => (0..64).map(|j| x[0] >> j & 1).collect(),
    }
}
