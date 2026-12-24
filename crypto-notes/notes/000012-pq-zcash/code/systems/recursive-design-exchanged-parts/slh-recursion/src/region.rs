//! One copy of the region: SHA-256 on words that hold two 32-bit halves, row for row as in Lean's RegionBitRows.
use crate::fips205::K;
use crate::route::runs;
use prover::region::{Region, N};
use std::collections::BTreeMap;

/// 32 bits: bit i is the sum of bit i + offset of the word, over the entries (word, offset, mask) with i in the mask. Word 0 is all ones.
#[derive(Clone, Default, PartialEq)]
struct X(Vec<(u32, u8, u32)>);
impl X {
    fn new(v: impl IntoIterator<Item = (u32, u8, u32)>) -> X {
        let mut m = BTreeMap::new();
        v.into_iter().for_each(|(w, o, k)| *m.entry((w, if w == 0 { 0 } else { o % 64 })).or_insert(0) ^= k);
        X(m.into_iter().filter(|e| e.1 != 0).map(|((w, o), k)| (w, o, k)).collect())
    }
    fn h(w: u32, o: u8) -> X {
        X(vec![(w, o, (!0u64 >> o) as u32)])
    }
    fn k(c: u32) -> X {
        X::new([(0, 0, c)])
    }
    fn x(&self, b: &X) -> X {
        X::new(self.0.iter().chain(&b.0).copied())
    }
    fn sr(&self, n: u8) -> X {
        X::new(self.0.iter().map(|e| (e.0, e.1 + n, e.2 >> n)))
    }
    fn sl(&self, n: u8) -> X {
        X::new(self.0.iter().map(|e| (e.0, e.1 + 64 - n, e.2 << n)))
    }
    fn rr(&self, n: u8) -> X {
        self.sr(n).x(&self.sl(32 - n))
    }
    fn m(&self, c: u32) -> X {
        X::new(self.0.iter().map(|e| (e.0, e.1, e.2 & c)))
    }
}
/// 64 bits: the sum of masked words, rotated left.
#[derive(Clone, Default)]
struct Y(Vec<(u32, u64, u8)>);
impl Y {
    fn new(v: impl IntoIterator<Item = (u32, u64, u8)>) -> Y {
        let mut m = BTreeMap::new();
        for (w, k, r) in v {
            let (k, r) = if w == 0 { (k.rotate_left(r as u32), 0) } else { (k, r % 64) };
            *m.entry((w, r)).or_insert(0) ^= k;
        }
        Y(m.into_iter().filter(|e| e.1 != 0).map(|((w, r), k)| (w, k, r)).collect())
    }
    fn w(w: u32) -> Y {
        Y(vec![(w, !0, 0)])
    }
    fn k(c: u64) -> Y {
        Y::new([(0, c, 0)])
    }
    fn x(&self, b: &Y) -> Y {
        Y::new(self.0.iter().chain(&b.0).copied())
    }
    /// bit i of w, at the places in m
    fn bc(w: u32, i: u8, m: u64) -> Y {
        Y::new((0..64).filter(|j| m >> j & 1 == 1).map(|j| (w, 1 << i, j + 64 - i)))
    }
    fn cat(high: &X, low: &X) -> Y {
        let at = |x: &X, l: u8| x.0.iter().map(|e| (e.0, (e.2 as u64).rotate_left(e.1 as u32), l + 64 - e.1)).collect::<Vec<_>>();
        Y::new([at(low, 0), at(high, 32)].concat())
    }
}
/// A value in each half: low, high.
#[derive(Clone, Default)]
struct P([X; 2]);
impl P {
    fn of(f: impl Fn(usize) -> X) -> P {
        P([f(0), f(1)])
    }
    fn word(w: u32) -> P {
        P([X::h(w, 0), X::h(w, 32)])
    }
    fn k(c: u32) -> P {
        P::of(|_| X::k(c))
    }
    fn map(&self, f: impl Fn(&X) -> X) -> P {
        P::of(|l| f(&self.0[l]))
    }
    fn x(&self, b: &P) -> P {
        P::of(|l| self.0[l].x(&b.0[l]))
    }
    fn y(&self) -> Y {
        Y::cat(&self.0[1], &self.0[0])
    }
    fn zero(&self) -> bool {
        self.0[0].0.is_empty()
    }
    fn big(&self, r: [u8; 3]) -> P {
        self.map(|a| a.rr(r[0]).x(&a.rr(r[1])).x(&a.rr(r[2])))
    }
    fn s0(&self) -> P {
        self.map(|a| a.rr(7).x(&a.rr(18)).x(&a.sr(3)))
    }
    fn s1(&self) -> P {
        self.map(|a| a.rr(17).x(&a.rr(19)).x(&a.sr(10)))
    }
}
type St = [P; 8];

/// How a row sets its word, from forms that end at these places in the list of leaves.
#[derive(Clone, Copy)]
enum Op {
    /// sums in both halves
    Add(u32, [u32; 2]),
    /// the same, to halves (word, shift) of two words
    Out([(u32, u8); 2], [u32; 2]),
    /// a & b ^ c
    And(u32, [u32; 3]),
}
pub const COPIES: usize = 28;
/// The values of a word in all copies.
pub type Lanes = [u64; 32];
/// Numbers of the words that glue reads.
pub const SEED: usize = 1;
pub const TREE: usize = 5;
pub const SIGNED: usize = 6;
pub const CALLS: usize = 43;
pub const PAIRS: usize = 417;
pub const RUNS: usize = 753;

pub struct Sha {
    pub region: Region,
    /// the word behind each number
    pub io: Vec<u32>,
    /// (first number, length) of each run
    pub runs: Vec<(usize, usize)>,
    /// the word that each row sets
    pub sets: Vec<u32>,
    ops: Vec<(u32, Op)>,
    leaves: Vec<(u32, u64, u8)>,
    /// where the steps start and end among the ops
    steps: (usize, usize),
}
impl Sha {
    fn node(&mut self, y: &Y) -> N {
        self.region.sum(y.0.clone())
    }
    fn op(&mut self, forms: &[&Y], f: impl Fn(&[u32]) -> Op) {
        let start = self.leaves.len() as u32;
        let mut end = |y: &&Y| {
            self.leaves.extend(&y.0);
            self.leaves.len() as u32
        };
        let ends: Vec<u32> = forms.iter().map(&mut end).collect();
        self.ops.push((start, f(&ends)));
    }
    fn row(&mut self, a: N, b: &Y, c: &Y, o: u32) {
        let (b, c) = (self.node(b), self.node(c));
        self.region.row(a, b, c);
        self.sets.push(o);
    }
    fn sum_row(&mut self, o: &P, a: &P, b: &P, w: u32) {
        let (ob, t) = (o.x(b), o.x(b).x(a));
        let n = self.node(&ob.map(|x| x.m(0x7fffffff)).y());
        self.row(n, &o.x(a).y(), &t.map(|t| t.m(0x7fffffff).x(&t.rr(1))).y(), w);
    }
    fn add_word(&mut self, a: &P, b: &P) -> u32 {
        let w = self.region.word(false);
        self.op(&[&a.y(), &b.y()], |e| Op::Add(w, [e[0], e[1]]));
        self.sum_row(&P::word(w), a, b, w);
        w
    }
    fn add(&mut self, a: &P, b: &P) -> P {
        P::word(self.add_word(a, b))
    }
    fn and_node(&mut self, n: N, a: &Y, b: &Y, c: &Y) -> u32 {
        let w = self.region.word(false);
        self.op(&[a, b, c], |e| Op::And(w, [e[0], e[1], e[2]]));
        self.row(n, b, &Y::w(w).x(c), w);
        w
    }
    fn and(&mut self, a: &Y, b: &Y, c: &Y) -> u32 {
        let n = self.node(a);
        self.and_node(n, a, b, c)
    }
    fn adds(&mut self, t: &[P], c: P) -> P {
        t.iter().fold(c, |c, y| self.add(y, &c))
    }
    fn t1(&mut self, s: &St, t: &[P]) -> P {
        let c = P::word(self.and(&s[4].y(), &s[5].x(&s[6]).y(), &s[6].y()));
        let c = self.add(&s[4].big([6, 11, 25]), &c);
        self.adds(t, c)
    }
    fn t2(&mut self, s: &St) -> P {
        let m = P::word(self.and(&s[0].x(&s[1]).y(), &s[0].x(&s[2]).y(), &s[0].y()));
        self.add(&s[0].big([2, 13, 22]), &m)
    }
    fn round(&mut self, s: St, t: &[P]) -> St {
        let (x, y) = (self.t1(&s, t), self.t2(&s));
        let (n, e) = (self.add(&x, &y), self.add(&s[3], &x));
        let [a, b, c, _, e1, f, g, _] = s;
        [n, a, b, c, e, e1, f, g]
    }
    /// a round with the constant k and the word w, if any
    fn plain(&mut self, s: St, k: u32, w: Option<&P>) -> St {
        let t: Vec<P> = [s[7].clone(), P::k(k)].into_iter().chain(w.cloned()).collect();
        self.round(s, &t)
    }
    /// w: the last 16 words of the schedule, newest first
    fn sched(&mut self, w: &[P]) -> P {
        let t: Vec<P> = [w[6].clone(), w[15].clone(), w[14].s0(), w[1].s1()].into_iter().filter(|x| !x.zero()).collect();
        self.adds(&t[1..], t[0].clone())
    }
    fn rounds(&mut self, ts: std::ops::Range<usize>, mut s: St, w: &mut Vec<P>) -> St {
        for t in ts {
            let n = self.sched(w);
            s = self.plain(s, K[t], Some(&n));
            w.pop();
            w.insert(0, n);
        }
        s
    }
    fn input(&mut self, number: usize) -> u32 {
        if self.io[number] == 0 {
            self.io[number] = self.region.word(true);
        }
        self.io[number]
    }
    fn output(&mut self, number: usize, w: u32) {
        (self.io[number], self.region.io[w as usize]) = (w, true);
    }
    /// the state in the words from p[l] on
    fn state(&mut self, p: [usize; 2]) -> St {
        let w = p.map(|p| [0, 1, 2, 3].map(|i| self.input(p + i)));
        std::array::from_fn(|i| P::of(|l| X::h(w[l][i / 2], 32 * (1 - i as u8 % 2))))
    }
    /// Two compressions: p 0..3 state, 4..12 block, 13..16 result.
    fn calls(&mut self, p: [usize; 2]) {
        let (h, v) = (self.state(p), p.map(|p| (4..13).map(|i| self.input(p + i)).collect::<Vec<_>>()));
        let half = |v: &[u32], i: usize| if i % 2 == 0 { X::h(v[i / 2], 16) } else { X::h(v[i / 2], 0).sl(16).x(&X::h(v[i / 2 + 1], 48)) };
        let mut m: Vec<P> = (0..16).map(|i| P::of(|l| half(&v[l], i))).collect();
        let s = (0..16).fold(h.clone(), |s, t| self.plain(s, K[t], Some(&m[t])));
        m.reverse();
        let (s, o) = (self.rounds(16..64, s, &mut m), self.state(p.map(|p| p + 13)));
        for i in 0..8 {
            let to = [0, 1].map(|l| (o[i].0[l].0[0].0, o[i].0[l].0[0].1));
            self.op(&[&h[i].y(), &s[i].y()], |e| Op::Out(to, [e[0], e[1]]));
            self.sum_row(&o[i], &h[i], &s[i], 0);
        }
    }
    /// What the steps of two chains share: p 0, 1 items, 2 bound, 3..19 shared words, 20 thresholds.
    fn pair(&mut self, p: usize) {
        let (m, tree, bound) = ([self.input(p), self.input(p + 1)], self.input(TREE), self.input(p + 2));
        let t = m.map(|m| {
            (0..5).fold(tree, |t, b| self.and(&Y::bc(m, 10 + b, !0), &Y::new([(t, !0, 0), (t, !0 << (3 << b), 64 - (3 << b))]), &Y::w(t)))
        });
        let field = |m: u32, t: u32, i: usize| match i {
            0 => X::h(m, 10).m(31).sl(24).x(&X::h(t, 40)),
            1 => X::h(t, 8),
            2 => X::h(t, 0).sl(24),
            3 => X::h(m, 15).m(7).sl(16),
            _ => X::h(m, 4).m(63).sl(16),
        };
        let w: Vec<P> = (0..5).map(|i| P::of(|l| field(m[l], t[l], i))).collect();
        let h = self.state([SEED; 2]);
        let s = (0..5).fold(h, |s, t| self.plain(s, K[t], Some(&w[t])));
        let (x, y) = (self.t1(&s, &[s[7].clone(), P::k(K[5])]), self.t2(&s));
        let mut c = vec![self.add(&x, &y), self.add(&x, &s[3])];
        c.extend([0, 1, 2, 4, 5].map(|i| s[i].clone()));
        c.extend([(6, 6), (7, 5), (8, 4)].map(|(k, i)| self.add(&P::k(K[k]), &s[i])));
        c.push(self.add(&w[1].s0(), &w[0]));
        let y = self.add(&w[2].s0(), &w[1]);
        let c11 = self.add(&P::k(816).s1(), &y);
        c.extend([c11.clone(), self.add(&P::k(K[17]), &c11), self.add(&w[3].s0(), &w[2])]);
        let y = self.add(&w[4].s0(), &w[3]);
        let c14 = self.add(&c11.s1(), &y);
        c.extend([c14.clone(), self.add(&P::k(K[19]), &c14), P::word(self.and(&Y::default(), &Y::default(), &w[4].y()))]);
        let both = |i: u8, k: u64| Y::bc(m[0], i, k).x(&Y::bc(m[1], i, k << 16));
        let (mut g, mut last) = (Y::k(0xffffffff).x(&both(0, 0x5555)), 0);
        for (i, y) in [(1, 0xcccccccc), (2, 0xf0f0f0f0), (3, 0xff00ff00)] {
            last = self.and(&Y::k(y).x(&both(i, 0xffff)), &Y::k(y).x(&g), &g);
            g = Y::w(last);
        }
        let n = self.node(&g);
        self.row(n, &Y::w(bound), &Y::default(), 0);
        c.iter().enumerate().for_each(|(i, c)| self.output(p + 3 + i, c.0[0].0[0].0));
        self.output(p + 20, last);
    }
    /// A step of two chains: shared words from a on; x 0..3 in, 4 control, 5..8 out.
    fn step(&mut self, hk: u32, a: usize, x: usize) {
        let c: Vec<P> = (0..17).map(|i| P::word(self.input(a + i))).collect();
        let (h, ctl, v) = (self.state([SEED; 2]), self.input(x + 4), [0, 1, 2, 3].map(|i| self.input(x + i)));
        let w5 = P::of(|l| X::h(ctl, 0).m(15).sl(16).x(&X::h(v[2 * l], 48)));
        let w7 = P::of(|l| X::h(v[2 * l], 0).sl(16).x(&X::h(v[2 * l + 1], 48)));
        let (w6, w8) = (P::of(|l| X::h(v[2 * l], 16)), P::of(|l| X::h(v[2 * l + 1], 16)));
        let w9 = P::of(|l| X::h(v[2 * l + 1], 0).sl(16).x(&X::k(0x8000)));
        let (a, e, z) = (self.add(&w5, &c[0]), self.add(&w5, &c[1]), P::default());
        let mut s = [a, c[2].clone(), c[3].clone(), c[4].clone(), e, c[5].clone(), c[6].clone(), z.clone()];
        for (k, w) in [(7, &w6), (8, &w7), (9, &w8)] {
            s = self.round(s, &[c[k].clone(), w.clone()]);
        }
        s = self.plain(s, K[9], Some(&w9));
        s = (10..16).fold(s, |s, t| self.plain(s, K[t].wrapping_add(if t == 15 { 816 } else { 0 }), None));
        let w16 = self.add(&w9, &c[10]);
        s = self.plain(s, K[16], Some(&w16));
        s = self.round(s.clone(), &[s[7].clone(), c[12].clone()]);
        let w18 = self.add(&w16.s1(), &c[13]);
        s = self.plain(s, K[18], Some(&w18));
        s = self.round(s.clone(), &[s[7].clone(), c[15].clone()]);
        let mut w = vec![c[14].clone(), w18, c[11].clone(), w16, P::k(816)];
        w.extend(vec![z; 5].into_iter().chain([w9, w8, w7, w6, w5, c[16].clone()]));
        let s = self.rounds(20..63, s, &mut w);
        let n = self.sched(&w);
        let (t1, t2) = (self.t1(&s, &[s[7].clone(), P::word(hk), n]), self.t2(&s));
        let o = [self.add(&t1, &t2), self.add(&h[1], &s[0]), self.add(&h[2], &s[1]), self.add(&h[3], &s[2])];
        for l in 0..2 {
            let g = Y::bc(ctl, 24 + 16 * l as u8, !0);
            let n = self.node(&g);
            for i in 0..2 {
                let old = Y::w(v[2 * l + i]);
                let y = self.and_node(n, &g, &Y::cat(&o[2 * i].0[l], &o[2 * i + 1].0[l]).x(&old), &old);
                self.output(x + 5 + 2 * l + i, y);
            }
        }
    }
    /// p 0, 1 a node, 2..36 its digits
    fn digits(&mut self, p: usize) {
        let v = [self.input(p), self.input(p + 1)];
        let fold = |s: &mut Sha, a: P, k: u32, n: u8| s.add(&a.map(|x| x.m(k)), &a.map(|x| x.sr(n).m(k)));
        let [a, b] = v.map(|v| fold(self, P::word(v).x(&P::k(!0)), 0x0f0f0f0f, 4));
        let y = self.add(&a, &b);
        let y = fold(self, y, 0xff00ff, 8);
        let y = fold(self, y, 0xffff, 16);
        let (w, low) = (self.region.word(false), |x: &X| P([x.clone(), X::default()]));
        self.op(&[&low(&y.0[0]).y(), &low(&y.0[1]).y()], |e| Op::Add(w, [e[0], e[1]]));
        self.sum_row(&low(&X::h(w, 0)), &low(&y.0[0]), &low(&y.0[1]), w);
        for i in 0..35 {
            let d = if i < 32 { X::h(v[i / 16], 60 - i as u8 % 16 * 4) } else { X::h(w, 136 - 4 * i as u8) };
            let o = self.and(&Y::default(), &Y::default(), &low(&d.m(15)).y());
            self.output(p + 2 + i, o);
        }
    }

    pub fn new() -> Sha {
        let mut at = RUNS;
        let place = |n: usize| {
            at += 21 + 5 * n;
            (at - 21 - 5 * n, n)
        };
        let runs: Vec<_> = runs().into_iter().map(place).collect();
        let (region, io) = (Region::new(), vec![0; at]);
        let mut s = Sha { region, io, runs: runs.clone(), sets: vec![], ops: vec![], leaves: vec![], steps: (0, 0) };
        let seed = s.input(SEED);
        let hk = s.add_word(&P::k(K[63]), &P::of(|_| X::h(seed, 32)));
        s.digits(SIGNED);
        let unit = |s: &mut Sha, tag: u32, f: &dyn Fn(&mut Sha)| {
            s.region.begin(tag);
            f(s);
            s.region.end();
        };
        s.steps.0 = s.ops.len();
        for (a, j) in runs.iter().flat_map(|r| (0..r.1).map(|j| (r.0, j))) {
            unit(&mut s, 1, &|s| s.step(hk, a, a + 17 + 5 * j));
        }
        s.steps.1 = s.ops.len();
        (0..11).for_each(|g| unit(&mut s, 2, &|s| s.calls([0, 1].map(|l| CALLS + 17 * (2 * g + l)))));
        (0..16).for_each(|g| unit(&mut s, 3, &|s| s.pair(PAIRS + 21 * g)));
        s.region.place(208, 1);
        assert!(s.region.nblk <= 510);
        s.region.widen(510, 208);
        s
    }
    /// Fills the words that the steps set, or all others.
    pub fn run(&self, w: &mut [Lanes], steps: bool) {
        let (a, b) = self.steps;
        let parts = if steps { [a..b, 0..0] } else { [0..a, b..self.ops.len()] };
        let sum = |w: &[Lanes], from: u32, to: u32| {
            let mut s = [0; 32];
            for &(j, m, r) in &self.leaves[from as usize..to as usize] {
                let x = &w[j as usize];
                (0..32).for_each(|l| s[l] ^= (x[l] & m).rotate_left(r as u32));
            }
            s
        };
        let add = |x: Lanes, y: Lanes| -> Lanes {
            std::array::from_fn(|l| (x[l] as u32).wrapping_add(y[l] as u32) as u64 | (x[l] >> 32).wrapping_add(y[l] >> 32) << 32)
        };
        for &(start, op) in parts.into_iter().flat_map(|p| &self.ops[p]) {
            match op {
                Op::Add(o, e) => w[o as usize] = add(sum(w, start, e[0]), sum(w, e[0], e[1])),
                Op::Out(to, e) => {
                    let s = add(sum(w, start, e[0]), sum(w, e[0], e[1]));
                    for (h, (o, shift)) in to.into_iter().enumerate() {
                        let x = &mut w[o as usize];
                        (0..32).for_each(|l| x[l] = x[l] & !(0xffff_ffff << shift) | (s[l] >> (32 * h) & 0xffff_ffff) << shift);
                    }
                }
                Op::And(o, e) => {
                    let (x, y, z) = (sum(w, start, e[0]), sum(w, e[0], e[1]), sum(w, e[1], e[2]));
                    w[o as usize] = std::array::from_fn(|l| x[l] & y[l] ^ z[l]);
                }
            }
        }
    }
}
impl Default for Sha {
    fn default() -> Self {
        Self::new()
    }
}
