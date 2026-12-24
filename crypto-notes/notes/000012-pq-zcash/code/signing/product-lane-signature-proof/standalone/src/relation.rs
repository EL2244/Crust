//! The relation of Section E: (layers), (rows) and (ring), as data.
use crate::field::*;
use crate::ring::{self, E, Q};
use mldsa::native::{intt, ntt, pi, rc, RHO};
use std::collections::HashMap;

pub type State = [u64; 25];
pub type Statement = [u64; 8];

/// A Keccak lane as a sum of witness words, a constant and possibly a lane of the statement.
#[derive(Clone, Default, Debug)]
pub struct Lane { pub words: Vec<usize>, pub constant: u64, pub statement: Option<usize> }
impl Lane {
    pub fn word(w: usize) -> Lane { Lane { words: vec![w], ..Lane::default() } }
    pub fn public(&self, mu: &Statement) -> u64 { self.constant ^ self.statement.map_or(0, |i| mu[i]) }
    pub fn value(&self, b: &[u64], mu: &Statement) -> u64 { self.words.iter().fold(self.public(mu), |a, &w| a ^ b[w]) }
}
/// Four rounds of Keccak. Each output lane is one word or one lane of the statement.
#[derive(Debug)]
pub struct Segment { pub input: Vec<Lane>, pub output: Vec<Lane>, pub rc: [u64; 4] }
pub fn round_constants(part: usize) -> [u64; 4] { std::array::from_fn(|n| rc(4 * part + n)) }

/// The linear part of a round. A round maps a to b1 b2 + b3 + rc, where b = linear(a), b1 and b2 are b moved by one and two lanes, and b3 = b + b2.
pub fn linear(a: &State) -> State {
    let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
    let mut b = [0; 25];
    for i in 0..25 { b[pi(i)] = (a[i] ^ c[(i + 4) % 5] ^ c[(i + 1) % 5].rotate_left(1)).rotate_left(RHO[i] as u32); }
    b
}
pub const fn moved(lane: usize, by: usize) -> usize { lane / 5 * 5 + (lane + by) % 5 }
pub fn quadratic(b: &State, rc: u64) -> State { let mut a = std::array::from_fn(|i| b[i] ^ !b[moved(i, 1)] & b[moved(i, 2)]); a[0] ^= rc; a }
/// (L1 + g L2 + g^2 L3)^T e, for weights e on the coordinates 64 lane + bit.
pub fn pull_back(e: &[F], g: F) -> Vec<F> {
    let (g2, mut on_b, mut m) = (g.sq(), vec![F::ZERO; 1600], vec![F::ZERO; 1600]);
    for i in 0..25 { for z in 0..64 { on_b[64 * i + z] = e[64 * moved(i, 4) + z] + (g + g2) * e[64 * moved(i, 3) + z] + g2 * e[64 * i + z]; } }
    let mut column = vec![F::ZERO; 320];
    for i in 0..25 { for z in 0..64 { m[64 * i + z] = on_b[64 * pi(i) + (z + RHO[i] as usize) % 64]; column[64 * (i % 5) + z] += m[64 * i + z]; } }
    for i in 0..25 { for z in 0..64 { m[64 * i + z] += column[64 * ((i + 1) % 5) + z] + column[64 * ((i + 4) % 5) + (z + 1) % 64]; } }
    m
}
/// The sum of m[i] over the set bits i of w.
pub fn select(m: &[F], mut w: u64) -> F { let mut s = F::ZERO; while w != 0 { s += m[w.trailing_zeros() as usize]; w &= w - 1; } s }

/// The sum over k < n of X^(shift + step k) times the witness bit at + k. Step 1 packs bits of one word into K, and step 0 takes a parity.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Term { pub at: usize, pub n: usize, pub shift: usize, pub step: usize }
impl Term {
    pub fn bit(at: usize) -> Term { Term { at, n: 1, shift: 0, step: 1 } }
    pub fn packed(at: usize, n: usize, shift: usize) -> Term { assert!(at % 64 + n <= 64 && shift + n <= 64); Term { at, n, shift, step: 1 } }
    pub fn parity(word: usize, words: usize, shift: usize) -> Term { Term { at: 64 * word, n: 64 * words, shift, step: 0 } }
    fn value(&self, b: &[u64]) -> u64 {
        let w = self.at / 64;
        (if self.step == 1 { b[w] >> (self.at % 64) & !0 >> (64 - self.n) } else { b[w..w + self.n / 64].iter().fold(0, |a, x| a ^ x).count_ones() as u64 & 1 }) << self.shift
    }
}
/// One of the tables A, B, C of (rows): for each row, a constant and a list of terms, each stored once.
#[derive(Default, Debug)]
pub struct Forms { terms: Vec<Term>, uses: Vec<u32>, end: Vec<u32>, constant: Vec<u64> }
impl Forms {
    pub fn values(&self, b: &[u64]) -> Vec<F> {
        let v: Vec<u64> = self.terms.iter().map(|t| t.value(b)).collect();
        let mut out: Vec<F> = self.rows().map(|(u, c)| F::k(u.iter().fold(c, |a, &i| a ^ v[i as usize]))).collect();
        out.resize(1 << 15, F::ZERO);
        out
    }
    fn rows(&self) -> impl Iterator<Item = (&[u32], u64)> { let mut s = 0; self.end.iter().zip(&self.constant).map(move |(&e, &c)| { let u = &self.uses[s..e as usize]; s = e as usize; (u, c) }) }
    /// The sum of e[y] times form y: the weight of each term, and the constant.
    fn combine(&self, e: &[F]) -> (Vec<F>, F) {
        let (mut w, mut constant) = (vec![F::ZERO; self.terms.len()], F::ZERO);
        for ((u, c), &ey) in self.rows().zip(e) { for &i in u { w[i as usize] += ey; } if c != 0 { constant += ey.mulk(c); } }
        (w, constant)
    }
}
#[derive(Default)]
pub struct RowBuilder { pub forms: [Forms; 3], index: [HashMap<Term, u32>; 3] }
impl RowBuilder {
    pub fn row(&mut self, abc: [(&[Term], u64); 3]) {
        for (i, (terms, c)) in abc.into_iter().enumerate() {
            let f = &mut self.forms[i];
            for t in terms { let id = *self.index[i].entry(*t).or_insert_with(|| { f.terms.push(*t); f.terms.len() as u32 - 1 }); f.uses.push(id); }
            f.end.push(f.uses.len() as u32); f.constant.push(c);
        }
    }
}

/// n values modulo q. Value v is the offset plus the sum of weights[i] times the bit at + v stride + i bit_stride.
#[derive(Clone, Debug)]
pub struct Packed { pub at: usize, pub n: usize, pub stride: usize, pub bit_stride: usize, pub weights: Vec<u32>, pub offset: u32 }
impl Packed {
    pub fn bit(&self, v: usize, i: usize) -> usize { self.at + v * self.stride + i * self.bit_stride }
    pub fn values(&self, b: &[u64]) -> Vec<u32> {
        (0..self.n).map(|v| (self.weights.iter().enumerate().fold(self.offset as u64, |s, (i, &w)| { let x = self.bit(v, i); s + (b[x / 64] >> (x % 64) & 1) * w as u64 }) % Q as u64) as u32).collect()
    }
    /// Writes the bits of x to value v.
    pub fn set(&self, b: &mut [u64], v: usize, x: u64) { for i in 0..self.weights.len() { let p = self.bit(v, i); b[p / 64] = b[p / 64] & !(1 << (p % 64)) | (x >> i & 1) << (p % 64); } }
}
/// c t_i = l_i, where l_i is the sum of own[i] and of matrix[i][j] z_j; and the values in count add to zero.
#[derive(Debug)]
pub struct Ring { pub c: Packed, pub t: Vec<Packed>, pub own: Vec<Vec<Packed>>, pub matrix: Vec<Vec<Vec<u32>>>, pub z: Vec<Packed>, pub count: Vec<Packed> }

#[derive(Debug)]
pub struct Relation {
    pub words: usize, pub linear_words: usize,
    /// The 19 pads in E, as 114 coordinates, and the first of the two late words.
    pub pads: Packed, pub late: usize,
    pub segments: Vec<Segment>, pub rows: [Forms; 3], pub ring: Ring,
}

/// An equation in E over the bits of the linear words: the sum of a[x] b[x] equals v.
pub struct Equation { pub a: Vec<E>, pub v: E }
impl Equation {
    /// Adds the sum of coefficient[v] times value v to the left side.
    pub fn add(&mut self, p: &Packed, coefficient: impl Iterator<Item = E>) {
        for (v, c) in (0..p.n).zip(coefficient) {
            if p.offset != 0 { self.v = self.v - c.scale(p.offset); }
            let mut last = (0, E::ZERO);
            for (i, &w) in p.weights.iter().enumerate() { // most weights double the one before
                last = (w, if w == 2 * last.0 % Q { last.1 + last.1 } else { c.scale(w) });
                let x = p.bit(v, i); self.a[x] = self.a[x] + last.1;
            }
        }
    }
}

/// The weights wt of step 3, in factored form: for inputs and outputs of segments, and for the terms of (rows).
pub struct Weights { segment: [Vec<F>; 2], lane: [Vec<F>; 2], term: [Vec<F>; 3] }

impl Relation {
    /// All constants of the relation, as words, with the length of every list.
    pub fn encode(&self) -> Vec<u64> {
        fn list(o: &mut Vec<u64>, v: impl ExactSizeIterator<Item = u64>) { o.push(v.len() as u64); o.extend(v); }
        fn packed(o: &mut Vec<u64>, v: &[Packed]) { o.push(v.len() as u64); for p in v { o.extend([p.at, p.n, p.stride, p.bit_stride, p.offset as usize].map(|x| x as u64)); list(o, p.weights.iter().map(|&x| x as u64)); } }
        let mut o = vec![self.words as u64, self.linear_words as u64, self.late as u64, self.segments.len() as u64];
        for s in &self.segments { o.extend(s.rc); for l in s.input.iter().chain(&s.output) { o.extend([l.constant, l.statement.map_or(8, |i| i as u64)]); list(&mut o, l.words.iter().map(|&w| w as u64)); } }
        for f in &self.rows {
            list(&mut o, f.terms.iter().map(|t| (t.at << 32 | t.n << 16 | t.shift << 8 | t.step) as u64));
            list(&mut o, f.uses.iter().map(|&x| x as u64)); list(&mut o, f.end.iter().map(|&x| x as u64)); list(&mut o, f.constant.iter().copied());
        }
        let r = &self.ring;
        for v in [&[self.pads.clone(), r.c.clone()][..], &r.t, &r.z, &r.count].into_iter().chain(r.own.iter().map(|v| &v[..])) { packed(&mut o, v); }
        for p in r.matrix.iter().flatten() { list(&mut o, p.iter().map(|&x| x as u64)); }
        o
    }
    pub fn row_count(&self) -> usize { self.rows[0].end.len() }
    /// For each round n and segment j, the linear image b of the round's input; and whether (layers) holds.
    pub fn layers(&self, b: &[u64], mu: &Statement) -> ([Vec<State>; 4], bool) {
        let (mut t, mut ok) = ([vec![], vec![], vec![], vec![]], true);
        for s in &self.segments {
            let mut a = std::array::from_fn(|i| s.input[i].value(b, mu));
            for n in 0..4 { t[n].push(linear(&a)); a = quadratic(t[n].last().unwrap(), s.rc[n]); }
            ok &= (0..25).all(|i| a[i] == s.output[i].value(b, mu));
        }
        (t, ok)
    }
    pub fn ring_holds(&self, b: &[u64]) -> bool {
        let (r, q) = (&self.ring, Q as i64);
        let wide = |v: &[u32]| v.iter().map(|&x| x as i64).collect::<Vec<_>>();
        let hat = |p: &Packed| ntt(&wide(&p.values(b)));
        let (c, z) = (hat(&r.c), r.z.iter().map(hat).collect::<Vec<_>>());
        r.count.iter().flat_map(|p| p.values(b)).map(|x| x as i64).sum::<i64>() % q == 0 && (0..r.t.len()).all(|i| {
            let (t, m) = (hat(&r.t[i]), r.matrix[i].iter().map(|p| ntt(&wide(p))).collect::<Vec<_>>());
            let d = intt(&(0..256).map(|u| (c[u] * t[u] - m.iter().zip(&z).map(|(m, z)| m[u] * z[u] % q).sum::<i64>()).rem_euclid(q)).collect());
            let own: Vec<_> = r.own[i].iter().map(|p| p.values(b)).collect();
            (0..256).all(|u| d[u] == own.iter().map(|p| p[u] as i64).sum::<i64>() % q)
        })
    }
    /// Which of (layers), (rows) and (ring) hold.
    pub fn clauses(&self, b: &[u64], mu: &Statement) -> [bool; 3] {
        let [x, y, z] = [0, 1, 2].map(|i| self.rows[i].values(b));
        [self.layers(b, mu).1, (0..x.len()).all(|i| x[i] * y[i] == z[i]), self.ring_holds(b)]
    }
    /// The part of the sum of e[j] <m, lanes of segment j> that reads no witness bit.
    pub fn public_part(&self, output: bool, e: &[F], m: &[F], mu: &Statement) -> F {
        self.segments.iter().zip(e).map(|(s, &ej)| { let l = if output { &s.output } else { &s.input };
            ej * (0..25).map(|i| select(&m[64 * i..], l[i].public(mu))).sum() }).sum()
    }
    /// Step 3: the weights of the five equations under the powers of g, and the constants of A, B and C at the point x.
    pub fn weights(&self, input: (&[F], &[F]), output: (&[F], &[F]), x: &[F], g: F) -> (Weights, [F; 3]) {
        let (e, g2) = (eq_table(x), g.sq());
        let [a, b, c] = [0, 1, 2].map(|i| self.rows[i].combine(&e));
        let times = |v: &[F], s: F| v.iter().map(|&x| x * s).collect::<Vec<_>>();
        (Weights { segment: [input.0.to_vec(), times(output.0, g)], lane: [input.1.to_vec(), output.1.to_vec()], term: [times(&a.0, g2), times(&b.0, g2 * g), times(&c.0, g2.sq())] }, [a.1, b.1, c.1])
    }
    fn lanes(&self, wt: &Weights, mut f: impl FnMut(usize, usize, usize, F)) {
        for (j, s) in self.segments.iter().enumerate() { for (side, l) in [&s.input, &s.output].iter().enumerate() { for i in 0..25 { for &w in &l[i].words { f(w, side, i, wt.segment[side][j]); } } } }
    }
    /// Calls f(x, scale(word of x) times the weight of bit x in a term) for all terms and their bits.
    fn terms(&self, wt: &Weights, scale: impl Fn(usize, F) -> F, mut f: impl FnMut(usize, F)) {
        let times_x = |a: F| F(a.0.map(|x| x << 1 ^ (x as i64 >> 63) as u64 & 0x1b));
        for (forms, w) in self.rows.iter().zip(&wt.term) { for (t, &c) in forms.terms.iter().zip(w) {
            let c = if t.shift > 0 { c.mulk(1 << t.shift) } else { c };
            for x in (t.at..t.at + t.n).step_by(64) { let mut c = scale(x / 64, c); for k in 0..t.n.min(64) { f(x + k, c); if t.step == 1 { c = times_x(c); } } }
        } }
    }
    /// The table wt(w, i), with the three lowest variables of w fixed at the point whose eq table is e.
    pub fn weight_table(&self, wt: &Weights, e: &[F]) -> Vec<F> {
        let mut t = vec![F::ZERO; 64 * self.words.div_ceil(8)];
        self.lanes(wt, |w, side, i, s| { let (s, row) = (F4::splat(s * e[w % 8]), &mut t[w / 8 * 64..][..64]);
            for k in (0..64).step_by(4) { (F4::load(row, k) + s * F4::load(&wt.lane[side], 64 * i + k)).store(row, k); } });
        self.terms(wt, |w, c| c * e[w % 8], |x, c| t[x / 512 * 64 + x % 64] += c);
        t
    }
    /// Entry (a, a') is the sum over g of <wt(8g + a, .), b(8g + a', .)>. Byte i of bytes[g] holds bit i of the words of group g.
    pub fn weight_form(&self, wt: &Weights, b: &[u64], bytes: &[[u8; 64]]) -> Vec<Vec<F>> {
        let (mut form, tables) = (vec![vec![F::ZERO; 8]; 8], [0, 1].map(|side| ByteTables::new(&wt.lane[side])));
        self.lanes(wt, |w, side, i, s| for a in 0..8 { form[w % 8][a] += s * tables[side].word(i, b[w / 8 * 8 + a]) });
        self.terms(wt, |_, c| c, |x, c| { let (row, v) = (&mut form[x / 64 % 8], bytes[x / 512][x % 64] as u64);
            for k in [0, 4] { (F4::load(row, k) + F4::splat(c).select(v >> k)).store(row, k); } });
        form
    }
    /// The sum over w of e[w] wt(w, i), for each i.
    pub fn weights_at(&self, wt: &Weights, e: &[F]) -> Vec<F> {
        let mut by_lane = [[F::ZERO; 25]; 2];
        self.lanes(wt, |w, side, i, s| by_lane[side][i] += s * e[w]);
        let mut out: Vec<F> = fold_rows(&by_lane[0], &wt.lane[0]).iter().zip(fold_rows(&by_lane[1], &wt.lane[1])).map(|(&a, b)| a + b).collect();
        self.terms(wt, |w, c| c * e[w], |x, c| out[x % 64] += c);
        out
    }
    /// Step 4: tau_u for u < 256.
    pub fn tau(&self, b: &[u64], r: E, s: E) -> Vec<E> {
        let t: Vec<_> = self.ring.t.iter().map(|p| p.values(b)).collect();
        let si = ring::powers(s, t.len());
        ring::shifts(&(0..256).map(|u| t.iter().zip(&si).map(|(t, s)| s.scale(t[u])).sum()).collect::<Vec<E>>(), r)
    }
    /// Step 4: scale times the sum of s^i l_i(r), plus beta c~(x), beta^2 tau~(x) and beta^3 l*, as an equation with zero on the right.
    pub fn compress(&self, r: E, s: E, x: &[E], scale: E, beta: E) -> Equation {
        let (ring, mut q) = (&self.ring, Equation { a: vec![E::ZERO; 64 * self.linear_words], v: E::ZERO });
        let (si, ru, e) = (ring::powers(s, ring.t.len()), ring::powers(r, 256), ring::eq_table(x));
        let psi = ring::shifts(&e, r);
        for i in 0..si.len() {
            let (own, t) = (scale * si[i], beta * beta * si[i]);
            let c: Vec<E> = ru.iter().map(|&p| p * own).collect();
            for p in &ring.own[i] { q.add(p, c.iter().copied()); }
            q.add(&ring.t[i], psi.iter().map(|&p| p * t));
        }
        let si: Vec<E> = si.iter().map(|&p| p * scale).collect();
        for (j, z) in ring.z.iter().enumerate() {
            let column: Vec<E> = (0..256).map(|u| si.iter().zip(&ring.matrix).map(|(s, m)| s.scale(m[j][u])).sum()).collect();
            q.add(z, ring::shifts(&column, r).into_iter());
        }
        q.add(&ring.c, e.iter().map(|&p| p * beta));
        for p in &ring.count { q.add(p, std::iter::repeat(beta * beta * beta)); }
        q
    }
}
