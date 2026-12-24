//! Steps 1' and 2': the four layers of the layered block.
use crate::block::{left, trace_layered, Kind, LAYER_WORDS, WIRE_WORDS};
use crate::channel::*;
use crate::circuit::Witness;
use crate::full::dot_lane;
use crate::prove::Front;
use crate::shape::Shape;
use prover::field::*;
use prover::hash::V;
use prover::verify::{dot, fixed_r};
use rayon::prelude::*;
use std::arch::x86_64::*;

/// The operands of the gates: a[m - 1] and b[m - 1] hold 64 words a block, for a multiple of 64 blocks.
pub struct Operands {
    a: [Vec<u64>; 4],
    b: [Vec<u64>; 4],
    blocks: usize,
}
pub fn trace(sh: &Shape, wit: &mut Witness) -> Operands {
    let blocks = wit.used.div_ceil(64) * 64;
    let mut o = Operands { a: std::array::from_fn(|_| vec![0; 64 * blocks]), b: std::array::from_fn(|_| vec![0; 64 * blocks]), blocks };
    for (i, z) in wit.w.chunks_mut(sh.stride()).enumerate().take(wit.used).skip(sh.zb()) {
        trace_layered(z, o.a.each_mut().map(|v| &mut v[64 * i..64 * i + 64]), o.b.each_mut().map(|v| &mut v[64 * i..64 * i + 64]));
    }
    o
}

/// The first rounds over the blocks run on bits. Their polynomial is read at the points {0, 1, infinity}^START.
const START: usize = 4;
const GROUP: usize = 1 << START;
const POINTS: usize = 81;
/// the values at all points from those at the Boolean points; digit b of a point's index, in base 3, is its coordinate b
#[inline(always)]
fn extend(x: [u64; GROUP]) -> [u64; POINTS] {
    let mut o = [0; POINTS];
    fn go(x: &[u64], o: &mut [u64]) {
        if x.len() == 2 {
            return o.copy_from_slice(&[x[0], x[1], x[0] ^ x[1]]);
        }
        let (h, t) = (x.len() / 2, o.len() / 3);
        go(&x[..h], &mut o[..t]);
        go(&x[h..], &mut o[t..2 * t]);
        for i in 0..t {
            o[2 * t + i] = o[i] ^ o[t + i];
        }
    }
    go(&x, &mut o);
    o
}
fn boolean_point(u: usize) -> usize {
    (0..START).map(|b| (u >> b & 1) * 3usize.pow(b as u32)).sum()
}

/// The sum over blocks of eq(r, blk) (sum_j w[j] a[j] b[j] + linear(blk)), during its rounds over the blocks.
struct BlockRounds<'a> {
    a: &'a [u64],
    b: &'a [u64],
    words: usize,
    w: &'a [F],
    r: &'a [F],
    done: Vec<F>,
    start: Vec<F>,
    linear: Vec<F>,
    /// after the first rounds: w[j] a[j] and b[j] for each group of blocks
    wa: Vec<F>,
    fb: Vec<F>,
}
impl<'a> BlockRounds<'a> {
    /// w[64 word + bit]; with no linear part given it is that of a valid witness, which cancels the products
    fn new(a: &'a [u64], b: &'a [u64], words: usize, w: &'a [F], r: &'a [F], linear: Option<Vec<F>>) -> Self {
        let groups = a.len() / 64 / GROUP;
        let word = |mut acc: Vec<F>, j: usize| {
            let map = LinMap::new(&w[64 * j..64 * j + 64]);
            for (g, o) in acc.chunks_mut(POINTS).enumerate() {
                let at = |v: &[u64]| extend(std::array::from_fn(|u| v[64 * (GROUP * g + u) + j]));
                let (x, y) = (at(a), at(b));
                for p in 0..POINTS {
                    o[p] += map.word(0, x[p] & y[p]);
                }
            }
            acc
        };
        let mut acc = (0..words).into_par_iter().fold(|| vec![F::ZERO; groups * POINTS], word).reduce_with(sum).unwrap();
        let place = |blk: usize| blk / GROUP * POINTS + boolean_point(blk % GROUP);
        let linear = linear.unwrap_or_else(|| (0..groups * GROUP).map(|blk| acc[place(blk)]).collect());
        for (blk, l) in linear.iter().enumerate() {
            acc[place(blk)] += *l;
        }
        let e = eq_table(&r[START..], F::ONE);
        let start = (0..POINTS).map(|p| dot(&acc.iter().skip(p).step_by(POINTS).copied().collect::<Vec<_>>(), &e)).collect();
        BlockRounds { a, b, words, w, r, done: vec![], start, linear, wa: vec![], fb: vec![] }
    }
    /// (h0, h2)
    fn message(&self) -> [F; 2] {
        let b = self.done.len();
        if b < START {
            let e = eq_table(&self.r[b + 1..START], F::ONE);
            return [0, 2].map(|y| e.iter().enumerate().fold(F::ZERO, |s, (u, e)| s + *e * self.start[y + 3 * boolean_point(u)]));
        }
        let (e, n) = (eq_table(&self.r[b + 1..], F::ONE), 64 * self.words);
        let two = |(i, (a, f)): (usize, (&[F], &[F]))| {
            let (mut s0, mut s2) = (Wide::zero(), Wide::zero());
            if a.len() == n {
                s0.acc(dot(a, f).wide(&F::ONE));
                s2 = s0;
            } else {
                for j in 0..n {
                    s0.acc(a[j].wide(&f[j]));
                    s2.acc((a[j] + a[n + j]).wide(&(f[j] + f[n + j])));
                }
            }
            vec![e[i] * (s0.red() + self.linear[2 * i]), e[i] * s2.red()]
        };
        let s = self.wa.par_chunks(2 * n).zip(self.fb.par_chunks(2 * n)).enumerate().map(two).reduce_with(sum).unwrap();
        [s[0], s[1]]
    }
    fn bind(&mut self, x: F) {
        self.done.push(x);
        self.linear = fold1(&self.linear, x);
        let n = 64 * self.words;
        if self.done.len() <= START {
            self.start = self.start.chunks(3).map(|v| v[0] + x * (v[0] + v[1] + v[2] + x * v[2])).collect();
        } else if self.done.len() < self.r.len() {
            for t in [&mut self.wa, &mut self.fb] {
                let rows = t.len() / n;
                for i in 0..rows.div_ceil(2) {
                    for j in 0..n {
                        let (p, q) = (t[2 * i * n + j], if 2 * i + 1 < rows { t[(2 * i + 1) * n + j] } else { F::ZERO });
                        t[i * n + j] = p + x * (p + q);
                    }
                }
                t.truncate(rows.div_ceil(2) * n);
            }
        }
        if self.done.len() == START {
            let e = eq_table(&self.done, F::ONE);
            (self.wa, self.fb) = (self.lift(self.a, &e, Some(self.w)), self.lift(self.b, &e, None));
        }
    }
    /// entry (g, 64 word + bit): the sum over u of e[u] times that bit of block GROUP g + u, times w
    fn lift(&self, v: &[u64], e: &[F], w: Option<&[F]>) -> Vec<F> {
        let (n, map) = (64 * self.words, LinMap::new(e));
        let mut o: Vec<F> = zeroed(v.len() / 64 / GROUP * n);
        o.par_chunks_mut(4 * n).enumerate().for_each(|(g, o)| unsafe {
            for j in (0..self.words).step_by(8) {
                let mut t: [V; 64] = std::array::from_fn(|u| _mm512_loadu_si512(v.as_ptr().add(64 * (64 * g + u) + j) as *const _));
                transpose64(&mut t);
                let t: [[[u8; 8]; 8]; 64] = std::mem::transmute(t);
                for l in 0..8.min(self.words - j) {
                    for q in 0..4 {
                        for i in 0..64 {
                            let (lo, hi) = (map.0[t[i][l][2 * q] as usize], map.0[256 + t[i][l][2 * q + 1] as usize]);
                            let (x, at) = (F([lo[0] ^ hi[0], lo[1] ^ hi[1], lo[2] ^ hi[2]]), 64 * (j + l) + i);
                            o[q * n + at] = if let Some(w) = w { x * w[at] } else { x };
                        }
                    }
                }
            }
        });
        o
    }
}
/// out[blk] += the sum of w[64 j + i] over the set bits i of word j < words of block blk, from block first on
fn add_forms(out: &mut [F], v: &[u64], st: usize, first: usize, words: usize, w: &[F]) {
    for j in (0..words).filter(|j| w[64 * j..64 * j + 64].iter().any(|e| !e.is_zero())) {
        let map = LinMap::new(&w[64 * j..64 * j + 64]);
        for (blk, o) in out.iter_mut().enumerate().skip(first) {
            *o += map.word(0, v[blk * st + j]);
        }
    }
}
/// from the index 64 word + bit to the order of the rounds, word + 64 bit
fn by_rounds(w: &[F]) -> Vec<F> {
    (0..4096).map(|g| w[64 * (g & 63) + (g >> 6)]).collect()
}

pub fn front(ch: &mut Channel, sh: &Shape, wit: &Witness, o: Operands) -> Option<Front> {
    let (nb, ln) = (sh.nb, sh.lanes);
    let (mut r, mut p) = (vec![], ch.challenge());
    for _ in 0..nb + 6 {
        r.push(p);
        p = p.sq();
    }
    r.extend((0..6).map(|b| F::k(fixed_r(b))));
    let mu = powers_of(p, ln + 1);
    let wires: Vec<Vec<u64>> = (0..4).map(|m| o.a[m].iter().zip(&o.b[m]).map(|(a, b)| a & b).collect()).collect();
    let at_point = |v: &[u64], x: &[F]| bit_sum(v, 64, 64, 0, 1, &eq_table(x, F::ONE), o.blocks);

    // step 1'. The lanes read the first nb + 3 variables, and the index within a dot product the last three.
    let e = eq_table(&r[nb..], F::ONE);
    let w4: Vec<F> = (0..4096).map(|g| e[g >> 6 | (g & 63) << 6]).collect();
    let mut blocks = BlockRounds::new(&o.a[3], &o.b[3], LAYER_WORDS[3], &w4, &r[..nb], None);
    let mut lanes: Vec<Vec<Gate>> =
        wit.ab[..ln].iter().map(|l| l.iter().map(|&(a, b)| [a, b, a * b]).chain([[F::ZERO; 3]]).collect()).collect();
    let all = dot_lane(&wit.ab[ln]);
    let mut dots: Vec<Vec<Gate>> = (0..8).map(|i| all.iter().skip(i).step_by(8).copied().chain([[F::ZERO; 3]]).collect()).collect();
    let index = eq_table(&r[nb + 9..], F::ONE);
    let (mut x, mut claim, mut gates, mut last): (Vec<F>, F, Vec<Gate>, Vec<Gate>) = Default::default();
    let value = |g: &Gate| g[0] * g[1] + g[2];
    for b in 0..nb + 12 {
        if b == nb {
            let [a, c, ac] = [&o.a[3], &o.b[3], &wires[3]].map(|v| at_point(v, &x));
            gates = (0..4096).map(|g| [a[g], c[g], ac[g]]).collect();
        }
        if b == nb + 9 {
            last = dots.iter().map(|t| t[0]).collect();
        }
        let mut h = if b < nb { blocks.message() } else { gate_message(&gates, &eq_table(&r[b + 1..], F::ONE)) };
        let mut add = |k: F, s: [F; 2]| h = [h[0] + k * s[0], h[1] + k * s[1]];
        if b < nb + 3 {
            let e = eq_table(&r[b + 1..nb + 3], F::ONE);
            lanes.iter().zip(&mu[1..]).for_each(|(t, m)| add(*m, gate_message(t, &e)));
            dots.iter().zip(&index).for_each(|(t, i)| add(mu[ln + 1] * *i, gate_message(t, &e)));
        } else {
            lanes.iter().zip(&mu[1..]).for_each(|(t, m)| add(*m, [value(&t[0]), F::ZERO]));
            if b < nb + 9 {
                dots.iter().zip(&index).for_each(|(t, i)| add(mu[ln + 1] * *i, [value(&t[0]), F::ZERO]));
            } else {
                add(mu[ln + 1], gate_message(&last, &eq_table(&r[b + 1..], F::ONE)));
            }
        }
        let c = ch.eq_round(r[b], &mut claim, h)?;
        x.push(c);
        if b < nb {
            blocks.bind(c)
        } else {
            gates = fold_gates(&gates, c)
        }
        if b < nb + 3 {
            lanes.iter_mut().chain(&mut dots).for_each(|t| *t = fold_gates(t, c));
        } else if b >= nb + 9 {
            last = fold_gates(&last, c);
        }
    }
    let ev = [&gates].into_iter().chain(&lanes).chain([&last]).flat_map(|t| [t[0][0], t[0][1]]).collect();
    let alpha = ch.products(ev, &mu, |a| operand_weights(&powers_of(a, 5 + 3 * ln), ln))?;
    let ap = powers_of(alpha, 5 + 3 * ln);

    // step 2'. omega[p][64 word + bit] is the weight on part p: the committed bits, or the wires of layer p.
    let mut omega = vec![vec![F::ZERO; 128 * 64]; 4];
    let gain = |omega: &mut Vec<Vec<F>>, m: usize, c: [F; 3], xi: &[F]| {
        for (col, w) in left(Kind::Layered, c, (m - 1) << 12, &eq_table(xi, F::ONE)) {
            omega[col as usize >> 14][64 * (col as usize & 255) + (col as usize >> 8 & 63)] += w;
        }
    };
    gain(&mut omega, 4, [ap[1], ap[2], F::ONE], &x[nb..]);
    let (mut point, mut scale) = (x[..nb].to_vec(), F::ONE);
    let mut claim = gates[0][2] + ap[1] * gates[0][0] + ap[2] * gates[0][1];
    for m in [3, 2, 1] {
        let mut linear = vec![F::ZERO; o.blocks];
        add_forms(&mut linear[..wit.used], &wit.w, sh.stride(), sh.zb(), sh.words, &omega[0]);
        for p in 1..m {
            add_forms(&mut linear, &wires[p - 1], 64, sh.zb(), WIRE_WORDS, &omega[p]);
        }
        let old = std::mem::take(&mut point);
        let mut blocks = BlockRounds::new(&o.a[m - 1], &o.b[m - 1], WIRE_WORDS, &omega[m], &old, Some(linear));
        for r in &old {
            let c = ch.eq_round(*r, &mut claim, blocks.message())?;
            blocks.bind(c);
            point.push(c);
        }
        let rest = blocks.linear[0];
        let (mut w, mut a, mut b) = (by_rounds(&omega[m]), at_point(&o.a[m - 1], &point), at_point(&o.b[m - 1], &point));
        let mut xi = vec![];
        for _ in 0..12 {
            let mut h = [F::ZERO; 3];
            for i in (0..w.len()).step_by(2) {
                let (dw, da, db) = (w[i] + w[i + 1], a[i] + a[i + 1], b[i] + b[i + 1]);
                let (low, high) = (a[i] * b[i], da * db);
                let middle = a[i + 1] * b[i + 1] + low + high;
                h = [h[0] + w[i] * low, h[1] + w[i] * high + dw * middle, h[2] + dw * high];
            }
            let c = ch.padded(&h, true, |c| vec![F::ONE, c + c * c, c + c * c * c]);
            (w, a, b) = (fold1(&w, c), fold1(&a, c), fold1(&b, c));
            xi.push(c);
        }
        let alpha = ch.products(vec![a[0], b[0]], &w, |x| vec![x, x * x])?;
        let sigma = xi.iter().fold(F::ONE, |s, c| s * *c);
        omega[..m].iter_mut().flatten().for_each(|e| *e = *e * sigma);
        gain(&mut omega, m, [alpha, alpha * alpha, F::ZERO], &xi);
        claim = sigma * rest + alpha * (a[0] + alpha * b[0]);
        scale = scale * sigma;
    }
    let bits = (0..128 * 64).map(|i| omega[0][64 * (i & 127) + (i >> 7)]).collect();
    Some(Front::new(ch, sh, &ap, &mu, &x[nb + 9..], &x[..3], &x[..nb + 3], &point, bits, scale))
}
