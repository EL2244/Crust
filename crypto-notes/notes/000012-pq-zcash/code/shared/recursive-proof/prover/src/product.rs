//! The product lane: equations between two products of five gates. A gate is the product over j < 4 of u_j v_j + s, where the nine
//! slots u, v, s are fixed linear forms in committed bits (standard-parts design, G.2 and G.8).
use crate::bits8::*;
use crate::field::*;
use crate::hash::{bytes_of, plain, Dg};
use crate::lane::Words;
use crate::simd::V;
use std::collections::HashMap;

/// A function of up to three bits: its values, and its coefficients on their monomials.
#[derive(Clone)]
#[repr(C)]
pub struct Tab {
    pub v: [F; 8],
    pub a: [F; 8],
}
/// For each of 64 equations: which of four groups of words, which bit, and which table; digits have n bits.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Class {
    pub n: u8,
    pub l: Vec<(u8, u8, u32)>,
}
/// A slot in 64 equations. D: lookup of a digit (for each group, the first word of bits and the first word of products);
/// Fr: word w + equation to the power 2^b, plus a bit; Fw: the element in words w, w + 64, w + 128 (+ equation).
#[derive(Clone, Copy, PartialEq)]
pub enum Leaf {
    Z,
    D(u32, [[u32; 2]; 4]),
    Fr(u32, u8, bool),
    Fw(u32),
}
pub type Gate = [Leaf; 9];
/// Powers 2^b of elements have b below this.
const FR: usize = 24;
#[derive(Clone, Default)]
pub struct Xl {
    pub tab: Vec<Tab>,
    pub cls: Vec<Class>,
    /// groups of 64 equations; gate index = side + 2 number
    pub rows: Vec<[Gate; 10]>,
    cid: HashMap<Class, u32>,
    /// each class by lanes: group, bit and table of the equations 8 b + a, b < 8, for each a; and whether it has one table
    lanes: Vec<([[[u32; 8]; 3]; 8], bool)>,
    /// for each word: (leaf, class, group, monomial)
    uses: Vec<Vec<(u32, u32, u8, u8)>>,
    /// fro[b][l] = (x^l)^(2^b)
    fro: Vec<[u64; 64]>,
    /// the first words of elements, plus 2^32 for those of three words
    fb: Vec<u64>,
    /// the patterns of lane weights: a map from bits to equations, and coefficients
    kinds: Vec<(usize, Plane)>,
    maps: Vec<[u8; 64]>,
    /// the constant terms of each class
    k0: Vec<Result<F, Box<Plane>>>,
    cf: Vec<(u32, F)>,
    /// the places of each digit's monomials (entry 0 and spare entries name the zero after the last place)
    digits: Vec<[u32; 8]>,
    /// each part (class and group): its map, the table of a class with one table, and its first kind otherwise
    parts: Vec<(usize, Result<u32, usize>, u8)>,
    /// a hash of the map and the kinds of each part with several tables
    names: Vec<Dg>,
    /// (leaf, part, digit) for each digit that a leaf reads, in the order of the leaves, of the parts and of the digits
    reads: [Vec<[u32; 3]>; 3],
    pub nw: usize,
    pos: Vec<u32>,
    /// for each column of eight blocks: (kind, block, entry of cf)
    cols: Vec<Vec<(u32, u8, u32)>>,
}
/// The weight of bit l of a word is the sum over its uses of w[use] psi[kind][l].
pub struct Left {
    w: Vec<F>,
    psi: Vec<Plane>,
}
impl Left {
    pub fn scaled(mut self, k: F) -> Left {
        self.w.iter_mut().for_each(|x| *x *= k);
        self
    }
}
fn mono(w: [u32; 2], m: u8) -> usize {
    (if m & (m - 1) == 0 { w[0] + m.trailing_zeros() } else { w[1] + m.max(4) as u32 - 4 }) as usize
}
/// For each bit of the words of group g, the equation that reads it, or 64.
fn map_of(k: &Class, g: u8) -> [u8; 64] {
    let mut src = [64; 64];
    for (l, x) in k.l.iter().enumerate().filter(|x| x.1 .0 == g) {
        assert!(src[x.1 as usize] == 64, "a bit is read twice through one group");
        src[x.1 as usize] = l as u8;
    }
    src
}
/// The weights of the ten gates at a point of four coordinates.
pub fn gate_weights(x: &[F]) -> Vec<F> {
    let mut e = eq_table(&x[..3], F::ONE + x[3]);
    e.extend(eq_table(&x[..1], x[3]));
    e
}
fn cmul(c: &F, a: &F) -> F {
    if *c == F::ONE {
        *a
    } else {
        *c * *a
    }
}
/// The lane's matrix under weights of the row and column lanes: on the monomials of each part, on powers of elements, and on the
/// constants of each class and the constant 1; and the weights of the row lanes.
pub struct LanePhi {
    parts: Vec<F8>,
    powers: Vec<F>,
    constants: Vec<F>,
    er: Vec<F>,
}

/// The weights of parts under given weights of the lanes, by the parts' hashes.
#[derive(Default)]
pub struct Known([Vec<F>; 2], HashMap<Dg, F8>);

/// A table on the equations with N elements each. The eight lanes stand for the three index bits above the lowest "low".
pub struct Tabs<const N: usize> {
    pub v: Vec<[F8; N]>,
    pub low: usize,
}
impl<const N: usize> Tabs<N> {
    /// The weights eq(r, .) of the entries, where r covers the index bits from "from" on.
    pub fn weights(&self, r: &[F], from: usize) -> Vec<F8> {
        let (l, at) = (self.low - from, |i: usize| r.get(i).copied().unwrap_or(F::ZERO));
        let p: Vec<F> = (l..l + 3).chain(0..l).chain(l + 3..r.len()).map(at).collect();
        eq_table8(&p, F::ONE)
    }
    /// Makes the lowest index bit pair entries.
    pub fn ready(&mut self) {
        if self.low == 0 {
            self.v.resize(self.v.len().next_multiple_of(8), [F8::zero(); N]);
            for c in self.v.chunks_mut(8) {
                for k in 0..N {
                    let t: [[F; 8]; 8] = std::array::from_fn(|i| c[i][k].un());
                    (0..8).for_each(|i| c[i][k] = F8::from_fn(|l| t[l][i]));
                }
            }
            self.low = 3;
        }
    }
    pub fn fold(&mut self, r: F) {
        let (r, n) = (F8::all(&r), self.v.len() / 2);
        for i in 0..n {
            self.v[i] = lerp(&self.v[2 * i], &self.v[2 * i + 1], r);
        }
        self.v.truncate(n);
        self.low -= 1;
    }
    /// The entry with index 0.
    pub fn first(&self) -> [F; N] {
        self.v[0].map(|x| x.un()[0])
    }
    /// All entries in the order of their index, mapped by f.
    pub fn each(&self, f: impl Fn(&[F8; N]) -> F8) -> Vec<F> {
        let (mut o, m) = (vec![F::ZERO; 8 * self.v.len()], 1 << self.low);
        for (i, x) in self.v.iter().enumerate() {
            f(x).un().iter().enumerate().for_each(|(l, y)| o[(i / m * 8 + l) * m + i % m] = *y);
        }
        o
    }
}
#[inline(always)]
fn lerp<const N: usize>(x: &[F8; N], y: &[F8; N], r: F8) -> [F8; N] {
    let mut o = *x;
    for i in 0..N {
        o[i] = x[i].fold(y[i], r);
    }
    o
}
#[inline(always)]
fn value(g: &[F8; 9]) -> F8 {
    let (a, b) = (g[0].mul(g[1]).add(g[8]), g[2].mul(g[3]).add(g[8]));
    let (c, d) = (g[4].mul(g[5]).add(g[8]), g[6].mul(g[7]).add(g[8]));
    a.mul(b).mul(c.mul(d))
}
/// The coefficients of a(Y) b(Y) + s(Y) on the line from x to y, where a and b are the entries i and j.
#[inline(always)]
fn quad(x: &[F8], y: &[F8], i: usize, j: usize, s: [F8; 2]) -> [F8; 3] {
    let (p, t, u) = (x[i].mul(x[j]).add(s[0]), y[i].mul(y[j]).add(s[1]), x[i].add(y[i]).mul(x[j].add(y[j])));
    [p, p.add(t).add(u), u]
}
#[inline(always)]
fn mul3(a: &[F8; 3], b: &[F8; 3]) -> [F8; 5] {
    let (p0, p1, p2) = (a[0].mul(b[0]), a[1].mul(b[1]), a[2].mul(b[2]));
    let (k1, k2) = (a[0].add(a[1]).mul(b[0].add(b[1])), a[0].add(a[2]).mul(b[0].add(b[2])));
    [p0, k1.add(p0).add(p1), k2.add(p0).add(p1).add(p2), a[1].add(a[2]).mul(b[1].add(b[2])).add(p1).add(p2), p2]
}
/// Adds e times the gate's value on the line from x to y, as the fifteen products of one level of Karatsuba.
#[inline(always)]
fn gate_line(x: &[F8; 9], y: &[F8; 9], e: F8, s: &mut [W8; 15]) {
    let (t, q) = ([x[8], y[8]], quad(x, y, 0, 1, [x[8], y[8]]));
    let a = mul3(&[q[0].mul(e), q[1].mul(e), q[2].mul(e)], &quad(x, y, 2, 3, t));
    let b = mul3(&quad(x, y, 4, 5, t), &quad(x, y, 6, 7, t));
    let mut k = 5;
    for i in 0..5 {
        s[i].fma(a[i], b[i]);
        for j in i + 1..5 {
            s[k].fma(a[i].add(a[j]), b[i].add(b[j]));
            k += 1;
        }
    }
}
fn coefficients(s: &[W8; 15], w: F, o: &mut [F; 9]) {
    let (s, mut k) = (s.map(|x| x.sum() * w), 5);
    for i in 0..5 {
        o[2 * i] += s[i];
        for j in i + 1..5 {
            o[i + j] += s[k] + s[i] + s[j];
            k += 1;
        }
    }
}
/// The slots of the ten gates in eight equations. After b rounds on the gate index, the tables in use are those at home(., b).
type Entry = [[F8; 9]; 10];
#[inline(always)]
fn values(g: &Entry) -> [F8; 10] {
    let mut o = [F8::zero(); 10];
    for k in 0..10 {
        o[k] = value(&g[k]);
    }
    o
}
fn home(g: usize, b: usize) -> usize {
    match b {
        4 => 0,
        _ if g >= 8 => g - (b > 0) as usize * (g - 8),
        _ => g >> b << b,
    }
}
/// The slots of all gates, laid out as a Tabs with this low. With fewer than eight copies they are stored and folded in place.
/// Otherwise the lanes are copies, and each pass looks the slots up again, in tables scaled by the weights of the gates.
pub struct Slots<'a> {
    xl: &'a Xl,
    stored: Vec<Entry>,
    /// the values of their gates
    values: Vec<[F8; 10]>,
    /// the words of eight copies at a time, for each word and then for the word 0
    words: Vec<V>,
    pub low: usize,
    /// the challenges so far, and how many of them the stored slots have seen
    x: Vec<F>,
    seen: usize,
}
impl Slots<'_> {
    /// Calls f on each entry, with its number.
    fn each(&mut self, mut f: impl FnMut(usize, &Entry)) {
        let b = self.x.len();
        for (i, p) in self.stored.iter_mut().enumerate() {
            if self.seen < b {
                let (s, r) = (if b == 4 { 8 } else { 1 << (b - 1) }, F8::all(&self.x[b - 1]));
                (0..10 - s).step_by(2 * s).for_each(|j| p[j] = lerp(&p[j], &p[j + s], r));
            }
            f(i, p);
        }
        self.seen = b;
        if self.words.is_empty() {
            return;
        }
        let bit = |g: usize, i: usize| if i == 3 { g >= 8 } else { g >> i & 1 == 1 };
        let factor = |g: usize, i: usize| if bit(g, i) { self.x[i] } else { F::ONE + self.x[i] };
        let wt: [F8; 10] =
            std::array::from_fn(|g| F8::all(&(0..b).filter(|i| g < 8 || i % 3 == 0).fold(F::ONE, |s, i| s * factor(g, i))));
        let (xl, w, n) = (self.xl, &self.words[..], self.words.len() / self.xl.pos.len());
        // for each lookup in the equation at hand: its table, scaled; where its words are; and the rotations that bring its bits down
        let (mut t, mut e) = ([(u32::MAX, F8::zero(), [0u32; 3], [0u64; 3]); 90], [[F8::zero(); 9]; 10]);
        let zero = xl.pos.len() * n;
        for (row, r) in xl.rows.iter().enumerate() {
            t.iter_mut().for_each(|t| t.0 = u32::MAX);
            for l in 0..64 {
                for (k, (x, t)) in r.as_flattened().iter().zip(&mut t).enumerate() {
                    if let Leaf::D(c, x) = *x {
                        let c = &xl.cls[c as usize];
                        let (group, p, id) = c.l[l];
                        if t.0 != id {
                            let v = F8::load(&xl.tab[id as usize].v);
                            (t.0, t.1) = (id, if b == 0 { v } else { v.mul(wt[k / 9]) });
                        }
                        for i in 0..3 {
                            t.2[i] = if i < c.n as usize { (x[group as usize & 3][0] as usize + i) * n } else { zero } as u32;
                            t.3[i] = (p as u64).wrapping_sub(i as u64);
                        }
                    }
                }
                for o in 0..n {
                    let (w, mut last) = (&w[o..], (u32::MAX, 0, V::zero()));
                    for g in [0, 2, 4, 6, 8, 1, 3, 5, 7, 9] {
                        let h = home(g, b);
                        for s in 0..9 {
                            let v = match r[g][s] {
                                Leaf::Z => F8::zero(),
                                Leaf::D(..) => {
                                    let t = &t[9 * g + s];
                                    look_up(
                                        &t.1,
                                        digit(
                                            [w[t.2[0] as usize], w[t.2[1] as usize], w[t.2[2] as usize]],
                                            [V::splat64(t.3[0]), V::splat64(t.3[1]), V::splat64(t.3[2])],
                                        ),
                                    )
                                }
                                Leaf::Fr(x, p, one) => {
                                    if last.0 != x || last.1 > p {
                                        last = (x, 0, w[(x as usize + l) * n]);
                                    }
                                    (last.1..p).for_each(|_| last.2 = kmul8(last.2, last.2));
                                    last.1 = p;
                                    wt[g].mulk(last.2.xor(V::splat64(one as u64)))
                                }
                                Leaf::Fw(x) => {
                                    let x = (x as usize + l) * n;
                                    wt[g].mul(F8([w[x], w[x + 64 * n], w[x + 128 * n]]))
                                }
                            };
                            e[h][s] = if h == g { v } else { e[h][s].add(v) };
                        }
                    }
                    f(l + 64 * (o + n * row), &e);
                }
            }
        }
    }
    fn len(&self) -> usize {
        self.stored.len() + 64 * self.xl.rows.len() * (self.words.len() / self.xl.pos.len().max(1))
    }
    pub fn gates(&mut self) -> Tabs<10> {
        let mut v = std::mem::take(&mut self.values);
        if v.is_empty() {
            v.resize(self.len(), [F8::zero(); 10]);
            self.each(|i, g| v[i] = values(g));
        }
        Tabs { v, low: self.low }
    }
    /// h_1..h_8 of the next round on the gate index, at the point g and with the weights er of the equations.
    pub fn msg(&mut self, g: &[F], er: &[F8]) -> Vec<F> {
        let b = self.x.len();
        let mut w = if b < 3 { eq_table(&g[b + 1..3], F::ONE + g[3]) } else { vec![F::ONE] };
        if b == 0 {
            w.push(g[3]);
        }
        let (mut s, mut o) = (vec![[W8::zero(); 15]; w.len()], [F::ZERO; 9]);
        self.each(|i, p| s.iter_mut().enumerate().for_each(|(j, s)| gate_line(&p[2 * j << b], &p[2 * j + 1 << b], er[i], s)));
        s.iter().zip(w).for_each(|(s, w)| coefficients(s, w, &mut o));
        o[1..].to_vec()
    }
    pub fn bind(&mut self, r: F) {
        self.x.push(r);
    }
    /// After the four rounds on the gate index.
    pub fn folded(mut self) -> Tabs<9> {
        let mut v = vec![[F8::zero(); 9]; self.len()];
        self.each(|i, g| v[i] = g[0]);
        Tabs { v, low: self.low }
    }
}
impl Tabs<10> {
    pub fn holds(&self) -> bool {
        let side = |v: &[F8; 10], s: usize| v[s].mul(v[s + 2]).mul(v[s + 4].mul(v[s + 6])).mul(v[s + 8]);
        self.v.iter().all(|v| side(v, 0).add(side(v, 1)).un() == [F::ZERO; 8])
    }
    /// h_1..h_5 of an eq round on the sum of the two products; r is the rest of the point.
    pub fn msg(&mut self, r: &[F]) -> Vec<F> {
        self.ready();
        let (mut c, z) = ([W8::zero(); 6], [F8::zero(); 2]);
        for (p, e) in self.v.chunks(2).zip(self.weights(r, 1)) {
            for s in 0..2 {
                let a = mul3(&quad(&p[0], &p[1], s, s + 2, z), &quad(&p[0], &p[1], s + 4, s + 6, z));
                let (u, d) = (p[0][8 + s].mul(e), p[0][8 + s].add(p[1][8 + s]).mul(e));
                for k in 0..5 {
                    if k > 0 {
                        c[k].fma(a[k], u);
                    }
                    c[k + 1].fma(a[k], d);
                }
            }
        }
        c[1..].iter().map(|x| x.sum()).collect()
    }
}
impl Tabs<9> {
    /// w h_1..w h_8 of an eq round on the gate's value; r is the rest of the point.
    pub fn msg(&mut self, r: &[F], w: F) -> Vec<F> {
        self.ready();
        let (mut s, mut o) = ([W8::zero(); 15], [F::ZERO; 9]);
        for (p, e) in self.v.chunks(2).zip(self.weights(r, 1)) {
            gate_line(&p[0], &p[1], e, &mut s);
        }
        coefficients(&s, w, &mut o);
        o[1..].to_vec()
    }
}
impl Xl {
    /// Tables 0, 1 and 2 are the constants 0 and 1 and a bit. Group 0 holds the two dummy equations, whose sides are zero.
    pub fn new() -> Xl {
        let mut x = Xl::default();
        x.table(&[F::ZERO]);
        x.table(&[F::ONE]);
        x.table(&[F::ZERO, F::ONE]);
        let mut r = [[Leaf::Z; 9]; 10];
        for g in 0..10 {
            let c = x.class(0, (0..64).map(|l| (0, 0, (l == (g < 2) as usize) as u32)).collect());
            r[g][1] = Leaf::D(c, [[0; 2]; 4]);
            r[g][8] = r[g][1];
        }
        x.rows.push(r);
        x.fro = (0..FR).map(|b| std::array::from_fn(|l| kfrob(1 << l, b))).collect();
        x
    }
    pub fn table(&mut self, v: &[F]) -> u32 {
        let mut t = Tab { v: [F::ZERO; 8], a: [F::ZERO; 8] };
        t.v[..v.len()].copy_from_slice(v);
        t.a = t.v;
        for b in [1, 2, 4] {
            for m in 0..v.len() {
                if m & b != 0 {
                    let u = t.a[m ^ b];
                    t.a[m] += u;
                }
            }
        }
        self.tab.push(t);
        self.tab.len() as u32 - 1
    }
    pub fn class(&mut self, n: u8, l: Vec<(u8, u8, u32)>) -> u32 {
        let (c, k) = (Class { n, l }, self.cls.len() as u32);
        *self.cid.entry(c.clone()).or_insert_with(|| {
            self.cls.push(c);
            k
        })
    }
    /// Appends n copies of all equations but the first, on words moved by multiples of span.
    pub fn repeat(&mut self, n: usize, span: u32) {
        let k = self.rows.len();
        for by in (1..=n as u32).map(|j| j * span) {
            for i in 1..k {
                let moved = |l| match l {
                    Leaf::D(c, w) => Leaf::D(c, w.map(|w| w.map(|w| if w == 0 { 0 } else { w + by }))),
                    Leaf::Fr(w, b, o) => Leaf::Fr(w + by, b, o),
                    Leaf::Fw(w) => Leaf::Fw(w + by),
                    z => z,
                };
                self.rows.push(self.rows[i].map(|g| g.map(moved)));
            }
        }
    }
    pub fn one(&mut self) -> Leaf {
        Leaf::D(self.class(0, vec![(0, 0, 1); 64]), [[0; 2]; 4])
    }
    /// Bits of the index of an equation.
    pub fn e(&self) -> usize {
        6 + lg(self.rows.len())
    }
    fn leaves(&self) -> impl Iterator<Item = &Leaf> {
        self.rows.iter().flatten().flatten()
    }
    /// Lists the uses of each of nw words.
    pub fn finish(&mut self, nw: usize) {
        let constant = |g: &Gate| match g[8] {
            Leaf::Z => true,
            Leaf::D(c, _) => self.cls[c as usize].n == 0,
            _ => false,
        };
        assert!(self.rows.iter().flatten().all(constant), "slot s must be constant");
        self.cid = HashMap::new();
        let part = |c: &Class, a: usize, k: usize| {
            std::array::from_fn(|b| [c.l[8 * b + a].0 as u32, c.l[8 * b + a].1 as u32, c.l[8 * b + a].2][k])
        };
        let lanes =
            |c: &Class| (std::array::from_fn(|a| std::array::from_fn(|k| part(c, a, k))), c.l.iter().all(|x| x.2 == c.l[0].2));
        self.lanes = self.cls.iter().map(lanes).collect();
        let mut u = vec![vec![]; nw];
        for (i, l) in self.leaves().enumerate() {
            if let Leaf::D(c, w) = *l {
                let k = &self.cls[c as usize];
                for g in (0..4).filter(|g| k.l.iter().any(|x| x.0 == *g)) {
                    (1..1u8 << k.n).for_each(|m| u[mono(w[g as usize], m)].push((i as u32, c, g, m)));
                }
            }
        }
        self.uses = u;
        let element = |l: &Leaf| match *l {
            Leaf::Fr(w, ..) => Some(w as u64),
            Leaf::Fw(w) => Some(w as u64 | 1 << 32),
            _ => None,
        };
        let mut f: Vec<u64> = self.leaves().filter_map(element).collect();
        f.sort();
        f.dedup();
        self.fb = f;
    }
    /// The slots for the given copies of the region's words; equation l of group g of copy c has index l + 64 (c + copies g).
    pub fn fill(&self, copies: &[&[u64]]) -> Slots<'_> {
        let n = copies.len();
        assert!(n.is_power_of_two());
        let mut o = Slots { xl: self, stored: vec![], values: vec![], words: vec![], low: 3, x: vec![], seen: 0 };
        if n >= 8 {
            let eight = |i: usize| V::from_words(std::array::from_fn(|c| copies[i % (n / 8) * 8 + c][i / (n / 8)]));
            (o.words, o.low) = ((0..self.pos.len() * n / 8).map(eight).chain(vec![V::zero(); n / 8]).collect(), 6);
            return o;
        }
        o.stored.reserve_exact(8 * self.rows.len() * n);
        for i in 0..self.rows.len() * n {
            o.stored.resize(8 * i + 8, [[F8::zero(); 9]; 10]);
            let (r, w, t) = (&self.rows[i / n], copies[i % n], &mut o.stored[8 * i..]);
            let across = |x: usize, a: usize| V::from_words(std::array::from_fn(|b| w[x + 8 * b + a]));
            let mut last = (u32::MAX, 0, [V::zero(); 8]);
            for g in [0, 2, 4, 6, 8, 1, 3, 5, 7, 9] {
                for s in 0..9 {
                    match r[g][s] {
                        Leaf::Z => (),
                        Leaf::D(c, x) => {
                            let (k, lanes) = (&self.cls[c as usize], &self.lanes[c as usize]);
                            let word = |i: u8| {
                                V::from_words(std::array::from_fn(
                                    |j| if i < k.n { w[(x[j & 3][0] + i as u32) as usize] } else { 0 },
                                ))
                            };
                            let (b, first) = ([word(0), word(1), word(2)], F8::load(&self.tab[k.l[0].2 as usize].v));
                            for (t, [group, place, table]) in t.iter_mut().zip(&lanes.0) {
                                let (at, p) = (widen(group), widen(place));
                                let d =
                                    digit([permute(b[0], at), permute(b[1], at), permute(b[2], at)], [p, less(p, 1), less(p, 2)]);
                                t[g][s] = if lanes.1 { look_up(&first, d) } else { look_up_each(&self.tab, widen(table), d) };
                            }
                        }
                        Leaf::Fr(x, b, one) => {
                            if last.0 != x || last.1 > b {
                                last = (x, 0, std::array::from_fn(|a| across(x as usize, a)));
                            }
                            (last.1..b).for_each(|_| last.2 = last.2.map(|y| kmul8(y, y)));
                            last.1 = b;
                            (0..8).for_each(|a| t[a][g][s].0[0] = last.2[a].xor(V::splat64(one as u64)));
                        }
                        Leaf::Fw(x) => (0..8).for_each(|a| t[a][g][s] = F8([0, 1, 2].map(|i| across(x as usize + 64 * i, a)))),
                    }
                }
            }
            o.values.extend(t.iter().map(values));
        }
        o
    }
    pub fn ok(&self, w: &[u64]) -> bool {
        self.fill(&[w]).gates().holds()
    }
    /// The weights of the leaves, for weights c of the slots, a point xg on the gates and a point xr on the groups.
    fn leaf_weights(&self, c: &[F], xg: &[F], xr: &[F]) -> Vec<F> {
        let gs: Vec<F> = gate_weights(xg).iter().flat_map(|g| c.iter().map(move |c| *g * *c)).collect();
        let (gs, mut o) = (F8::pack(&gs), vec![F::ZERO; 90 * self.rows.len() + 8]);
        for (i, h) in eq_prefix(xr, F::ONE, self.rows.len()).iter().enumerate() {
            gs.iter().enumerate().for_each(|(k, g)| g.mul(F8::all(h)).store(&mut o[90 * i + 8 * k..]));
        }
        o.truncate(90 * self.rows.len());
        o
    }
    /// The weight of the constant bit: a part common to the 64 equations, and one for each.
    fn constants(&self, wt: &[F]) -> (F, Plane) {
        let (mut cw, mut s) = (vec![F::ZERO; self.cls.len()], F::ZERO);
        for (l, u) in self.leaves().zip(wt) {
            match *l {
                Leaf::D(c, _) => cw[c as usize] += *u,
                Leaf::Fr(_, _, true) => s += *u,
                _ => (),
            }
        }
        let mut a = [W8::zero(); 8];
        for (k, u) in self.k0.iter().zip(&cw) {
            match k {
                Ok(k) => s += *u * *k,
                Err(k) => (0..8).for_each(|g| a[g].fma(F8::all(u), k[g])),
            }
        }
        (s, a.map(|x| x.red()))
    }
    /// The same under the weights er of the equations.
    fn constant(&self, wt: &[F], er: &[F]) -> F {
        let (s, a) = self.constants(wt);
        s * er.iter().fold(F::ZERO, |s, x| s + *x) + dot8(&a, &F8::pack(er))
    }
    /// For each element, the weights of its powers.
    fn power_weights(&self, wt: &[F]) -> Vec<[F; FR]> {
        let mut o = vec![[F::ZERO; FR]; self.fb.len()];
        for (l, u) in self.leaves().zip(wt) {
            let (k, b) = match *l {
                Leaf::Fr(w, b, _) => (w as u64, b),
                Leaf::Fw(w) => (w as u64 | 1 << 32, 0),
                _ => continue,
            };
            o[self.fb.binary_search(&k).unwrap()][b as usize] += *u;
        }
        o
    }
    /// The words that the lane reads, those with equal uses side by side.
    pub fn used(&self) -> Vec<u32> {
        let mut o: Vec<u32> = (0..self.uses.len() as u32).filter(|w| !self.uses[*w as usize].is_empty()).collect();
        o.sort_by_cached_key(|w| self.uses[*w as usize].iter().map(|u| (u.1, u.2, u.3)).collect::<Vec<_>>());
        o.extend(self.fb.iter().flat_map(|k| *k as u32..*k as u32 + 64 + 128 * (k >> 32) as u32));
        o
    }
    /// Compiles the matrix for the places pos: kinds (class, group, monomial), then whole words, then the constant.
    pub fn index(&mut self, pos: &[u32], nblk: usize, nw: usize) {
        let (mut id, mut mid) = (HashMap::new(), HashMap::new());
        let mut c = vec![vec![]; nblk.div_ceil(8) * nw];
        let mut put = |w: usize, k: usize, i: usize, y: F| {
            c[(pos[w] as usize >> 11) * nw + (pos[w] as usize & 255)].push((k as u32, (pos[w] >> 8 & 7) as u8, i as u32, y))
        };
        (self.nw, self.pos) = (nw, pos.to_vec());
        let flat = |c: &Class| c.l.iter().all(|x| x.2 == c.l[0].2);
        let a = |t: u32, m: u8| self.tab[t as usize].a[m as usize];
        self.k0 = self
            .cls
            .iter()
            .map(|c| if flat(c) { Ok(a(c.l[0].2, 0)) } else { Err(Box::new(plane(|l| a(c.l[l].2, 0)))) })
            .collect();
        for (w, u) in self.uses.iter().enumerate() {
            for &(i, c, g, m) in u {
                let k = &self.cls[c as usize];
                let src = map_of(k, g);
                let mp = *mid.entry(src).or_insert_with(|| {
                    self.maps.push(src);
                    self.maps.len() - 1
                });
                let fl = flat(k);
                let key = |m: u8| if fl { (mp, u32::MAX, 0) } else { (mp, c, m) };
                if !id.contains_key(&key(m)) {
                    // the kinds of a part follow one another
                    for m in 1..if fl { 2 } else { 1 << k.n } {
                        let at = |l: usize| if fl { F::ONE } else { a(k.l[l].2, m) };
                        id.insert(key(m), self.kinds.len());
                        self.kinds.push((mp, plane(|p| if src[p] < 64 { at(src[p] as usize) } else { F::ZERO })));
                    }
                }
                let kd = id[&key(m)];
                put(w, kd, i as usize, if fl { a(k.l[0].2, m) } else { F::ONE });
            }
        }
        let (mut did, mut pid, mut reads) = (HashMap::new(), HashMap::new(), vec![]);
        for (i, l) in self.rows.iter().flatten().flatten().enumerate() {
            let Leaf::D(c, w) = *l else { continue };
            let k = &self.cls[c as usize];
            for g in (0..4).filter(|g| k.n > 0 && k.l.iter().any(|x| x.0 == *g)) {
                let place = |m: usize| if m > 0 && m >> k.n == 0 { pos[mono(w[g as usize], m as u8)] } else { 256 * nblk as u32 };
                let d = *did.entry((w[g as usize], k.n)).or_insert_with(|| {
                    self.digits.push(std::array::from_fn(place));
                    self.digits.len() as u32 - 1
                });
                let p = *pid.entry((c, g)).or_insert_with(|| {
                    let mp = mid[&map_of(k, g)];
                    self.parts.push((mp, if flat(k) { Ok(k.l[0].2) } else { Err(id[&(mp, c, 1)]) }, k.n));
                    self.parts.len() as u32 - 1
                });
                reads.push([i as u32, p, d]);
            }
        }
        let name = |&(m, k, n): &(usize, Result<u32, usize>, u8)| {
            let kinds = k.err().map_or(&[][..], |k| &self.kinds[k..k + (1 << n) - 1]);
            plain(
                &[&self.maps[m][..], bytes_of(words_of(&kinds.iter().flat_map(|k| unplane(&k.1)).collect::<Vec<_>>()))].concat(),
            )
        };
        self.names = self.parts.iter().map(name).collect();
        self.reads = [0, 1, 2].map(|k| {
            reads.sort_by_key(|r| r[k]);
            reads.clone()
        });
        let (nk, n) = (self.kinds.len(), 90 * self.rows.len());
        for (j, k) in self.fb.iter().enumerate() {
            (0..64 + 128 * (k >> 32) as usize).for_each(|i| put(*k as u32 as usize + i, nk + j, n + i, F::ONE));
        }
        put(0, nk + self.fb.len(), n + 192, F::ONE);
        for mut x in c {
            x.sort_by_key(|x| x.0);
            self.cols.push(x.iter().enumerate().map(|(i, x)| (x.0, x.1, (self.cf.len() + i) as u32)).collect());
            self.cf.extend(x.iter().map(|x| (x.2, x.3)));
        }
    }
    /// The weights of the equations, carried to the bits by each map.
    fn mapped(&self, er: &[F]) -> Vec<Plane> {
        self.maps.iter().map(|m| plane(|p| *er.get(m[p] as usize).unwrap_or(&F::ZERO))).collect()
    }
    fn use_weights(&self, mut wt: Vec<F>, er: &[F]) -> Vec<F> {
        let k = self.constant(&wt, er);
        for y in [F::ONE, F::Y, F::Y2] {
            wt.extend(er.iter().map(|e| *e * y));
        }
        wt.push(k);
        self.cf.iter().map(|x| cmul(&x.1, &wt[x.0 as usize])).collect()
    }
    /// The numbers of kinds and of uses.
    pub fn size(&self) -> (usize, usize) {
        (self.kinds.len(), self.cf.len())
    }
    /// The weights on bits, for weights c of the slots, the point xg on gates, and the points xl, xr on equations and groups.
    pub fn left(&self, c: &[F], xg: &[F], xl: &[F], xr: &[F]) -> Left {
        let (wt, er) = (self.leaf_weights(c, xg, xr), eq_table(xl, F::ONE));
        let pe = self.mapped(&er);
        let mut psi: Vec<Plane> = self.kinds.iter().map(|(m, a)| std::array::from_fn(|i| a[i].mul(pe[*m][i]))).collect();
        for u in self.power_weights(&wt) {
            let mut s = [W8::zero(); 8];
            for b in (0..FR).filter(|b| !u[*b].is_zero()) {
                let at = |g: usize| crate::simd::V::from_words(self.fro[b][8 * g..8 * g + 8].try_into().unwrap());
                (0..8).for_each(|g| s[g].fmak(F8::all(&u[b]), at(g)));
            }
            psi.push(s.map(|x| x.red()));
        }
        psi.push(plane(|l| if l == 0 { F::ONE } else { F::ZERO }));
        Left { w: self.use_weights(wt, &er), psi }
    }
    /// Entry 8 a + b: the sum over groups of eight blocks of the weights of block a on the bits of block b, whose copies count with ec.
    pub fn gram(&self, l: &Left, ec: &[F], w: &Words) -> Vec<F> {
        let (mut s, n, nw) = ([W8::zero(); 8], ec.len(), self.nw);
        let e8 = F8::pack(&ec.iter().cycle().take(n.max(8)).copied().collect::<Vec<_>>());
        let mut x = vec![[0u64; 8]; n];
        for (i, c) in self.cols.iter().enumerate().filter(|c| !c.1.is_empty()) {
            (0..n).for_each(|g| x[g] = w.col(i / nw * 8 * n + 8 * g, i % nw, 8));
            for r in c.chunk_by(|a, b| a.0 == b.0) {
                let p = l.psi[r[0].0 as usize].map(prepare);
                let mut v = [F::ZERO; 8];
                let mut sg = F8::zero();
                for (g, x) in x.iter().enumerate() {
                    let mut a = acc0();
                    gather(&mut a, &p, x);
                    sg = gathered(&a);
                    if n > 1 {
                        let t = sg.mul(e8[g % e8.len()]).un();
                        (0..8).for_each(|k| v[(8 * g + k) / n] += t[k]);
                    }
                }
                if n > 1 {
                    sg = F8::load(&v);
                }
                r.iter().for_each(|e| s[e.1 as usize & 7].fma(F8::all(&l.w[e.2 as usize]), sg));
            }
        }
        s.iter().flat_map(|x| x.red().un()).collect()
    }
    /// The weights folded over eight blocks: (256 group + column, lanes).
    pub fn folded(&self, l: &Left, rs: &[F]) -> Vec<(u32, Plane)> {
        let e = eq_table(rs, F::ONE);
        let one = |(i, c): (usize, &Vec<(u32, u8, u32)>)| {
            let mut a = [W8::zero(); 8];
            for r in c.chunk_by(|a, b| a.0 == b.0) {
                let mut u = Wide::zero();
                r.iter().for_each(|x| u.acc(e[x.1 as usize].wide(&l.w[x.2 as usize])));
                let u = F8::all(&u.red());
                (0..8).for_each(|g| a[g].fma(u, l.psi[r[0].0 as usize][g]));
            }
            ((i / self.nw * 256 + i % self.nw) as u32, a.map(|x| x.red()))
        };
        self.cols.iter().enumerate().filter(|c| !c.1.is_empty()).map(one).collect()
    }

    // The lane as a matrix: rows (lane 6; slot 4, gate 4, group e - 6), columns (lane 6; word 8, block).
    fn row_weights(&self, h: F, x: &[F]) -> Vec<F> {
        self.leaf_weights(&eq_table(&x[..4], h)[..9], &x[4..8], &x[8..])
    }
    fn element(&self, k: u64, cw: &[F]) -> Vec<F> {
        let at = |i: usize| cw[self.pos[k as u32 as usize + i] as usize];
        (0..64).map(|r| if k >> 32 == 0 { at(r) } else { at(r) + (at(64 + r) + at(128 + r).muly()).muly() }).collect()
    }
    /// The weights of each digit's monomials, from those of the places.
    fn digit_weights(&self, cw: &[F]) -> Vec<F8> {
        self.digits.iter().map(|d| pick(cw, d)).collect()
    }
    /// For each part, the sum over the leaves that read it of the leaf's weight times the weights of the monomials.
    fn part_weights(&self, wt: &[F], d: &[F8]) -> Vec<F8> {
        let sum = |r: &[[u32; 3]]| {
            let mut s = W8::zero();
            r.iter().for_each(|r| s.fma(F8::all(&wt[r[0] as usize]), d[r[2] as usize]));
            s.red()
        };
        self.reads[1].chunk_by(|a, b| a[1] == b[1]).map(sum).collect()
    }
    /// For each claim (h, x, cw): h times the matrix at the row point x, under the weights cw of the places, at index row lane
    /// + 64 column lane. The claims share one pass over the kinds.
    pub fn lanes(&self, claims: &[(F, &[F], &[F])]) -> Vec<Vec<F>> {
        let wt: Vec<Vec<F>> = claims.iter().map(|c| self.row_weights(c.0, c.1)).collect();
        let w: Vec<Vec<F8>> = claims.iter().zip(&wt).map(|(c, wt)| self.part_weights(wt, &self.digit_weights(c.2))).collect();
        let mut a = vec![vec![([W8::zero(); 8], W8::zero()); self.maps.len()]; claims.len()];
        for (p, (m, k, n)) in self.parts.iter().enumerate() {
            for (a, w) in a.iter_mut().zip(&w) {
                match *k {
                    Ok(t) => a[*m].1.fma(w[p], F8::load(&self.tab[t as usize].a)),
                    Err(k) => {
                        let (u, t) = (w[p].un(), &self.kinds[k..k + (1 << n) - 1]);
                        for i in 0..8 {
                            let mut s = a[*m].0[i];
                            t.iter().zip(&u[1..]).for_each(|(t, u)| s.fma(F8::all(u), t.1[i]));
                            a[*m].0[i] = s;
                        }
                    }
                }
            }
        }
        claims.iter().zip(wt).zip(a).map(|((c, wt), a)| self.lanes_rest(&wt, c.2, &a)).collect()
    }
    fn lanes_rest(&self, wt: &[F], cw: &[F], a: &[([W8; 8], W8)]) -> Vec<F> {
        let mut g = vec![F::ZERO; 4096];
        for (m, a) in self.maps.iter().zip(a) {
            let u = a.1.sum();
            for (l, v) in unplane(&a.0.map(|x| x.red())).enumerate().filter(|x| m[x.0] < 64) {
                g[m[l] as usize + 64 * l] += v + u;
            }
        }
        let mut t = vec![[W8::zero(); 8]; FR];
        for (k, u) in self.fb.iter().zip(self.power_weights(wt)) {
            let c = F8::pack(&self.element(*k, cw));
            for b in (0..FR).filter(|b| !u[*b].is_zero()) {
                (0..8).for_each(|i| t[b][i].fma(F8::all(&u[b]), c[i]));
            }
        }
        let t: Vec<Plane> = t.iter().map(|t| t.map(|x| x.red())).collect();
        for l in 0..64 {
            for i in 0..8 {
                let mut s = W8::zero();
                (0..FR).for_each(|b| s.fmak(t[b][i], crate::simd::V::splat64(self.fro[b][l])));
                s.red().un().iter().enumerate().for_each(|(r, v)| g[8 * i + r + 64 * l] += *v);
            }
        }
        let (s, a) = self.constants(wt);
        unplane(&a).enumerate().for_each(|(r, v)| g[r] += (s + v) * cw[self.pos[0] as usize]);
        g
    }
    /// The matrix under weights er, el of row and column lanes. Parts that another lane has too are found in known.
    pub fn phi(&self, er: &[F], el: &[F], known: &mut Known) -> LanePhi {
        if known.0 != [er, el] {
            *known = Known([er.to_vec(), el.to_vec()], HashMap::new());
        }
        let (l8, e8, e1) = (F8::pack(el), F8::pack(er), er.iter().fold(F::ZERO, |s, x| s + *x));
        let pe: Vec<Plane> = self.mapped(er).iter().map(|p| std::array::from_fn(|i| p[i].mul(l8[i]))).collect();
        let sums: Vec<F8> = pe.iter().map(|p| F8::all(&unplane(p).fold(F::ZERO, |s, x| s + x))).collect();
        let part = |(&(m, k, n), name): (&(usize, Result<u32, usize>, u8), &Dg)| match k {
            Ok(t) => F8::load(&self.tab[t as usize].a).mul(sums[m]),
            Err(k) => *known.1.entry(*name).or_insert_with(|| {
                F8::from_fn(|i| if i > 0 && i >> n == 0 { dot8(&self.kinds[k + i - 1].1, &pe[m]) } else { F::ZERO })
            }),
        };
        let power = |b: usize| {
            let mut s = Wide::zero();
            (0..64).for_each(|l| s.acc(el[l].widek(self.fro[b][l])));
            s.red()
        };
        let constant = |k: &Result<F, Box<Plane>>| match k {
            Ok(k) => *k * e1,
            Err(k) => dot8(&k[..], &e8),
        };
        LanePhi {
            parts: self.parts.iter().zip(&self.names).map(part).collect(),
            powers: (0..FR).map(power).collect(),
            constants: self.k0.iter().map(constant).chain([e1]).map(|x| x * el[0]).collect(),
            er: er.to_vec(),
        }
    }
    /// The matrix summed over lanes and places: a value for each leaf.
    pub fn right(&self, ph: &LanePhi, cw: &[F]) -> Vec<F> {
        let (mut n, d) = (vec![F::ZERO; 90 * self.rows.len()], self.digit_weights(cw));
        for r in self.reads[0].chunk_by(|a, b| a[0] == b[0]) {
            let mut s = W8::zero();
            r.iter().for_each(|r| s.fma(ph.parts[r[1] as usize], d[r[2] as usize]));
            n[r[0][0] as usize] = s.sum();
        }
        let c0 = F8::all(&cw[self.pos[0] as usize]);
        let constants: Vec<F> = ph.constants.chunks(8).flat_map(|c| F8::load_n(c).mul(c0).un()).collect();
        let d: Vec<F> = self.fb.iter().map(|k| dot(&ph.er, &self.element(*k, cw))).collect();
        let at = |k: u64| d[self.fb.binary_search(&k).unwrap()];
        for (l, n) in self.leaves().zip(&mut n) {
            match *l {
                Leaf::D(c, _) => *n += constants[c as usize],
                Leaf::Fr(w, b, o) => {
                    *n += ph.powers[b as usize] * at(w as u64) + if o { constants[self.cls.len()] } else { F::ZERO }
                }
                Leaf::Fw(w) => *n += ph.powers[0] * at(w as u64 | 1 << 32),
                _ => (),
            }
        }
        n
    }
    /// The weight of the constant bit, and for each element the weight of its words but for er.
    fn rest(&self, wt: &[F], ph: &LanePhi) -> (F, Vec<F>) {
        let mut cw = vec![F::ZERO; self.cls.len() + 1];
        for (l, u) in self.leaves().zip(wt) {
            match *l {
                Leaf::D(c, _) => cw[c as usize] += *u,
                Leaf::Fr(_, _, true) => cw[self.cls.len()] += *u,
                _ => (),
            }
        }
        (dot(&cw, &ph.constants), self.power_weights(wt).iter().map(|u| dot(u, &ph.powers)).collect())
    }
    /// The weights of the n places, at the row point x.
    pub fn left_words(&self, x: &[F], ph: &LanePhi, n: usize) -> Vec<F> {
        let (wt, mut o) = (self.row_weights(F::ONE, x), vec![F::ZERO; n + 1]);
        for r in self.reads[2].chunk_by(|a, b| a[2] == b[2]) {
            let mut s = W8::zero();
            r.iter().for_each(|r| s.fma(F8::all(&wt[r[0] as usize]), ph.parts[r[1] as usize]));
            self.digits[r[0][2] as usize].iter().zip(s.red().un()).for_each(|(p, v)| o[*p as usize] += v);
        }
        let (c, e) = self.rest(&wt, ph);
        for (k, y) in self.fb.iter().zip(e) {
            for (i, e) in ph.er.iter().enumerate() {
                let mut v = y * *e;
                for j in 0..1 + 2 * (k >> 32) as usize {
                    o[self.pos[*k as u32 as usize + 64 * j + i] as usize] += v;
                    v = v.muly();
                }
            }
        }
        o[self.pos[0] as usize] += c;
        o.truncate(n);
        o
    }
    /// The matrix at the row point x, under weights er, el of row and column lanes and cw of the places.
    pub fn eval(&self, x: &[F], cw: &[F], er: &[F], el: &[F], known: &mut Known) -> F {
        let (wt, ph) = (self.row_weights(F::ONE, x), self.phi(er, el, known));
        let (c, e) = self.rest(&wt, &ph);
        let elements = self.fb.iter().zip(e).fold(F::ZERO, |s, (k, y)| s + y * dot(er, &self.element(*k, cw)));
        dot8(&self.part_weights(&wt, &self.digit_weights(cw)), &ph.parts) + c * cw[self.pos[0] as usize] + elements
    }
    /// The lane's text.
    pub fn encode(&self, pos: &[u32]) -> Vec<u64> {
        let mut v = [self.tab.len(), self.cls.len(), self.rows.len(), pos.len()].map(|x| x as u64).to_vec();
        v.extend(pos.iter().map(|x| *x as u64));
        v.extend(self.tab.iter().flat_map(|t| t.a.iter().flat_map(|x| x.0)));
        for c in &self.cls {
            v.extend(c.l.iter().map(|x| (c.n as u64) << 48 | (x.0 as u64) << 40 | (x.1 as u64) << 32 | x.2 as u64));
        }
        for l in self.leaves() {
            v.extend(match *l {
                Leaf::Z => [0; 5],
                Leaf::D(c, w) => {
                    let p = w.map(|w| w[0] as u64 | (w[1] as u64) << 32);
                    [1 << 32 | c as u64, p[0], p[1], p[2], p[3]]
                }
                Leaf::Fr(w, b, o) => [2 << 32 | w as u64, b as u64, o as u64, 0, 0],
                Leaf::Fw(w) => [3 << 32 | w as u64, 0, 0, 0, 0],
            });
        }
        v
    }
}
