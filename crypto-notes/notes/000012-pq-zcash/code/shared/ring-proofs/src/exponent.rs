//! Integers in the exponent: programs of product equations that state congruences modulo q (product lane, sections C and D).
//! The builder follows the range of every exponent, for all values of the bits, and asserts the bounds of Lemma 8.
use prover::field::*;
use prover::product::{Gate, Leaf, Xl};
use prover::region::Region;
use std::collections::HashMap;

pub const Q: i64 = 8380417;
/// Four limbs of 32 bits in an exponent over F; one integer in an exponent over K.
pub type Ex = [i64; 4];
type Range = [[i128; 2]; 4];

pub fn pw(mut b: i64, mut e: usize) -> i64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % Q;
        }
        b = b * b % Q;
        e >>= 1;
    }
    r
}
fn width(m: i64) -> usize {
    64 - m.leading_zeros() as usize
}
fn fpow(g: F, e: &[u64]) -> F {
    (0..64 * e.len()).rev().fold(F::ONE, |s, i| if e[i / 64] >> (i % 64) & 1 == 1 { s.sq() * g } else { s.sq() })
}
/// The least generator of the nonzero elements of F (n = 3) or K (n = 1), from the factorization of the group's order.
pub fn generator(n: usize) -> F {
    let k = [3, 5, 17, 257, 641, 65537, 6700417];
    let f = [3, 3, 5, 7, 13, 17, 97, 193, 241, 257, 641, 673, 65537, 6700417, 22253377, 18446744069414584321];
    let ps: &[u128] = if n == 1 { &k } else { &f };
    let div = |e: &[u64], p: u128| {
        let (mut r, mut o) = (0, e.to_vec());
        for x in o.iter_mut().rev() {
            let t = r << 64 | *x as u128;
            (*x, r) = ((t / p) as u64, t % p);
        }
        assert!(r == 0);
        o
    };
    let rest = ps.iter().fold(vec![!0u64; n], |e, p| div(&e, *p));
    assert!(rest[0] == 1 && rest[1..].iter().all(|x| *x == 0));
    (2..).map(|a| F([a, (n > 1) as u64, 0])).find(|g| ps.iter().all(|&p| fpow(*g, &div(&vec![!0; n], p)) != F::ONE)).unwrap()
}

/// The four layouts of a polynomial: place p holds the entry with index ix(o, p). In layout s, the two top bits of the place are
/// the index bits on which stage s of the transform acts.
pub fn ix(o: usize, p: usize) -> usize {
    const ORD: [[usize; 8]; 4] =
        [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7, 4, 5], [0, 1, 4, 5, 6, 7, 2, 3], [2, 3, 4, 5, 6, 7, 0, 1]];
    (0..8).fold(0, |s, b| s | (p >> b & 1) << ORD[o][b])
}
/// The root of the butterfly at level n that acts on index v.
fn root(v: usize, n: usize) -> i64 {
    pw(1753, (0..=n).fold(256, |e, b| e / 2 + if b < n { 256 * (v >> (7 - b) & 1) } else { 0 }))
}
/// The place of coefficient i of polynomial k, when eight polynomials are held as in the hashes: bit k of byte i.
pub fn plane_place(k: usize, i: usize) -> usize {
    8 * i + k
}

/// Up to three bits of an integer: the first of them, their number, the value when all are 0, their weights, and for each
/// group of 64 places the first word of bits and the first word of products.
#[derive(Clone)]
pub struct Digit {
    first: usize,
    n: usize,
    base: i64,
    wt: [i64; 3],
    w: Vec<[u32; 2]>,
}
/// Integers at 64 places a group. The bits at a place are read as the sum of the digits' values, and stand for that plus off.
#[derive(Clone)]
pub struct Var {
    id: usize,
    pub d: Vec<Digit>,
    off: i64,
    /// bit b of group g is word planes[g] + b
    pub planes: Vec<u32>,
    pub bits: usize,
}
/// A digit of a variable at 64 places, with a coefficient for each limb.
#[derive(Clone)]
pub struct Term {
    v: Var,
    d: usize,
    at: Vec<usize>,
    co: Vec<Ex>,
}
/// All digits of v.
pub fn terms(v: &Var, at: impl Fn(usize) -> usize, co: impl Fn(usize) -> Ex) -> Vec<Term> {
    let (at, co): (Vec<_>, Vec<_>) = (0..64).map(|l| (at(l), co(l))).unzip();
    (0..v.d.len()).map(|d| Term { v: v.clone(), d, at: at.clone(), co: co.clone() }).collect()
}
pub fn limb(i: usize, c: i64) -> Ex {
    std::array::from_fn(|k| if k == i { c } else { 0 })
}
/// What the solver reads for a known lookup.
struct Read {
    v: usize,
    first: usize,
    mask: u32,
    at: Vec<u16>,
    tab: Vec<u32>,
    neg: bool,
}
/// What a group of equations determines.
enum Out {
    /// limb i divided by the number goes to the variable, at the places listed for i
    Var(usize, Vec<Vec<usize>>, i64),
    /// an element, from its first word, after a quotient by q at the places from the given one, if any
    Element(u32, usize, Option<(usize, usize)>),
    /// the residue, with the bits of a mask flipped, and the quotient, at the places from the given one
    Residue(usize, u32, usize, usize),
}
/// A group of 64 equations under construction.
#[derive(Default)]
pub struct Row {
    leaves: [Vec<Leaf>; 2],
    gates: [Vec<Gate>; 2],
    reads: Vec<Read>,
    /// known elements on side 0
    elements: Vec<usize>,
    /// (variable, first place, element, signed mask): bits times exponent
    powers: Vec<(usize, usize, usize, i64)>,
    /// the range of side 0 minus side 1 so far, over all equations; and for each equation the largest honest value
    range: Range,
    top: Vec<Ex>,
    over_k: bool,
    add: Ex,
}
impl Row {
    fn room(&self, side: usize) -> usize {
        8 * (5 - self.gates[side].len()) - self.leaves[side].len()
    }
    /// Bits that the largest value of the known part takes, after division by d.
    pub fn bits(&self, d: i64) -> usize {
        width(self.top.iter().flatten().max().unwrap() / d)
    }
}
pub struct Program {
    pub r: Region,
    x: Xl,
    /// the exponents of each table of known terms, less what was added
    e: Vec<[[i32; 4]; 8]>,
    tid: HashMap<([Ex; 8], usize, bool, Ex), u32>,
    /// powers of the generators, a byte of the exponent at a time
    pt: [Vec<F>; 2],
    inverse: F,
    vars: Vec<Var>,
    /// whether the solver writes the variable's bits
    free: Vec<bool>,
    ranges: Vec<Range>,
    steps: Vec<(Row, Out)>,
    /// the largest size of an exponent, over F (a limb) and over K
    pub largest: [i128; 2],
}

impl Program {
    pub fn new(r: Region) -> Program {
        let table = |g: F, n: usize| {
            let row = move |i: usize| powers(g.frob(8 * i), 255);
            (0..n).flat_map(row).collect::<Vec<F>>()
        };
        let gf = generator(3);
        let (pt, inverse) = ([table(gf, 16), table(generator(1), 8)], gf.frob(128).inv());
        let (e, tid) = (vec![[[0; 4]; 8]; 3], HashMap::new());
        Program {
            r,
            x: Xl::new(),
            e,
            tid,
            pt,
            inverse,
            vars: vec![],
            free: vec![],
            ranges: vec![],
            steps: vec![],
            largest: [0; 2],
        }
    }
    /// The generator to the power e, which may be negative.
    fn exp(&self, e: &Ex, over_k: bool) -> F {
        if over_k {
            let v = if e[0] < 0 { e[0] - 1 } else { e[0] } as u64; // 2^64 = 1 modulo the order
            let bytes = (0..8).map(|i| (i, (v >> (8 * i) & 255) as usize)).filter(|x| x.1 > 0);
            return F::k(bytes.fold(1, |s, (i, b)| kmul(s, self.pt[1][256 * i + b].0[0])));
        }
        let v = e.iter().rev().fold(0i128, |s, x| (s << 32) + *x as i128);
        (0..16).fold(if v < 0 { self.inverse } else { F::ONE }, |s, i| s * self.pt[0][256 * i + (v >> (8 * i) & 255) as usize])
    }
    pub fn words(&mut self, n: usize, io: bool) -> u32 {
        let w = self.r.io.len() as u32;
        (0..n).for_each(|_| _ = self.r.word(io));
        w
    }
    /// A variable on existing words, with a weight for each bit (a negative one counts the bit's complement, if flip is set),
    /// cut into at most nd digits.
    pub fn wrap(&mut self, planes: Vec<u32>, wt: &[i64], flip: bool, nd: usize, off: i64, free: bool) -> Var {
        let (n, nd, mut first, mut d) = (wt.len(), nd.min(wt.len()), 0, vec![]);
        assert!(n <= 3 * nd);
        for i in 0..nd {
            let b = n / nd + (i < n % nd) as usize;
            let mut products = |w: &u32| {
                let (w, o, r) = (w + first as u32, self.r.io.len() as u32, &mut self.r);
                for (x, y) in [(w, w + 1), (w, w + 2), (w + 1, w + 2), (o, w + 2)].into_iter().take([0, 0, 1, 4][b]) {
                    let (x, y) = (r.id(x), r.id(y));
                    r.and(x, y, 0);
                }
                [w, o]
            };
            let w = planes.iter().map(&mut products).collect();
            let wt: [i64; 3] = std::array::from_fn(|k| if k < b { wt[first + k] } else { 0 });
            d.push(Digit { first, n: b, base: if flip { -wt.iter().filter(|x| **x < 0).sum::<i64>() } else { 0 }, wt, w });
            first += b;
        }
        self.vars.push(Var { id: self.vars.len(), d, off, planes, bits: n });
        self.free.push(free);
        self.vars.last().unwrap().clone()
    }
    /// A variable on fresh words.
    pub fn var(&mut self, groups: usize, wt: &[i64], nd: usize, off: i64, io: bool) -> Var {
        let planes = (0..groups).map(|_| self.words(wt.len(), io)).collect();
        self.wrap(planes, wt, false, nd, off, true)
    }
    /// An unsigned integer of n bits.
    pub fn binary(&mut self, groups: usize, n: usize, nd: usize) -> Var {
        self.var(groups, &(0..n).map(|b| 1 << b).collect::<Vec<_>>(), nd, 0, false)
    }
    /// Puts a term on a side. A known term is reduced modulo q (negated on side 1), plus add; an unknown one is read as it is.
    fn put(&mut self, r: &mut Row, t: &Term, side: usize, known: bool, add: Ex) {
        let (d, mut groups, mut tab) = (&t.v.d[t.d], vec![], vec![]);
        let mut span = [[i64::MAX, 0]; 4];
        r.top.resize(64, [0; 4]);
        let mut entry = |l: usize| {
            let value = |y: usize| d.base + (0..d.n).map(|b| d.wt[b] * (y >> b & 1) as i64).sum::<i64>();
            let one = |y: usize, i: usize| match (t.co[l][i], known) {
                (c, true) => {
                    ((value(y) + if t.d == 0 { t.v.off } else { 0 }) % Q * c * (1 - 2 * side as i64)).rem_euclid(Q) + add[i]
                }
                (c, false) => value(y) * c,
            };
            let e: [Ex; 8] = std::array::from_fn(|y| std::array::from_fn(|i| if y >> d.n > 0 { 0 } else { one(y, i) }));
            for i in 0..4 {
                let (lo, hi) = (e[..1 << d.n].iter().map(|x| x[i]).min().unwrap(), e.iter().map(|x| x[i]).max().unwrap());
                assert!(lo >= 0);
                span[i] = [span[i][0].min(lo), span[i][1].max(hi)];
                if known {
                    r.top[l][i] += if side == 0 { hi } else { -lo };
                }
            }
            let id = *self.tid.entry((e, d.n, r.over_k, add)).or_insert(self.e.len() as u32);
            if id == self.e.len() as u32 {
                let v: Vec<F> = e[..1 << d.n].iter().map(|e| self.exp(e, r.over_k)).collect();
                assert!(self.x.table(&v) == id);
                self.e.push(e.map(|e| std::array::from_fn(|i| (e[i] - add[i]) as i32)));
            }
            tab.push(id);
            let g = groups.iter().position(|g| *g == t.at[l] / 64).unwrap_or_else(|| {
                groups.push(t.at[l] / 64);
                groups.len() - 1
            });
            (g as u8, (t.at[l] % 64) as u8, id)
        };
        let l = (0..64).map(&mut entry).collect();
        assert!(groups.len() <= 4 && r.room(side) > 0);
        let c = self.x.class(d.n as u8, l);
        r.leaves[side].push(Leaf::D(c, std::array::from_fn(|g| d.w[groups[g.min(groups.len() - 1)]])));
        for i in 0..4 {
            let [lo, hi] = span[i].map(|x| x as i128);
            r.range[i] =
                if side == 0 { [r.range[i][0] + lo, r.range[i][1] + hi] } else { [r.range[i][0] - hi, r.range[i][1] - lo] };
        }
        if known {
            (0..4).for_each(|i| r.add[i] += add[i]);
            let at = t.at.iter().map(|x| *x as u16).collect();
            r.reads.push(Read { v: t.v.id, first: d.first, mask: (1 << d.n) - 1, at, tab, neg: side == 1 });
        }
    }
    fn end(&mut self, mut r: Row, o: Out) {
        let (one, mut g) = (self.x.one(), [[Leaf::Z; 9]; 10]);
        for s in 0..2 {
            for c in r.leaves[s].chunks(8) {
                r.gates[s].push(std::array::from_fn(|i| if i == 8 { Leaf::Z } else { *c.get(i).unwrap_or(&one) }));
            }
            for j in 0..5 {
                match r.gates[s].get(j) {
                    Some(x) => g[s + 2 * j] = *x,
                    None => g[s + 2 * j][8] = one,
                }
            }
        }
        if let Out::Element(..) = o {
            self.ranges.push(r.range);
        } else {
            let m = r.range.iter().flatten().map(|x| x.abs()).max().unwrap();
            assert!(m < if r.over_k { u64::MAX as i128 } else { 1 << 32 }, "an exponent may wrap around");
            self.largest[r.over_k as usize] = m.max(self.largest[r.over_k as usize]);
        }
        self.x.rows.push(g);
        self.steps.push((r, o));
    }
    /// Lays out the known terms of an equation, leaving keep leaves of side 1. What side 0 cannot take goes to side 1, against a
    /// multiple of q, and what neither can take goes first, under a link. add joins the first term.
    pub fn known(&mut self, mut r: Row, t: &[Term], keep: usize, mut add: Ex) -> Row {
        let link = t.len() + keep > r.room(0) + r.room(1);
        let first = if link { 79 } else { 0 };
        let side = |i: usize| if i < first { i >= 40 } else { i - first + link as usize >= r.room(0) } as usize;
        let sides: Vec<usize> = (0..t.len()).map(side).collect();
        for (x, _) in t.iter().zip(&sides).filter(|x| *x.1 == 1) {
            (0..4).filter(|i| x.co.iter().any(|c| c[*i] != 0)).for_each(|i| add[i] += Q);
        }
        let mut a = Row::default();
        for (i, x) in t.iter().enumerate() {
            self.put(if i < first { &mut a } else { &mut r }, x, sides[i], true, if i == 0 { add } else { [0; 4] });
            if i + 1 == first {
                assert!(!r.over_k);
                let w = self.words(192, false);
                a.leaves[1].push(Leaf::Fw(w));
                r.leaves[0].push(Leaf::Fw(w));
                r.elements.push(self.ranges.len());
                (r.range, r.top) = (a.range, a.top.clone());
                self.end(std::mem::take(&mut a), Out::Element(w, self.ranges.len(), None));
            }
        }
        r
    }
    /// Closes an equation whose limb i equals c times y (c is 1 or q) at the places at(i, .).
    pub fn close(&mut self, mut r: Row, y: &Var, limbs: usize, c: i64, at: impl Fn(usize, usize) -> usize) {
        assert!(r.bits(c) <= y.bits && (c == 1 || c == Q));
        for i in 0..limbs {
            terms(y, |l| at(i, l), |_| limb(i, c)).iter().for_each(|t| self.put(&mut r, t, 1, false, [0; 4]));
        }
        self.end(r, Out::Var(y.id, (0..limbs).map(|i| (0..64).map(|l| at(i, l)).collect()).collect(), c));
    }
    /// The matrices of stage s for each equation, where index(l, u) is the index that input and output u of equation l have.
    fn stage(s: usize, index: &dyn Fn(usize, usize) -> usize) -> Vec<[Ex; 4]> {
        let column = |l: usize, u: usize| {
            let mut a = limb(u, 1);
            for (n, h) in [(2 * s, 2), (2 * s + 1, 1)] {
                for j in (0..4).filter(|j| j & h == 0) {
                    let t = a[j | h] * root(index(l, j), n) % Q;
                    (a[j], a[j | h]) = ((a[j] + t) % Q, (a[j] + Q - t) % Q);
                }
            }
            a
        };
        (0..64).map(|l| std::array::from_fn(|u| column(l, u))).collect()
    }
    /// The first stages of the transform of n polynomials, each the sum of c times v over x. They are held polynomial by
    /// polynomial in layout 0 or, if planes is set, as in the hashes. The result is in layout stages (3 after the fourth).
    pub fn stages(&mut self, mut x: Vec<(Var, i64)>, n: usize, planes: bool, stages: usize) -> Var {
        for s in 0..stages {
            let mixed = planes && s == 0;
            // a group of equations serves one polynomial, or half of each of two
            let poly = |k: usize, l: usize| if mixed { k % 4 * 2 + l / 32 } else { k };
            let index = |k: usize, l: usize, u: usize| if mixed { 64 * u + k / 4 * 32 + l % 32 } else { ix(s, 64 * u + l) };
            let mut rows = vec![];
            for k in 0..n {
                let (m, mut t) = (Program::stage(s, &|l, u| index(k, l, u)), vec![]);
                for u in 0..4 {
                    let at = |l: usize| if mixed { plane_place(poly(k, l), index(k, l, u)) } else { 256 * k + 64 * u + l };
                    x.iter().for_each(|(v, c)| t.extend(terms(v, at, |l| m[l][u].map(|a| a * c % Q))));
                }
                rows.push(self.known(Row::default(), &t, 40, [0; 4]));
            }
            let (y, mut place) = (self.binary(4 * n, rows.iter().map(|r| r.bits(1)).max().unwrap(), 10), [0; 256]);
            (0..256).for_each(|p| place[ix((s + 1).min(3), p)] = p);
            for (k, r) in rows.into_iter().enumerate() {
                self.close(r, &y, 4, 1, |j, l| 256 * poly(k, l) + place[index(k, l, j)]);
            }
            x = vec![(y, 1)];
        }
        x.pop().unwrap().0
    }
    /// Output j of the last stage for polynomial k, as an equation over K.
    fn last_stage(&mut self, v: &Var, k: usize, j: usize, keep: usize, add: i64) -> Row {
        let m = Program::stage(3, &|l, u| ix(3, 64 * u + l));
        let t: Vec<Term> = (0..4).flat_map(|u| terms(v, |l| 256 * k + 64 * u + l, |l| limb(0, m[l][u][j]))).collect();
        self.known(Row { over_k: true, ..Default::default() }, &t, keep, limb(0, add))
    }
    /// The last stage for n polynomials, as exponents of elements of K. Returns (first word, number) for each 64 places.
    pub fn bases(&mut self, v: &Var, n: usize) -> Vec<(u32, usize)> {
        let k = self.binary(4 * n, 6, 6);
        let mut one = |g: usize| {
            let (mut r, w, id) = (self.last_stage(v, g / 4, g % 4, 7, 0), self.words(64, false), self.ranges.len());
            assert!(r.bits(Q) <= 6);
            terms(&k, |l| 64 * g + l, |_| limb(0, Q)).iter().for_each(|t| self.put(&mut r, t, 1, false, [0; 4]));
            r.leaves[1].push(Leaf::Fr(w, 0, false));
            self.end(r, Out::Element(w, id, Some((k.id, 64 * g))));
            (w, id)
        };
        (0..4 * n).map(&mut one).collect()
    }
    /// The last stage for one polynomial, as strings of 23 bits in which those of the mask count negatively.
    pub fn residues(&mut self, v: &Var, mask: i64) -> Var {
        let wt: Vec<i64> = (0..23).map(|b| if mask >> b & 1 == 1 { -1 << b } else { 1 << b }).collect();
        let planes = (0..4).map(|_| self.words(23, false)).collect();
        let (x, k) = (self.wrap(planes, &wt, true, 23, -mask, true), self.binary(4, 6, 6));
        for j in 0..4 {
            let mut r = self.last_stage(v, 0, j, 29, mask);
            assert!(r.bits(Q) <= 6);
            for (y, c) in [(&x, 1), (&k, Q)] {
                terms(y, |l| 64 * j + l, |_| limb(0, c)).iter().for_each(|t| self.put(&mut r, t, 1, false, [0; 4]));
            }
            self.end(r, Out::Residue(x.id, mask as u32, k.id, 64 * j));
        }
        x
    }
    /// An equation over K that starts with the product of group g of such strings and the exponents of a base.
    pub fn product(&mut self, x: &Var, mask: i64, g: usize, base: (u32, usize)) -> Row {
        let (bit, one) = (self.x.class(1, (0..64).map(|l| (0, l, 2)).collect()), self.x.one());
        let mut r = Row { over_k: true, top: vec![limb(0, ((1 << x.bits) - 1 - mask) * (Q - 1)); 64], ..Default::default() };
        for side in 0..2 {
            let bits: Vec<usize> = (0..x.bits).filter(|b| (mask >> b & 1) as usize == side).collect();
            for c in bits.chunks(4) {
                r.gates[side].push(std::array::from_fn(|i| match c.get(i / 2) {
                    _ if i == 8 => one,
                    None => Leaf::Z,
                    Some(b) if i % 2 == 0 => Leaf::D(bit, [x.d[*b].w[g]; 4]),
                    Some(b) => Leaf::Fr(base.0, *b as u8, true),
                }));
            }
            let (m, sign) = (bits.iter().map(|b| 1i64 << b).sum::<i64>(), 1 - 2 * side as i64);
            let [lo, hi] = self.ranges[base.1][0].map(|e| e * (m * sign) as i128);
            r.range[0] = [r.range[0][0] + lo.min(hi).min(0), r.range[0][1] + lo.max(hi).max(0)];
            r.powers.push((x.id, 64 * g, base.1, m * sign));
        }
        r
    }
    /// Hands the lane to the region, and lays the region out in blocks of the given number of words.
    pub fn place(&mut self, words: usize) {
        self.r.x = Some(std::mem::take(&mut self.x));
        self.tid = HashMap::new();
        self.r.place(words, 1);
    }
    /// All words of the region, for several witnesses at once. Each comes with its input words, and with the bits of the input
    /// variables place by place.
    pub fn solve(&self, vars: &[Var], jobs: Vec<(Vec<u64>, Vec<Vec<u32>>)>) -> Vec<Vec<u64>> {
        let start = |(w, inputs): (Vec<u64>, Vec<Vec<u32>>)| {
            let mut v: Vec<Vec<u32>> = self.vars.iter().map(|x| vec![0; 64 * x.planes.len()]).collect();
            vars.iter().zip(inputs).for_each(|(x, y)| v[x.id] = y);
            (w, v, vec![[[0i64; 4]; 64]; self.ranges.len()])
        };
        let mut jobs: Vec<_> = jobs.into_iter().map(start).collect();
        for (r, o) in &self.steps {
            jobs.iter_mut().for_each(|(w, v, ge)| self.step(r, o, w, v, ge));
        }
        for (w, v, _) in &mut jobs {
            for x in self.vars.iter().filter(|x| self.free[x.id]) {
                for (g, c) in x.planes.iter().zip(v[x.id].chunks(64)) {
                    w[*g as usize..][..x.bits].copy_from_slice(&bit_planes(c)[..x.bits]);
                }
            }
            self.r.run(w);
        }
        jobs.into_iter().map(|j| j.0).collect()
    }
    /// Solves one group of equations; v holds the variables, and ge the exponents of the elements.
    fn step(&self, r: &Row, o: &Out, w: &mut [u64], v: &mut [Vec<u32>], ge: &mut [[Ex; 64]]) {
        let mut sum = [[[0u32; 4]; 64]; 2];
        for i in &r.reads {
            let x = &v[i.v];
            for ((a, p), t) in sum[i.neg as usize].iter_mut().zip(&i.at).zip(&i.tab) {
                let e = &self.e[*t as usize][(x[*p as usize] >> i.first & i.mask) as usize];
                (0..4).for_each(|k| a[k] += e[k] as u32);
            }
        }
        let mut a = r.elements.first().map_or([[0; 4]; 64], |e| ge[*e]);
        (0..64).for_each(|l| (0..4).for_each(|k| a[l][k] += r.add[k] + sum[0][l][k] as i64 - sum[1][l][k] as i64));
        for &(x, p, g, m) in &r.powers {
            (0..64).for_each(|l| a[l][0] += (v[x][p + l] as i64 & m.abs()) * ge[g][l][0] * m.signum());
        }
        match o {
            Out::Var(y, at, c) => {
                for (k, at) in at.iter().enumerate() {
                    (0..64).for_each(|l| v[*y][at[l]] = if *c == 1 { a[l][k] } else { a[l][k] / Q } as u32);
                }
            }
            &Out::Element(x, id, quotient) => {
                for l in 0..64 {
                    if let Some((k, p)) = quotient {
                        (v[k][p + l], a[l][0]) = ((a[l][0] / Q) as u32, a[l][0] % Q);
                    }
                    let y = self.exp(&a[l], r.over_k);
                    (0..if r.over_k { 1 } else { 3 }).for_each(|i| w[x as usize + 64 * i + l] = y.0[i]);
                }
                ge[id] = a;
            }
            &Out::Residue(x, mask, k, p) => {
                (0..64).for_each(|l| (v[x][p + l], v[k][p + l]) = ((a[l][0] % Q) as u32 ^ mask, (a[l][0] / Q) as u32));
            }
        }
    }
}
/// Word b has bit b of each of 64 numbers.
fn bit_planes(c: &[u32]) -> [u64; 32] {
    let mut a: [u64; 32] = std::array::from_fn(|i| c[i] as u64 | (c[32 + i] as u64) << 32);
    for (s, m) in [
        (16, 0x0000ffff0000ffffu64),
        (8, 0x00ff00ff00ff00ff),
        (4, 0x0f0f0f0f0f0f0f0f),
        (2, 0x3333333333333333),
        (1, 0x5555555555555555),
    ] {
        for i in (0..32).filter(|i| i & s == 0) {
            let t = (a[i] >> s ^ a[i + s]) & m;
            (a[i], a[i + s]) = (a[i] ^ t << s, a[i + s] ^ t);
        }
    }
    a
}
/// The weights whose sums are exactly the integers 0..=b (Lemma 10), and the bits that give a value.
pub fn range_weights(b: i64) -> Vec<i64> {
    let n = width(b + 1) - 1;
    (0..n).map(|i| 1 << i).chain([b + 1 - (1 << n)]).collect()
}
pub fn range_bits(wt: &[i64], v: i64) -> u32 {
    let n = wt.len() - 1;
    (if v >> n == 0 { v } else { (v - wt[n]) | 1 << n }) as u32
}
