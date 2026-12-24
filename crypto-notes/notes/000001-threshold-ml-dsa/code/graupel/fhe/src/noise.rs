//! The noise certificate: a bound on the noise of each ciphertext, computed from public values alone.
//!
//! A ciphertext carries a bound on the integer element v = pi^e (c0 + c1 sk) at each complex embedding j:
//!
//! v(j) = a(j) + (b(j) + d(j)) sk(j) + f(j) + r(j), with |d(j)| <= g(j) and |r(j)| <= e(j).
//!
//! Here a and b are public complex numbers, which follow the roundings of each division exactly. The
//! *foreign* term f sums values of sk at other embeddings, which automorphisms bring in. It is at most the
//! root of f2(j) times the root of the energy of sk on a multiset of embeddings. The bounds hold for all keys
//! and errors within [KEY_BOUNDS].
//!
//! The order of each sum is fixed, so all processors and all counts of threads give equal bits.
use crate::kernel::{ROW, power_of_generator, vectorized};
use crate::memory::Buffer;
use crate::parallel::*;
use crate::plaintext::{Cyclotomic5, ODD, PiPower, ROWS, twist};
use std::borrow::Cow;
use std::sync::Arc;

mod embedding;
use embedding::KEPT_ROWS;
pub use embedding::{Complex, Embedded, Embedding, H, Single, conjugate};

/// The relative slack carried for floating point.
pub const ETA: f64 = 1.0 / (1u64 << 30) as f64;
/// The error of the embedding of a vector of 61,440 fractions of size at most 1/2: 2^-44 for each coefficient and
/// 2^-45 of the l1 norm, which together stay under 2^-27.
pub const EPS_FRAC: f64 = 1.0 / (1u64 << 27) as f64;
/// A digit whose worst case after the division is below this takes that worst case, with no transform. 2^9.5
/// is 1/64 of a usual rounding term, so the bound grows by 1.5% at most at that step.
pub const SKIP: f64 = 724.0;
/// The mark of a conjugated index in a permutation of the kept embeddings.
const CONJUGATED: u32 = 1 << 31;
/// The embeddings that one task takes. They lie in one class.
const BLOCK: usize = 256;

/// The bounds on keys and errors that the certificate takes as given.
pub struct KeyBounds {
    /// The largest size |sk(j)| of the evaluation key at one embedding j.
    pub smax: f64,
    /// The largest energy of sk on one row of 256 embeddings.
    pub ex: f64,
    /// The energy of sk on the kept half of the embeddings.
    pub etot: f64,
    /// The largest size of the opening key at one embedding.
    pub s2max: f64,
    /// The norm of the error of a stored row.
    pub row: f64,
    /// The error of a derived row has size at most one times this at each embedding (the field one below).
    pub derived: f64,
    /// The norm of the short value of a seed row, in units of SEED_WIDTH.
    pub prf: f64,
    /// The root of H, which is the largest ratio of an embedding to the norm of an integer vector.
    pub one: f64,
}

pub const KEY_BOUNDS: KeyBounds = KeyBounds {
    smax: 643.8,
    ex: 2.255e6,
    etot: 2.3068e8,
    s2max: 902.5,
    row: 42_200.0,
    derived: 84_400.0,
    prf: 9_380.0,
    one: 175.28,
};
/// The width of a seed row's value: 4.53 times the largest singular value of the product by pi.
pub const SEED_WIDTH: f64 = 284.229_464_385_960_9;

/// For each kept index, the kept index that a map reads, from the index that it reads among all.
pub fn kept_permutation(source: impl Fn(usize) -> usize) -> Vec<u32> {
    let kept = |s: usize| if s < H { s as u32 } else { conjugate(s) as u32 | CONJUGATED };
    (0..H).map(|j| kept(source(j))).collect()
}

#[inline(always)]
fn unmarked(q: u32) -> usize {
    (q & !CONJUGATED) as usize
}

pub fn permuted(values: &[f64], permutation: &[u32]) -> Vec<f64> {
    permutation.iter().map(|&q| values[unmarked(q)]).collect()
}

/// An element of Z[zeta_5] takes one value on each *class* of kept embeddings.
#[inline(always)]
pub fn class(j: usize) -> usize {
    j / ROW / 60
}

/// A scalar of Z[zeta_5] at the two classes, with its error bound.
pub type Scalar = ([Complex; 2], f64);

pub fn scalar(x: Cyclotomic5) -> Scalar {
    let value = |class: usize| {
        let term = |b: usize| Complex::root(power_of_generator(5, b + class), 5).scale(x[b] as f64);
        (0..4).fold(Complex::default(), |sum, b| sum.add(term(b)))
    };
    ([value(0), value(1)], x.iter().map(|k| k.abs() as f64).sum::<f64>() / (1u64 << 48) as f64)
}

/// The generator of the ideal pi^e at the two classes: pi^e times a power of the unit zeta_5 + zeta_5^4.
pub fn pi_power(e: u32) -> [Complex; 2] {
    let power = |start: Complex, t: Complex, e: u32| (0..e).fold(start, |a, _| a.mul(t));
    let (pi, unit) = (scalar(PiPower::new(1).value).0, scalar([1, 0, 1, 0]).0);
    [0, 1].map(|c| power(power(Complex::new(1.0, 0.0), pi[c], e), unit[c], twist(e)))
}

/// A bound on the size of a factor that is known within an error. The last term pays for the error's effect
/// on a and b out of the slack that e and g carry.
#[inline(always)]
fn size(factor: Complex, error: f64) -> f64 {
    factor.abs() + error + error / ETA
}

#[inline(always)]
fn slack(g: f64, part: Complex) -> f64 {
    g * (1.0 + ETA) + ETA * part.l1()
}

/// A bound on the energy of sk on a multiset of embeddings, layer by layer.
fn energy(counts: &[u32]) -> f64 {
    let (kb, layers) = (&KEY_BOUNDS, *counts.iter().max().unwrap_or(&0) as usize);
    let mut energies = vec![0.0; layers + 1];
    for row in counts.chunks(ROW) {
        // How many embeddings of the row occur at least this often.
        let mut reach = vec![0usize; layers + 2];
        row.iter().for_each(|&c| reach[c as usize] += 1);
        for layer in (1..=layers).rev() {
            reach[layer] += reach[layer + 1];
            energies[layer] += (reach[layer] as f64 * kb.smax * kb.smax).min(kb.ex);
        }
    }
    energies[1..].iter().fold(0.0, |total, energy| total + energy.min(kb.etot))
}

/// The foreign term: the sum f2 of its squared factors at each j, and how often each kept index occurs among
/// the embeddings that the term at index 0 reads.
#[derive(Clone)]
pub struct Foreign {
    squares: Buffer<f64>,
    counts: Arc<Vec<u32>>,
}

#[cfg(test)]
impl Foreign {
    /// The sums of squared factors, and the counts of kept indices.
    pub fn parts(&self) -> (&[f64], &[u32]) {
        (&self.squares, &self.counts)
    }
}

#[derive(Clone)]
pub struct NoiseBound {
    pub a: Buffer<Complex>,
    pub b: Buffer<Complex>,
    pub g: Buffer<f64>,
    pub e: Buffer<f64>,
    pub foreign: Option<Foreign>,
    /// The key is now the opening key, so only a read-out may follow.
    pub sub: bool,
}

/// The values of a, b, g and e on one block of embeddings.
#[derive(Clone, Copy)]
struct Block<'a>(&'a [Complex; BLOCK], &'a [Complex; BLOCK], &'a [f64; BLOCK], &'a [f64; BLOCK]);
struct BlockMut<'a>(
    &'a mut [Complex; BLOCK],
    &'a mut [Complex; BLOCK],
    &'a mut [f64; BLOCK],
    &'a mut [f64; BLOCK],
);

impl BlockMut<'_> {
    /// Starts a sum at this value of a and of e.
    #[inline(always)]
    fn start(&mut self, a: Complex, e: f64) {
        (*self.0, *self.1, *self.2, *self.3) =
            ([a; BLOCK], [Complex::default(); BLOCK], [0.0; BLOCK], [e; BLOCK]);
    }

    #[inline(always)]
    fn seal(&mut self) {
        for t in 0..BLOCK {
            (self.2[t], self.3[t]) = (slack(self.2[t], self.1[t]), slack(self.3[t], self.0[t]));
        }
    }
}

/// Runs a rule on numbered items, with vector instructions. The rule must be inline(always).
fn each<T: Send>(items: Vec<T>, rule: impl Fn(usize, T) + Sync) {
    items.into_par_iter().enumerate().with_min_len(8).for_each(|(i, item)| {
        vectorized(
            #[inline(always)]
            || rule(i, item),
        )
    });
}

/// The blocks of a list of values.
fn blocks_of(values: &mut [f64]) -> Vec<&mut [f64; BLOCK]> {
    values.as_chunks_mut().0.iter_mut().collect()
}

impl NoiseBound {
    /// A bound whose values are unknown.
    fn unset(foreign: Option<Foreign>) -> NoiseBound {
        NoiseBound {
            a: Buffer::new(),
            b: Buffer::new(),
            g: Buffer::new(),
            e: Buffer::new(),
            foreign,
            sub: false,
        }
    }

    #[inline(always)]
    fn block(&self, i: usize) -> Block<'_> {
        Block(
            &self.a.as_chunks().0[i],
            &self.b.as_chunks().0[i],
            &self.g.as_chunks().0[i],
            &self.e.as_chunks().0[i],
        )
    }

    fn blocks(&mut self) -> Vec<BlockMut<'_>> {
        let (a, b) = (self.a.as_chunks_mut().0, self.b.as_chunks_mut().0);
        let all = a.iter_mut().zip(b).zip(blocks_of(&mut self.g)).zip(blocks_of(&mut self.e));
        all.map(|(((a, b), g), e)| BlockMut(a, b, g, e)).collect()
    }

    pub fn zero() -> NoiseBound {
        let mut out = Self::unset(None);
        out.blocks().iter_mut().for_each(|block| block.start(Complex::default(), 0.0));
        out
    }

    /// An element known only by a bound on each embedding.
    pub fn opaque(e: f64) -> NoiseBound {
        let mut out = Self::zero();
        out.e.fill(e);
        out.seal()
    }

    /// Restores the slack for floating point: g >= ETA |b|_1 and e >= ETA |a|_1.
    pub fn seal(mut self) -> NoiseBound {
        each(
            self.blocks(),
            #[inline(always)]
            |_, mut block| block.seal(),
        );
        if let Some(f) = &mut self.foreign {
            f.squares.iter_mut().for_each(|x| *x *= 1.0 + ETA);
        }
        self
    }

    /// The bound once a public element with these embeddings has joined v.
    pub fn plus_public(&self, (values, error): &Embedded) -> NoiseBound {
        let mut bound = self.clone();
        for ((a, e), value) in bound.a.iter_mut().zip(bound.e.iter_mut()).zip(values) {
            (*a, *e) = (a.add(*value), *e + (error + ETA * value.abs()));
        }
        bound.seal()
    }

    /// Moves the foreign term into e.
    pub fn fold_in_place(&mut self) {
        let Some(foreign) = self.foreign.take() else { return };
        let energy = energy(&foreign.counts);
        each(
            blocks_of(&mut self.e),
            #[inline(always)]
            |i, e| {
                let squares = &foreign.squares.as_chunks::<BLOCK>().0[i];
                for t in 0..BLOCK {
                    e[t] += (squares[t] * energy).sqrt();
                }
            },
        );
    }

    pub fn fold(&self) -> Cow<'_, NoiseBound> {
        let mut bound = Cow::Borrowed(self);
        if self.foreign.is_some() {
            bound.to_mut().fold_in_place();
        }
        bound
    }

    /// The foreign term of a sum, where size(i, j) bounds the factor of input i at j.
    fn foreign_sum(xs: &[&NoiseBound], size: impl Fn(usize, usize) -> f64) -> Option<Foreign> {
        let any = xs.iter().any(|x| x.foreign.is_some());
        let (mut squares, mut counts) = any.then(|| (Buffer::filled(0.0), vec![0; H]))?;
        for (i, f) in xs.iter().enumerate().filter_map(|(i, x)| Some((i, x.foreign.as_ref()?))) {
            for (j, (y, x)) in squares.iter_mut().zip(f.squares.iter()).enumerate() {
                *y += size(i, j) * size(i, j) * x;
            }
            counts.iter_mut().zip(&*f.counts).for_each(|(a, b)| *a += b);
        }
        Some(Foreign { squares, counts: Arc::new(counts) })
    }

    /// The sum of k_i x_i, plus k0.
    pub fn lincomb(xs: &[&NoiseBound], k: &[Scalar], k0: [Complex; 2]) -> NoiseBound {
        let sizes = Vec::from_iter(k.iter().map(|(k, error)| k.map(|k| size(k, *error))));
        let mut out = Self::unset(Self::foreign_sum(xs, |i, j| sizes[i][class(j)]));
        each(
            out.blocks(),
            #[inline(always)]
            |i, mut out| {
                let c = class(i * BLOCK);
                out.start(k0[c], 0.0);
                for ((x, k), size) in xs.iter().zip(k).zip(&sizes) {
                    let (x, k, size) = (x.block(i), k.0[c], size[c]);
                    for t in 0..if size == 0.0 { 0 } else { BLOCK } {
                        (out.0[t], out.1[t]) = (out.0[t].add(x.0[t].mul(k)), out.1[t].add(x.1[t].mul(k)));
                        (out.2[t], out.3[t]) = (out.2[t] + size * x.2[t], out.3[t] + size * x.3[t]);
                    }
                }
            },
        );
        out
    }

    /// Many sums of the same inputs, none with a foreign term, in one pass over them. Each result is sealed.
    pub fn lincomb_many(xs: &[&NoiseBound], jobs: &[(Vec<Scalar>, Scalar)]) -> Vec<NoiseBound> {
        assert!(xs.iter().all(|x| x.foreign.is_none()));
        let mut out = Vec::from_iter(jobs.iter().map(|_| Self::unset(None)));
        let mut blocks = Vec::from_iter((0..H / BLOCK).map(|_| Vec::with_capacity(jobs.len())));
        for parts in out.iter_mut().map(Self::blocks) {
            blocks.iter_mut().zip(parts).for_each(|(block, part)| block.push(part));
        }
        each(
            blocks,
            #[inline(always)]
            |i, outs| {
                let c = class(i * BLOCK);
                for ((k, (k0, e0)), mut out) in jobs.iter().zip(outs) {
                    out.start(k0[c], *e0);
                    for (x, (k, error)) in xs.iter().zip(k) {
                        let (x, k, size) = (x.block(i), k[c], size(k[c], *error));
                        for t in 0..if size == 0.0 { 0 } else { BLOCK } {
                            (out.0[t], out.1[t]) = (out.0[t].add(x.0[t].mul(k)), out.1[t].add(x.1[t].mul(k)));
                            (out.2[t], out.3[t]) =
                                (size.mul_add(x.2[t], out.2[t]), size.mul_add(x.3[t], out.3[t]));
                        }
                    }
                    out.seal();
                }
            },
        );
        out
    }

    /// The sum of p_i x_i for plaintexts p_i. The values of a plaintext on row r are stored at row index(r).
    pub fn ptdot(xs: &[&NoiseBound], ps: &[&Embedded], index: impl Fn(usize) -> usize + Sync) -> NoiseBound {
        let sizes =
            Vec::from_iter(ps.iter().map(|(p, error)| Vec::from_iter(p.iter().map(|&c| size(c, *error)))));
        let mut out = Self::unset(Self::foreign_sum(xs, |i, j| sizes[i][index(j / ROW) * ROW + j % ROW]));
        each(
            out.blocks(),
            #[inline(always)]
            |i, mut out| {
                out.start(Complex::default(), 0.0);
                for ((x, p), size) in xs.iter().zip(ps).zip(&sizes) {
                    let (p, size) =
                        (&p.0.as_chunks::<ROW>().0[index(i)], &size.as_chunks::<ROW>().0[index(i)]);
                    let x = x.block(i);
                    for t in 0..BLOCK {
                        (out.0[t], out.1[t]) =
                            (out.0[t].add(x.0[t].mul(p[t])), out.1[t].add(x.1[t].mul(p[t])));
                        (out.2[t], out.3[t]) =
                            (size[t].mul_add(x.2[t], out.2[t]), size[t].mul_add(x.3[t], out.3[t]));
                    }
                }
            },
        );
        out
    }

    /// The sum of the products x_k y_k, plus rest, sealed.
    pub fn mul_sum(pairs: &[(&NoiseBound, &NoiseBound)], rest: Option<&NoiseBound>) -> NoiseBound {
        // A list of folded bounds in line would have long unset places, which take along old bytes of the stack.
        let folded = |x: &NoiseBound| x.foreign.is_some().then(|| Box::new(x.fold().into_owned()));
        let folded = Vec::from_iter(pairs.iter().map(|(x, y)| [folded(x), folded(y)]));
        let pairs = pairs.iter().zip(&folded);
        let pairs = Vec::from_iter(
            pairs.map(|((x, y), [a, b])| (a.as_deref().unwrap_or(x), b.as_deref().unwrap_or(y))),
        );
        let (rest, mut out) = (rest.map(Self::fold), Self::unset(None));
        each(
            out.blocks(),
            #[inline(always)]
            |i, mut out| {
                out.start(Complex::default(), 0.0);
                for (x, y) in &pairs {
                    let (x, y) = (x.block(i), y.block(i));
                    for t in 0..BLOCK {
                        let (xa, xb, xg, xe, ya, yb, yg, ye) =
                            (x.0[t], x.1[t], x.2[t], x.3[t], y.0[t], y.1[t], y.2[t], y.3[t]);
                        let cross = Complex::new(
                            xa.re * yb.re - xa.im * yb.im + ya.re * xb.re - ya.im * xb.im,
                            xa.re * yb.im + xa.im * yb.re + ya.re * xb.im + ya.im * xb.re,
                        );
                        (out.0[t], out.1[t]) = (out.0[t].add(xa.mul(ya)), out.1[t].add(cross));
                        // The product of the two terms of sk is of the order sk^2, and one factor takes its
                        // bound.
                        let (a1, a2, o1, o2) = (xa.abs(), ya.abs(), xb.abs() + xg, yb.abs() + yg);
                        out.2[t] += a1 * yg + a2 * xg + o1 * KEY_BOUNDS.smax * o2 + xe * o2 + ye * o1;
                        out.3[t] += a1 * ye + a2 * xe + xe * ye;
                    }
                }
                if let Some(rest) = &rest {
                    let r = rest.block(i);
                    for t in 0..BLOCK {
                        (out.0[t], out.1[t]) = (out.0[t].add(r.0[t]), out.1[t].add(r.1[t]));
                        (out.2[t], out.3[t]) = (out.2[t] + r.2[t], out.3[t] + r.3[t]);
                    }
                }
                out.seal();
            },
        );
        out
    }

    /// The image under a map. The term of sk at the own embedding becomes foreign.
    pub fn rotated(&self, p: &[u32]) -> NoiseBound {
        let mut counts = vec![0; H];
        counts[unmarked(p[0])] += 1;
        if let Some(f) = &self.foreign {
            f.counts.iter().zip(p).for_each(|(&c, &q)| counts[unmarked(q)] += c);
        }
        let (mut out, mut squares) = (Self::unset(None), Buffer::new());
        each(
            Vec::from_iter(out.blocks().into_iter().zip(blocks_of(&mut squares))),
            #[inline(always)]
            |i, (mut out, squares)| {
                out.start(Complex::default(), 0.0);
                for (t, &q) in p[i * BLOCK..][..BLOCK].iter().enumerate() {
                    let j = unmarked(q);
                    let own = self.b[j].abs() + self.g[j];
                    out.0[t] = if q & CONJUGATED != 0 { self.a[j].conj() } else { self.a[j] };
                    out.3[t] = self.e[j];
                    squares[t] = own * own + self.foreign.as_ref().map_or(0.0, |f| f.squares[j]);
                }
            },
        );
        out.foreign = Some(Foreign { squares, counts: Arc::new(counts) });
        out
    }

    /// A division: divides by the product m >= 1 of the dropped primes of the chain, adds pi^e times the
    /// key's term less tau0 + tau1 sk, and seals. tau holds the embeddings of the fractions that the division
    /// rounds away, each with its allowance.
    pub fn moddown(
        mut self,
        m: f64,
        e: u32,
        [(t0, n0), (t1, n1)]: &[(Single, f64); 2],
        key: Option<&[f64]>,
        sub: bool,
    ) -> NoiseBound {
        let (k, pi) = (1.0 / m, pi_power(e));
        let up = k * (1.0 + 4.0 * f64::EPSILON);
        each(
            self.blocks(),
            #[inline(always)]
            |i, mut x| {
                let (pi, u0, u1) = (pi[class(i * BLOCK)], t0.at(i * BLOCK, BLOCK), t1.at(i * BLOCK, BLOCK));
                let size = pi.abs() * (1.0 + ETA);
                for t in 0..BLOCK {
                    (x.0[t], x.1[t], x.2[t], x.3[t]) =
                        (x.0[t].scale(k), x.1[t].scale(k), x.2[t] * up, x.3[t] * up);
                }
                if let Some(key) = key {
                    for (e, key) in x.3.iter_mut().zip(&key[i * BLOCK..]) {
                        *e += size * key;
                    }
                }
                for t in 0..BLOCK {
                    let u = Complex::new(u0[0][t] as f64, u0[1][t] as f64);
                    x.3[t] += ETA * x.0[t].abs() + size * (n0 + t0.err + EPS_FRAC + ETA * u.abs());
                    x.0[t] = x.0[t].sub(pi.mul(u));
                }
                for t in 0..BLOCK {
                    let u = Complex::new(u1[0][t] as f64, u1[1][t] as f64);
                    if sub {
                        x.3[t] += size * (u.abs() + n1 + t1.err + EPS_FRAC) * KEY_BOUNDS.s2max;
                    } else {
                        x.2[t] += ETA * x.1[t].abs() + size * (n1 + t1.err + EPS_FRAC + ETA * u.abs());
                        x.1[t] = x.1[t].sub(pi.mul(u));
                    }
                }
                x.seal();
            },
        );
        if let Some(f) = &mut self.foreign {
            f.squares.iter_mut().for_each(|v| *v *= up * up * (1.0 + ETA));
        }
        self.sub = sub;
        self
    }

    /// Bounds on the norm and on coefficient 0 of the polynomial in X that sums w[row] times the rows of v /
    /// pi^e. dual is the dual element of the weights w. An output's last drop of a prime folds its foreign
    /// term, and only the switch to the opening key, which has no map, may follow. So none is left here.
    pub fn readout(&self, dual: &[(Complex, f64)]) -> [f64; 2] {
        assert!(self.foreign.is_none(), "an output folds its foreign term before its read-out");
        let kb = &KEY_BOUNDS;
        let finite = |j: usize| (self.a[j].abs() + self.b[j].abs() + self.g[j] + self.e[j]).is_finite();
        if !(0..H).all(finite) {
            return [f64::INFINITY; 2];
        }
        // For each power of X, the public part and three sums over the rows.
        let (mut public, mut o) = ([Complex::default(); ROW], [[0.0; ROW]; 3]);
        vectorized(
            #[inline(always)]
            || {
                for (r, &(l, error)) in dual.iter().enumerate() {
                    // A row of the other half is the conjugate of a kept row, read backward.
                    let (kept, size) = (r < KEPT_ROWS, size(l, error));
                    let row = if kept { r } else { conjugate(r * ROW) / ROW };
                    let x = self.block(row);
                    for i in 0..ROW {
                        let k = if kept { i } else { ROW - 1 - i };
                        let own = x.1[k].abs() + x.2[k];
                        public[i] = public[i].add(l.mul(if kept { x.0[k] } else { x.0[k].conj() }));
                        o[0][i] += size * x.3[k];
                        o[1][i] += size * own * kb.smax;
                        o[2][i] += size * size * own * own;
                    }
                }
            },
        );
        let l2 = |x: [f64; ROW]| (x.iter().map(|x| x * x).sum::<f64>() / ROW as f64).sqrt();
        let most = |k: usize| o[k].into_iter().fold(0.0, f64::max);
        let sum = |k: usize| o[k].iter().sum::<f64>();
        let full = 2.0 * kb.etot;
        let norm =
            l2(public.map(Complex::abs)) + l2(o[0]) + l2(o[1]).min((most(2) * full / ROW as f64).sqrt());
        let first = (public.iter().fold(Complex::default(), |a, &x| a.add(x)).abs()
            + sum(0)
            + sum(1).min((sum(2) * full).sqrt()))
            / ROW as f64;
        [norm * (1.0 + ETA), first.min(norm) * (1.0 + ETA)]
    }
}

/// k times the root of base plus the sum of q2 (|x(j)| + error)^2 over the listed (error, q2, x), at each
/// kept j.
pub fn digit_sizes(base: f64, large: &[(f64, f64, Single)], k: f64) -> Vec<f64> {
    let mut out = vec![0.0; H];
    each(
        blocks_of(&mut out),
        #[inline(always)]
        |i, out| {
            for (error, q2, x) in large {
                let [re, im] = x.at(i * BLOCK, BLOCK);
                for t in 0..BLOCK {
                    let size = (re[t].mul_add(re[t], im[t] * im[t]) as f64 * (1.0 + 1e-6)).sqrt() + error;
                    out[t] += q2 * (size * size);
                }
            }
            for out in out {
                *out = (base + *out).sqrt() * k;
            }
        },
    );
    out
}

/// The values at the 240 odd embeddings of the functional with weights w on the rows, over pi^e, with error
/// bounds.
pub fn dual(w: &[i64], e: u32) -> Vec<(Complex, f64)> {
    let (l1, pi) = (w.iter().map(|x| x.abs() as f64).sum::<f64>(), pi_power(e));
    let factors = ODD.map(|(r, _)| {
        let root = |k: usize| Complex::root(r - power_of_generator(r, k), r);
        Vec::from_iter((0..2 * r).map(|k| Complex::new(root(k).re - 1.0, root(k).im).scale(1.0 / r as f64)))
    });
    let value = |o: usize| {
        let term = |b: usize| {
            let factor = |f: usize| factors[f][b / ODD[f].1 % (ODD[f].0 - 1) + o / ODD[f].1 % (ODD[f].0 - 1)];
            (0..3).fold(Complex::new(w[b] as f64, 0.0), |a, f| a.mul(factor(f)))
        };
        let (v, pi) = ((0..ROWS).fold(Complex::default(), |sum, b| sum.add(term(b))), pi[o % KEPT_ROWS / 60]);
        let pi = if o < KEPT_ROWS { pi } else { pi.conj() };
        (v.mul(pi.conj()).scale(1.0 / (pi.abs() * pi.abs())), l1 / (1u64 << 42) as f64 / pi.abs())
    };
    (0..ROWS).map(value).collect()
}

#[cfg(test)]
mod listed;
#[cfg(test)]
mod tests;

/// Fixed inputs through the certificate's floating-point steps (embedding, division by moddown, read-out). A
/// vector test pins their bits.
#[doc(hidden)]
pub fn probe() -> Vec<f64> {
    let embedding = Embedding::new();
    let x = Vec::from_iter((0..crate::plaintext::DEGREE).map(|i| ((i * 7_919) % 1_001) as f64 - 500.0));
    let (values, err) = embedding.embed(&x);
    let mut out = Vec::from_iter(values.iter().flat_map(|z| [z.re, z.im]));
    out.push(err);
    let fractions = Vec::from_iter(
        (0..crate::plaintext::DEGREE).map(|i| ((i * 104_729) % 1_000) as f32 / 2_000.0 - 0.25),
    );
    let tau = [(embedding.embed_fractions(&fractions), 0.5), (embedding.embed_fractions(&fractions), 0.5)];
    let mut start = NoiseBound::zero();
    start.a.copy_from_slice(&values[..H]);
    start.e.fill(3.0);
    let divided = start.moddown((1u64 << 30) as f64, 1, &tau, None, false);
    let mut dual = vec![(Complex::default(), 0.0); ROWS];
    for o in 0..KEPT_ROWS {
        let l = Complex::root(13 * o + 1, 240).scale(1.0 + (o % 5) as f64);
        (dual[o], dual[conjugate(o * ROW) / ROW]) = ((l, 0.0), (l.conj(), 0.0));
    }
    out.extend(divided.readout(&dual));
    out
}
