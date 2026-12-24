//! The opening of the outer proof (aggregate-proof-system.md, section 7.3), over E_2.
//!
//! A fold maps columns g_0 and g_1 to (1 + r) g_0 + (r + beta Z) g_1, where Z is the code's variable, so a column's
//! degree grows by one a fold. A table keeps the coefficients below 2^n, on which the weights lie, and the few above it
//! travel apart as the level's overflow o. A sample weighs whole columns, so it keeps their values at its point and
//! folds those; its weight joins the dense weight at the level's end.
use super::merkle::Tree;
use super::opening::Committed;
use super::opening::DOMS;
use super::opening::Vals;
use super::opening::how;
use super::opening::par_sum;
use super::opening::positions;
use super::opening::tensor_k;
use super::opening::write_openings;
use super::params::OUTER_SAMPLES as SAMPLES;
use super::params::Params;
use super::transcript::Prover;
use super::transcript::ProverGrind;
use crate::outer::field::*;
use crate::outer::pool::Buf;
use crate::outer::simd::*;
use aggregate_simd::isa::*;
use rayon::prelude::*;

/// Eight coefficients that can be multiplied by Z limb by limb.
trait TimesX: Vals {
    /// Block b of Z f, where f(j) is block j of a column in Enc's basis. Coefficient i of Z f is `f[i - 1]` + f[i +
    /// lowbit(i) - 1], and coefficient 0 is zero. No index leaves the column.
    fn times_x(f: impl Fn(usize) -> Self, b: usize) -> Self;
}
/// times_x on one limb, from the block, the block before it and the block that holds the second term of lane 0.
#[inline(always)]
fn limb_times_x(v: K8, before: K8, last: K8) -> K8 {
    let shift = _mm512_setr_epi64(7, 8, 9, 10, 11, 12, 13, 14);
    let carry = _mm512_setr_epi64(7, 9, 11, 11, 15, 13, 15, 15);
    K8(_mm512_permutex2var_epi64(before.0, shift, v.0)) + K8(_mm512_permutex2var_epi64(last.0, carry, v.0))
}
/// The blocks that lane 0 of block b > 0 reads.
#[inline(always)]
fn neighbours(b: usize) -> (usize, usize) {
    (b - 1, b + (b & b.wrapping_neg()) - 1)
}
impl TimesX for K8 {
    #[inline(always)]
    fn times_x(f: impl Fn(usize) -> Self, b: usize) -> Self {
        if b == 0 {
            return limb_times_x(f(0), K8::zero(), K8::zero());
        }
        let (before, last) = neighbours(b);
        limb_times_x(f(b), f(before), f(last))
    }
}
impl TimesX for E8 {
    #[inline(always)]
    fn times_x(f: impl Fn(usize) -> Self, b: usize) -> Self {
        E8(crate::outer::arr::from_fn(|l| K8::times_x(|j| f(j).0[l], b)))
    }
}

/// The coefficients of each current column from 2^n up.
struct Overflow(Vec<Vec<E>>);
impl Overflow {
    /// Folds the upper half of the columns into the lower; top(j) is coefficient 2^n - 1 of column j.
    fn fold(&mut self, r: E, beta: E, top: impl Fn(usize) -> E) {
        let h = self.0.len() / 2;
        let (lo, hi) = self.0.split_at_mut(h);
        for (j, (g, f)) in lo.iter_mut().zip(hi.iter()).enumerate() {
            let at = |i: usize| f.get(i).copied().unwrap_or(E::ZERO);
            for (i, g) in g.iter_mut().enumerate() {
                let x = if i == 0 {
                    top(j + h)
                } else {
                    let (before, last) = neighbours(i);
                    at(before) + at(last)
                };
                *g += r * (*g + f[i]) + beta * x
            }
        }
        self.0.truncate(h)
    }
}

/// One fold round on the table g, whose columns have per blocks, under the weight om and the merged samples' share of
/// the four messages. The folded weight overwrites the lower half of om, and the folded table goes to out. Returns r
/// and beta.
fn fold_round<G: TimesX>(
    om: &mut [E8],
    (g, per): (impl Fn(usize) -> G + Sync, usize),
    out: &mut [E8],
    over: &mut Overflow,
    share: [E; 4],
    tr: &mut Prover,
) -> (E, E) {
    let h = om.len() / 2;
    assert!(per.is_power_of_two() && over.0.len() * per == 2 * h && out.len() == h);
    let (u, v) = om.split_at_mut(h);
    let xf = |i: usize| G::times_x(|b| g((i & !(per - 1)) + b), i & (per - 1));
    let s = par_sum::<4>(h, |i, s| {
        let (a, x) = (g(i), xf(i + h));
        s[0] += a.mulw(u[i]);
        s[1] += (a + g(i + h)).mulw(u[i] + v[i]);
        s[2] += x.mulw(u[i]);
        s[3] += x.mulw(v[i]);
    });
    let s: [E; 4] = core::array::from_fn(|i| s[i] + share[i]);
    tr.send_e(&[s[0], s[1], s[2], s[3]]);
    tr.pow(4);
    let (r, beta) = (tr.chal(), tr.chal());
    tr.failed |= r == E::ONE;
    over.fold(r, beta, |j| g((j + 1) * per - 1).lift().get(7));
    let (drawn, r, beta, v) = ((r, beta), E8::splat(r), E8::splat(beta), &*v);
    u.par_chunks_mut(64).zip(out.par_chunks_mut(64)).enumerate().for_each(|(c, (u, out))| {
        for (j, (u, out)) in u.iter_mut().zip(out).enumerate() {
            let (i, a) = (64 * c + j, g(64 * c + j));
            *u += (*u + v[i]) * r;
            *out = a.lift() + ((a + g(i + h)).mulw(r) + xf(i + h).mulw(beta)).reduce()
        }
    });
    drawn
}

/// A weight in product form: entry y is `lo[y mod 2^a]` `hi[y >> a]`.
struct Product<L> {
    lo: Vec<L>,
    hi: Vec<E>,
}
/// The products over the set bits b of each index of s_b.
fn tensor(s: &[E]) -> Vec<E> {
    let mut t = vec![E::ONE];
    for &u in s {
        (0..t.len()).for_each(|i| t.push(t[i] * u))
    }
    t
}
/// s_0(z) to s_n(z), with s_0(Z) = Z and s_(b+1) = s_b^2 + s_b, whose products are Enc's basis.
fn factors(z: E, n: usize) -> Vec<E> {
    core::iter::successors(Some(z), |&s| Some(s.sq() + s)).take(n + 1).collect()
}
/// Enc's basis at z over n variables, cut after a of them.
fn basis(z: E, n: usize, a: usize) -> Product<E8> {
    let s = factors(z, n);
    Product { lo: pack(&tensor(&s[..a])), hi: tensor(&s[a..n]) }
}
/// The sum of a_i b_i.
fn dot(a: &[E], b: &[E]) -> E {
    a.iter().zip(b).map(|(&x, &y)| x * y).sum()
}

/// A point z with the value there of each current column, overflow included. Column t weighs y^t.
struct Sample {
    z: E,
    y: E,
    at: Vec<E>,
}
impl Sample {
    fn powers(&self) -> Vec<E> {
        core::iter::successors(Some(E::ONE), |&p| Some(p * self.y)).take(self.at.len()).collect()
    }
    /// The values of the two halves of the columns: b1 and b2.
    fn halves(&self) -> [E; 2] {
        let (g, f) = self.at.split_at(self.at.len() / 2);
        [g, f].map(|half| dot(&self.powers(), half))
    }
    /// The share of c0, c2, e0 and e1 under the weight y^t. Z f has the value z f(z), as no coefficient is cut.
    fn share(&self) -> [E; 4] {
        let (h, p) = (self.at.len() / 2, self.powers());
        let ((g, f), (u, v)) = (self.at.split_at(h), p.split_at(h));
        let (gu, fu, fv) = (dot(g, u), dot(f, u), dot(f, v));
        [gu, gu + fu + fv + dot(g, v), self.z * fu, self.z * fv]
    }
    /// Folds the sample's values as the columns fold.
    fn fold(&mut self, r: E, beta: E) {
        let h = self.at.len() / 2;
        for t in 0..h {
            self.at[t] = (E::ONE + r) * self.at[t] + (r + beta * self.z) * self.at[t + h]
        }
        self.at.truncate(h)
    }
}
/// Points: draws points and takes the values there of the columns of g, which have per blocks each and this overflow.
fn sample<G: Vals>(
    (g, per): (impl Fn(usize) -> G + Sync, usize),
    over: &[Vec<E>],
    tr: &mut Prover,
) -> Vec<Sample> {
    let points: [(E, E); SAMPLES] = core::array::from_fn(|_| (tr.chal(), tr.chal()));
    tr.failed |= (1..SAMPLES).any(|s| points[..s].iter().any(|p| p.0 == points[s].0));
    let n = per.ilog2() as usize + 3;
    let w = points.map(|(z, _)| basis(z, n, n.min(8)));
    let (blocks, parts) = (w[0].lo.len(), w[0].hi.len());
    let sums: Vec<[E; SAMPLES]> = (0..over.len() * parts)
        .into_par_iter()
        .map(|c| {
            let mut s = [E8W::zero(); SAMPLES];
            for b in 0..blocks {
                let x = g(c * blocks + b);
                s.iter_mut().zip(&w).for_each(|(s, w)| *s += x.mulw(w.lo[b]))
            }
            core::array::from_fn(|j| s[j].reduce().hsum() * w[j].hi[c % parts])
        })
        .collect();
    let each = |(j, (z, y)): (usize, (E, E))| {
        let s = factors(z, n);
        let above = tensor(&s[..3]);
        let column = |(low, o): (&[[E; SAMPLES]], &Vec<E>)| {
            low.iter().map(|x| x[j]).sum::<E>() + s[n] * dot(o, &above)
        };
        Sample { z, y, at: sums.chunks(parts).zip(over).map(column).collect() }
    };
    points.into_iter().enumerate().map(each).collect()
}
/// Halves: sends the halves of the samples.
fn send_halves(samples: &[Sample], tr: &mut Prover) {
    let halves = samples.iter().flat_map(Sample::halves);
    let halves: Vec<E> = halves.collect();
    tr.send_e(&halves)
}
/// The samples of level 0's first fold.
pub struct First(Vec<Sample>);
/// Draws the first points, right after the root of w's tree, and sends their halves.
pub fn first(p: &Params, w: &[u64], tr: &mut Prover) -> First {
    let columns = (|j| K8::load(&w[8 * j..]), 1 << (p.n_after(0) - 3));
    let samples = sample(columns, &vec![Vec::new(); 1 << p.levels[0].k], tr);
    send_halves(&samples, tr);
    First(samples)
}
/// Adds the samples' and the queries' weights over n variables, each times its coin.
fn add_weights(om: &mut [E8], (n, a): (usize, usize), samples: &[Product<E8>], xs: &[usize], coins: &[E]) {
    let (first, rest) = coins.split_at(samples.len());
    let queries: Vec<Product<K8>> = xs
        .par_iter()
        .zip(rest)
        .map(|(&x, &c)| Product {
            lo: tensor_k(x, 0..a).as_chunks::<8>().0.iter().map(|x| K8::load(x)).collect(),
            hi: tensor_k(x, a..n).into_iter().map(|h| c.mul_k(h)).collect(),
        })
        .collect();
    om.par_chunks_mut(1 << (a - 3)).enumerate().for_each(|(h, o)| {
        let sh: Vec<E8> = samples.iter().zip(first).map(|(s, &c)| E8::splat(c * s.hi[h])).collect();
        let qh: Vec<E8> = queries.iter().map(|q| E8::splat(q.hi[h])).collect();
        for (b, x) in o.iter_mut().enumerate() {
            let mut s = E8W::zero();
            for (w, &e) in samples.iter().zip(&sh) {
                s += w.lo[b].mul_wide(e)
            }
            for (w, &e) in queries.iter().zip(&qh) {
                s += e.mul_k_wide(w.lo[b])
            }
            *x += s.reduce()
        }
    });
}

/// Proves sum_y om(y) w(y) = the running claim for a dense weight om of 2^mu / 8 blocks, which it overwrites. It sets
/// tr.failed where the caller must start again with another counter word.
pub fn open(p: &Params, com: Committed, w: &[u64], om: &mut [E8], first: First, tr: &mut Prover) {
    p.check();
    assert!(p.frame().is_some() && w.len() == 1 << p.lay.mu && om.len() * 8 == w.len());
    let (mut g, mut spare): (Buf<E8>, Buf<E8>) = (Buf::pooled(om.len() / 2), Buf::pooled(om.len() / 4));
    let (mut len, mut tree, mut round) = (om.len(), com.tree, 0);
    let mut fresh = first.0;
    for (i, l) in p.levels.iter().enumerate() {
        let n = p.n_after(i);
        let mut over = Overflow(vec![vec![E::ZERO; l.k]; 1 << l.k]);
        let (mut served, mut merged) = (Vec::new(), Vec::<(E, Sample)>::new());
        for j in 0..l.k {
            if j > 0 {
                send_halves(&fresh, tr);
                tr.pow(1);
                merged.extend(tr.chals(SAMPLES).into_iter().zip(served));
            }
            let mut share = [E::ZERO; 4];
            for (f, s) in &merged {
                share.iter_mut().zip(s.share()).for_each(|(x, y)| *x += *f * y)
            }
            let (om, per) = (&mut om[..len], 1 << (n - 3));
            let (r, beta) = if round == 0 {
                fold_round(om, (|j| K8::load(&w[8 * j..]), per), &mut g, &mut over, share, tr)
            } else {
                let drawn = fold_round(om, (|j| g[j], per), &mut spare[..len / 2], &mut over, share, tr);
                core::mem::swap(&mut g, &mut spare);
                drawn
            };
            for (f, s) in &mut merged {
                *f *= E::ONE + r + r * s.y.frob(l.k - 1 - j);
                s.fold(r, beta)
            }
            served = core::mem::take(&mut fresh);
            served.iter_mut().for_each(|s| s.fold(r, beta));
            if j + 1 < l.k {
                fresh = sample((|j| g[j], per), &over.0, tr)
            }
            (len, round) = (len / 2, round + 1);
        }
        let table = &g[..len];
        let over: Vec<E> = over.0[0].clone();
        let made = p.levels.get(i + 1).map(|next| {
            let below = n - next.k;
            let column = |c: usize, b: usize| table[((c / ED) << (below - 3)) + b].0[c % ED];
            let how = how(p, i + 1, DOMS, tr.tag, &tr.salt, tr.d.tree_start());
            let made = Tree::commit_how(below, next.rate, ED << next.k, 0, how, column);
            tr.send_digests(&[made.root()]);
            tr.send_e(&over);
            fresh = sample((|j| table[j], 1 << (below - 3)), &vec![Vec::new(); 1 << next.k], tr);
            send_halves(&fresh, tr);
            made
        });
        if made.is_none() {
            tr.send_list(&unpack(table));
            tr.send_e(&over)
        }
        tr.nonce(l.grind);
        let words: Vec<u64> = (0..p.index_words(i)).map(|_| tr.chal_k()).collect();
        merged.extend(tr.chals(SAMPLES).into_iter().zip(served));
        let xs = positions(p, i, &words);
        let batched = if made.is_some() { &xs[..] } else { &[] };
        let coins: Vec<E> = merged.iter().map(|x| x.0).chain(tr.chals(batched.len())).collect();
        write_openings(p, &tree, &xs, i, tr);
        let a = n.min(8);
        let samples: Vec<_> = merged.par_iter().map(|x| basis(x.1.z, n, a)).collect();
        add_weights(&mut om[..len], (n, a), &samples, batched, &coins);
        if let Some(made) = made {
            tree = made.into()
        }
    }
    let (mut a, mut b) = (unpack(&om[..len]), unpack(&g[..len]));
    while a.len() > 1 {
        let h = a.len() / 2;
        let c0 = (0..h).map(|i| a[i] * b[i]).sum();
        let c2 = (0..h).map(|i| (a[i] + a[i + h]) * (b[i] + b[i + h])).sum();
        tr.send_e(&[c0, c2]);
        let r = tr.chal_d(2);
        for v in [&mut a, &mut b] {
            for i in 0..h {
                v[i] = v[i] + r * (v[i] + v[i + h])
            }
            v.truncate(h);
        }
    }
}
