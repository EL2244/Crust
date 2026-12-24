//! The prover's side of the opening, with the items of the circuits crate's module of the same name: the commitment of
//! the witness, and the levels of the inner format's opening (moraine-tree.md, section 2) that follow the rounds of
//! the first level.
pub use circuits::outer::opening::*;

use super::transcript::Prover;

use super::params::Params;
use super::params::ProofFormat;

use crate::outer::field::*;

use crate::outer::keccak::Digest;

use crate::outer::ntt::omega;
use crate::outer::ntt::tables;

use crate::outer::pool::Buf;
use crate::outer::pool::Shared;

use crate::outer::simd::*;

use core::ops::Add;

use rayon::prelude::*;

use super::transcript::ProverGrind;

use super::hash::Salt;
use super::merkle::How;
use super::merkle::Tree;

/// A committed witness.
#[derive(Clone)]
pub struct Committed {
    /// The tree of level 0.
    pub tree: std::sync::Arc<Tree>,
}

impl Committed {
    /// The cap in the order in which it is sent.
    pub fn cap(&self) -> Vec<Digest> {
        cap_order(&self.tree.cap())
    }
}

/// The hash of level i's tree: the inner hash, or under a proof's key the outer hash, whose calls begin at start.
pub(super) fn how(
    p: &Params,
    i: usize,
    doms: [u64; 2],
    tag: u64,
    salt: &Salt,
    start: Option<[u64; 8]>,
) -> How {
    match p.keyed_class() {
        Some(c) => How::Keyed(super::sha_lanes::KeyedTree {
            number: super::sha_lanes::frame::outer_tree(i),
            digest_words: c.digest_words.into(),
            start: start.expect("a tree under SHA-512 takes its proof's key"),
        }),
        None => How::Keccak12 { doms, tag, salt: *salt },
    }
}

/// Commits the witness under the given domains, tag and salt.
fn commit_salted(
    p: &Params,
    w: &[u64],
    dom: [u64; 2],
    tag: u64,
    salt: &Salt,
    start: Option<[u64; 8]>,
) -> Committed {
    p.check();
    assert_eq!(w.len(), 1 << p.lay.mu);
    let l = &p.levels[0];
    let n = p.lay.mu - l.k;
    Committed {
        tree: Tree::commit_how(n, l.rate, p.cols(), p.capb(0), how(p, 0, dom, tag, salt, start), |c, b| {
            K8::load(&w[(c << n) + 8 * b..])
        })
        .into(),
    }
}

/// Commits the witness and absorbs its cap.
pub fn commit(p: &Params, w: &[u64], tr: &mut Prover) -> Committed {
    let com = commit_salted(p, w, DOMS, tr.tag, &tr.salt.clone(), tr.d.tree_start());
    tr.send_digests(&com.cap());
    com
}

/// Values of a column: words of K at level 0, elements of E later.
pub(super) trait Vals: Copy + Add<Output = Self> {
    /// The product with an element of E, unreduced.
    fn mulw(self, e: E8) -> E8W;
    /// The value as an element of E.
    fn lift(self) -> E8;
}

impl Vals for K8 {
    #[inline(always)]
    fn mulw(self, e: E8) -> E8W {
        e.mul_k_wide(self)
    }
    #[inline(always)]
    fn lift(self) -> E8 {
        E8::from_k8(self)
    }
}

impl Vals for E8 {
    #[inline(always)]
    fn mulw(self, e: E8) -> E8W {
        self.mul_wide(e)
    }
    #[inline(always)]
    fn lift(self) -> E8 {
        self
    }
}

/// Blocks of one task.
const GRAIN: usize = 64;

/// The N sums of f over len blocks, in parallel.
pub(super) fn par_sum<const N: usize>(len: usize, f: impl Fn(usize, &mut [E8W; N]) + Sync) -> [E; N] {
    let s = (0..len.div_ceil(GRAIN))
        .into_par_iter()
        .map(|b| {
            let mut s = [E8W::zero(); N];
            for i in b * GRAIN..len.min((b + 1) * GRAIN) {
                f(i, &mut s)
            }
            crate::outer::arr::map(s, |x| x.reduce())
        })
        .reduce(|| [E8::zero(); N], |a, b| crate::outer::arr::from_fn(|i| a[i] + b[i]));
    crate::outer::arr::map(s, |x| x.hsum())
}

/// f(i) for i < len, in parallel.
fn par_for(len: usize, f: impl Fn(usize) + Sync) {
    (0..len.div_ceil(GRAIN)).into_par_iter().for_each(|b| {
        for i in b * GRAIN..len.min((b + 1) * GRAIN) {
            f(i)
        }
    })
}

/// One or two sumcheck rounds on the top variables of the sum of om g over len blocks. Each round sends (c0, c2), the
/// value at 0 and the leading coefficient. The folded weight overwrites the front of om, and the folded g is written to
/// the front of out. Returns the new length.
///
/// # Safety
/// om is readable and writable for len elements, and out writable for len / 4 (two rounds) or len / 2. g may be called
/// below len, and reads no memory that is written here, but element i of out for its argument i. Nothing else uses om
/// and out while this runs.
unsafe fn rounds<G: Vals>(
    two: bool,
    len: usize,
    om: Shared<E8>,
    g: impl Fn(usize) -> G + Sync,
    out: Shared<E8>,
    tr: &mut Prover,
    rs: &mut Vec<E>,
) -> usize {
    // SAFETY of the reads through om and g and of the writes in both loops: om holds at least len elements and out at
    // least len / 2 (one round) or len / 4 (two rounds), by the contract. Every index read is below len and
    // every index written is below h (or q). Iteration i reads at i and i + h (or i + q, i + 2 q, i + 3 q) and writes
    // at i alone; no other iteration writes there, and indices from h (or q) up are only read, so nothing races, also
    // when out is g's own buffer.
    let o = |i: usize| unsafe { *om.at(i) };
    if !two {
        let h = len / 2;
        let s = par_sum::<2>(h, |i, s| {
            let (a0, b0) = (o(i), g(i));
            s[0] += b0.mulw(a0);
            s[1] += (b0 + g(i + h)).mulw(a0 + o(i + h));
        });
        tr.send_e(&s);
        let r = tr.chal();
        rs.push(r);
        let r = E8::splat(r);
        par_for(h, |i| unsafe {
            let (a0, b0) = (o(i), g(i));
            *om.at(i) = a0 + (a0 + o(i + h)) * r;
            *out.at(i) = b0.lift() + (b0 + g(i + h)).mulw(r).reduce();
        });
        return h;
    }
    let q = len / 4;
    let s = par_sum::<9>(q, |i, s| {
        let (a00, a01, a10, a11) = (o(i), o(i + q), o(i + 2 * q), o(i + 3 * q));
        let (b00, b01, b10, b11) = (g(i), g(i + q), g(i + 2 * q), g(i + 3 * q));
        s[0] += b00.mulw(a00);
        s[1] += b01.mulw(a01);
        s[2] += (b00 + b01).mulw(a00 + a01);
        s[3] += b10.mulw(a10);
        s[5] += (b10 + b11).mulw(a10 + a11);
        s[6] += (b00 + b10).mulw(a00 + a10);
        s[7] += (b01 + b11).mulw(a01 + a11);
        s[8] += (b00 + b01 + b10 + b11).mulw(a00 + a01 + a10 + a11);
    });
    tr.send_e(&[s[0] + s[1], s[6] + s[7]]);
    let r1 = tr.chal();
    let at = |b: usize| s[b] + r1 * (s[b] + s[3 + b] + s[6 + b] + r1 * s[6 + b]);
    tr.send_e(&[at(0), at(2)]);
    let r2 = tr.chal();
    rs.extend([r1, r2]);
    let (r12, r1, r2) = (E8::splat(r1 * r2), E8::splat(r1), E8::splat(r2));
    par_for(q, |i| unsafe {
        let (a00, a01, a10, a11) = (o(i), o(i + q), o(i + 2 * q), o(i + 3 * q));
        let d = a00 + a01;
        *om.at(i) =
            a00 + (d.mul_wide(r2) + (a00 + a10).mul_wide(r1) + (d + a10 + a11).mul_wide(r12)).reduce();
        let (b00, b01, b10, b11) = (g(i), g(i + q), g(i + 2 * q), g(i + 3 * q));
        let d = b00 + b01;
        *out.at(i) = b00.lift() + (d.mulw(r2) + (b00 + b10).mulw(r1) + (d + b10 + b11).mulw(r12)).reduce();
    });
    q
}

/// The weights of the query x over the 2^len(vars) coefficients that vars index: the product over set bits b of cm(x >>
/// b).
pub(super) fn tensor_k(x: usize, vars: core::ops::Range<usize>) -> Vec<u64> {
    let mut t = vec![1u64];
    for b in vars {
        let u = omega(tables(), x >> b);
        for i in 0..t.len() {
            t.push(kmul(t[i], u))
        }
    }
    t
}

/// Writes a level's openings: one path a query in the inner format, or the rows and hints of the multi-opening.
pub(super) fn write_openings(p: &Params, tree: &Tree, xs: &[usize], i: usize, tr: &mut Prover) {
    match p.format {
        ProofFormat::Inner => tree.open(xs).iter().for_each(|o| tr.hint(o)),
        ProofFormat::Outer(_) | ProofFormat::Level3(_) => {
            let mut m = tree.open_multi(xs);
            if p.direct(i) {
                for r in &mut m.rows {
                    r.drain(..ED);
                }
            }
            tr.hint(&m.words_cut(p.digest_words()))
        }
    }
}

/// Proves sum_y om(y) w(y) = target for a dense weight om of 2^mu / 8 blocks, and returns the final point. after(tr,
/// point, om0) runs at the end, with om0 the multilinear extension of the initial weight at the point.
pub fn open(
    p: &Params,
    com: Committed,
    w: &[u64],
    om: &mut [E8],
    tr: &mut Prover,
    after: impl FnOnce(&mut Prover, &[E], E),
) -> Vec<E> {
    assert_eq!(om.len() * 8, w.len());
    let k = p.levels[0].k;
    let mut g: Buf<E8> = Buf::pooled(om.len() >> 2.min(k));
    let (omp, gp, mut rs) = (Shared(om.as_mut_ptr()), Shared(g.as_mut_ptr()), Vec::new());
    // SAFETY: g has a quarter of om's length for two rounds and at least a half for one, and w is only read.
    let len = unsafe { rounds(k >= 2, om.len(), omp, |j| K8::load(&w[8 * j..]), gp, tr, &mut rs) };
    rest(p, com, &mut om[..len], &mut g[..len], rs, tr, after)
}

/// A weight given as a sparse part plus a part known through its summary at level 0 alone.
pub struct Weight<'a> {
    /// The weight's full length, of which only the listed blocks of BLOCK entries are read; the others count as zero.
    pub sparse: &'a [E8],
    /// The blocks of the sparse part.
    pub blocks: &'a [u32],
    /// `gram[(j << k) + i]` = sum_y A(y, j) w(y, i), with j and i the top k index bits.
    pub gram: Vec<E>,
    /// Adds A(., r) for values r of the top k coordinates, given in coordinate order.
    pub folded: &'a (dyn Fn(&[E], &mut [E8]) + Sync),
}

/// As open, without a dense pass over the weight. The callback also receives the initial weight's multilinear extension
/// at the final point.
pub fn open_lazy(
    p: &Params,
    com: Committed,
    w: &[u64],
    om: Weight,
    tr: &mut Prover,
    after: impl FnOnce(&mut Prover, &[E], E),
) -> Vec<E> {
    const B8: usize = BLOCK / 8;
    let k = p.levels[0].k;
    let n = p.lay.mu - k;
    assert!(1 << n >= BLOCK && k >= 1);
    let (per, cols) = ((1 << n) / BLOCK, p.cols());
    let mut order = om.blocks.to_vec();
    order.sort_by_key(|&b| b as usize % per);
    let parts: Vec<Vec<E>> = order
        .par_iter()
        .map(|&b| {
            let x = &om.sparse[b as usize * B8..][..B8];
            let y = b as usize % per * BLOCK;
            (0..cols.div_ceil(2))
                .flat_map(|i| {
                    static NONE: [u64; BLOCK] = [0; BLOCK];
                    let (w0, w1) = (
                        &w[((2 * i) << n) + y..][..BLOCK],
                        if 2 * i + 1 < cols { &w[((2 * i + 1) << n) + y..][..BLOCK] } else { &NONE[..] },
                    );
                    let (mut s0, mut s1) = (E8W::zero(), E8W::zero());
                    for ((x, a), b) in x
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .zip(w0.as_chunks::<16>().0.iter())
                        .zip(w1.as_chunks::<16>().0.iter())
                    {
                        s0 = xor3(s0, x[0].mul_k_wide(K8::load(a)), x[1].mul_k_wide(K8::load(&a[8..])));
                        s1 = xor3(s1, x[0].mul_k_wide(K8::load(b)), x[1].mul_k_wide(K8::load(&b[8..])));
                    }
                    [s0.reduce().hsum(), s1.reduce().hsum()]
                })
                .take(cols)
                .collect()
        })
        .collect();
    let mut t = om.gram;
    let mut at: Vec<Vec<usize>> = vec![Vec::new(); per];
    for (&b, s) in order.iter().zip(&parts) {
        for i in 0..cols {
            t[((b as usize / per) << k) + i] += s[i]
        }
        at[b as usize % per].push(b as usize / per);
    }
    let mut rs = Vec::new();
    for l in (0..k).rev() {
        let h = 1 << l;
        let e = |j: usize, i: usize| t[(j << k) + i];
        tr.send_e(&[
            (0..h).map(|a| e(a, a)).sum(),
            (0..h).map(|a| e(a, a) + e(a, a + h) + e(a + h, a) + e(a + h, a + h)).sum(),
        ]);
        let r = tr.chal();
        rs.push(r);
        for j in 0..2 * h {
            for i in 0..h {
                let v = t[(j << k) + i];
                t[(j << k) + i] = v + r * (v + t[(j << k) + i + h])
            }
        }
        for j in 0..h {
            for i in 0..h {
                let v = t[(j << k) + i];
                t[(j << k) + i] = v + r * (v + t[((j + h) << k) + i])
            }
        }
    }
    let top: Vec<E> = rs.iter().rev().copied().collect();
    let eq: Vec<E8> = eq_table(&top).into_iter().map(E8::splat).collect();
    let (mut o, mut g): (Buf<E8>, Buf<E8>) = (Buf::pooled(1 << (n - 3)), Buf::pooled(1 << (n - 3)));
    const C: usize = B8 / 2;
    o.par_chunks_mut(C).zip(g.par_chunks_mut(C)).enumerate().for_each(|(c, (o, g))| {
        let mut s = [E8W::zero(); C];
        for &j in &at[c / 2] {
            for (s, x) in s.iter_mut().zip(&om.sparse[(j << (n - 3)) + c * C..][..C]) {
                *s += x.mul_wide(eq[j])
            }
        }
        for i in 0..C {
            o[i] = s[i].reduce()
        }
        let mut s = [E8W::zero(); C];
        for j in 0..cols {
            let a = &w[(j << n) + 8 * C * c..][..8 * C];
            for i in 0..C {
                s[i] += eq[j].mul_k_wide(K8::load(&a[8 * i..]))
            }
        }
        for i in 0..C {
            g[i] = s[i].reduce()
        }
    });
    (om.folded)(&top, &mut o);
    rest(p, com, &mut o, &mut g, rs, tr, after)
}

/// a + b + c.
#[inline(always)]
fn xor3(a: E8W, b: E8W, c: E8W) -> E8W {
    E8W(crate::outer::arr::from_fn(|i| K8W::xor3(a.0[i], b.0[i], c.0[i])))
}

/// Everything after the first rs.len() rounds of level 0.
fn rest(
    p: &Params,
    com: Committed,
    om: &mut [E8],
    g: &mut [E8],
    mut rs: Vec<E>,
    tr: &mut Prover,
    after: impl FnOnce(&mut Prover, &[E], E),
) -> Vec<E> {
    assert!(p.final_vars() >= 3 && g.len() >= om.len());
    let (mut len, mut mu, mut tree, mut terms) = (om.len(), p.lay.mu, com.tree, Vec::new());
    for (i, l) in p.levels.iter().enumerate() {
        let (omp, gp) = (Shared(om.as_mut_ptr()), Shared(g.as_mut_ptr()));
        let mut left = l.k - if i == 0 { rs.len() } else { 0 };
        while left > 0 {
            let two = left >= 2;
            // SAFETY: rounds reads g below len alone, and g is at least as long as om, whose length len never exceeds.
            len = unsafe { rounds(two, len, omp, |j| *gp.at(j), gp, tr, &mut rs) };
            left -= 1 + two as usize;
        }
        mu -= l.k;
        let gs = &g[..len];
        let a = mu.min(8);
        let (lb, nh) = (1usize << (a - 3), 1usize << (mu - a));
        let mut ood = None;
        let next = p.levels.get(i + 1).map(|nl| {
            let n = mu - nl.k;
            let t = Tree::commit_how(
                n,
                nl.rate,
                ED << nl.k,
                p.capb(i + 1),
                how(p, i + 1, DOMS, tr.tag, &tr.salt.clone(), tr.d.tree_start()),
                |c, b| gs[((c / ED) << (n - 3)) + b].0[c % ED],
            );
            let cv = cap_order(&t.cap());
            tr.send_digests(&cv);
            let z = tr.chal();
            let zs: Vec<E> = (0..mu).map(|k| z.frob(mu - 1 - k)).collect();
            let (lo, hi) = (pack(&eq_table(&zs[..a])), eq_table(&zs[a..]));
            let v: E = gs
                .par_chunks(lb)
                .zip(&hi)
                .map(|(c, &h)| {
                    h * c.iter().zip(&lo).fold(E8W::zero(), |s, (&x, &y)| s + x.mul_wide(y)).reduce().hsum()
                })
                .reduce(|| E::ZERO, |a, b| a + b);
            tr.send_e(&[v]);
            ood = Some((lo, hi, zs));
            t
        });
        if next.is_none() {
            tr.send_list(&unpack(gs))
        }
        tr.grind(l.grind);
        let words: Vec<u64> = (0..p.index_words(i)).map(|_| tr.chal_k()).collect();
        let xs = positions(p, i, &words);
        if p.direct(i) {
            write_openings(p, &tree, &xs, i, tr);
            break;
        }
        let gamma = tr.chal();
        write_openings(p, &tree, &xs, i, tr);
        let mut pw = if ood.is_some() { gamma } else { E::ONE };
        let mut cs: Vec<E> = xs
            .iter()
            .map(|_| {
                pw *= gamma;
                pw
            })
            .collect();
        cs.reverse();
        let tabs: Vec<(Vec<u64>, Vec<E>)> = xs
            .par_iter()
            .zip(&cs)
            .map(|(&x, &c)| (tensor_k(x, 0..a), tensor_k(x, a..mu).into_iter().map(|h| c.mul_k(h)).collect()))
            .collect();
        let t = xs.len();
        let lo: Vec<K8> = (0..lb * t).map(|i| K8::load(&tabs[i % t].0[8 * (i / t)..])).collect();
        om[..len].par_chunks_mut(lb).enumerate().with_min_len(1.max(nh / 256)).for_each(|(h, o)| {
            let hs: Vec<E> = tabs.iter().map(|t| t.1[h]).collect();
            let oh = ood.as_ref().map(|(lo, hi, _)| (lo, E8::splat(gamma * hi[h])));
            for (b, x) in o.iter_mut().enumerate() {
                let mut s = oh.map_or(E8W::zero(), |(lo, h)| lo[b].mul_wide(h));
                for (&k, &e) in lo[b * t..(b + 1) * t].iter().zip(&hs) {
                    s += E8::splat(e).mul_k_wide(k)
                }
                *x += s.reduce();
            }
        });
        terms.push((mu, ood.map(|o| (gamma, o.2)), xs, cs));
        if let Some(t) = next {
            tree = t.into()
        }
    }
    let (mut a, mut b) = (unpack(&om[..len]), unpack(&g[..len]));
    while a.len() > 1 {
        let h = a.len() / 2;
        let c0 = (0..h).map(|i| a[i] * b[i]).sum();
        let c2 = (0..h).map(|i| (a[i] + a[i + h]) * (b[i] + b[i + h])).sum();
        #[cfg(test)]
        let c0 = if h == 1 && crate::LIE.get() == crate::Lie::LastRound { E::ONE + c0 } else { c0 };
        tr.send_e(&[c0, c2]);
        let r = tr.chal();
        rs.push(r);
        for v in [&mut a, &mut b] {
            for i in 0..h {
                v[i] = v[i] + r * (v[i] + v[i + h])
            }
            v.truncate(h);
        }
    }
    rs.reverse();
    let mut om0 = a[0];
    for (mu, ood, xs, cs) in terms {
        if let Some((gamma, zs)) = ood {
            om0 += gamma * eq_eval(&zs, &rs[..mu])
        }
        for (x, c) in xs.into_iter().zip(cs) {
            om0 += (0..mu).fold(c, |s, b| s * (E::ONE + rs[b] + rs[b].mul_k(omega(tables(), x >> b))))
        }
    }
    after(tr, &rs, om0);
    rs
}
