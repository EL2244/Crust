//! Interleaved Reed-Solomon encoding over K, and Merkle trees over the columns (sections 2 and 6 of the format).
//! A message lists, position by position, the coefficients of its rows, at a stride that is a multiple of eight words.
use crate::field::*;
use crate::hash::*;
use crate::par;
use crate::shape::{Level, Shape};
use crate::simd::*;

/// Types for which all-zero bytes are a value.
///
/// # Safety
/// Only for plain data.
pub unsafe trait Plain: Copy {}
unsafe impl Plain for u8 {}
unsafe impl Plain for u16 {}
unsafe impl Plain for u32 {}
unsafe impl Plain for u64 {}
unsafe impl Plain for usize {}
unsafe impl Plain for V {}
unsafe impl Plain for F {}
unsafe impl Plain for F8 {}
unsafe impl<T: Plain, const N: usize> Plain for [T; N] {}
/// A vector of zeros, for buffers that are written before they are read.
pub fn zeros<T: Plain>(n: usize) -> Vec<T> {
    vec![unsafe { std::mem::zeroed() }; n]
}
/// Vectors of V, seen as words.
pub fn as_words(v: &[V]) -> &[u64] {
    unsafe { std::slice::from_raw_parts(v.as_ptr() as _, 8 * v.len()) }
}
pub fn as_words_mut(v: &mut [V]) -> &mut [u64] {
    unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as _, 8 * v.len()) }
}
/// l + h t
#[inline(always)]
fn mul_add8(h: V, t: V, l: V) -> V {
    kred8(h.clmul::<0>(t), h.clmul::<1>(t)).xor(l)
}
/// The values on the points x0 .. x0 + 2^m of the rows whose coefficients are in src (w vectors a position, missing ones zero).
/// done(x, values) is called on each run of 2^stop points, while it is in cache. Runs from lim on are skipped.
fn ntt(
    dst: &mut [V],
    src: Option<&[V]>,
    w: usize,
    m: usize,
    x0: u64,
    lim: u64,
    nz: usize,
    stop: usize,
    done: &mut dyn FnMut(u64, &[V]),
) {
    if m == 0 {
        if let Some(s) = src {
            dst[..w].copy_from_slice(&s[..w]);
        }
    } else {
        let (h, t) = (w << (m - 1), V::splat64(omega(x0 >> (m - 1))));
        let (n2, n1) = (nz.saturating_sub(h), nz.min(h));
        let (lo, hi) = dst.split_at_mut(h);
        match src {
            Some(s) => {
                for i in 0..n2 {
                    lo[i] = mul_add8(s[h + i], t, s[i]);
                    hi[i] = lo[i].xor(s[h + i]);
                }
                lo[n2..n1].copy_from_slice(&s[n2..n1]);
            }
            None => {
                for (l, u) in lo[..n2].iter_mut().zip(&mut hi[..n2]) {
                    *l = mul_add8(*u, t, *l);
                    *u = u.xor(*l);
                }
            }
        }
        hi[n2..n1].copy_from_slice(&lo[n2..n1]);
        let x1 = x0 + (1 << (m - 1));
        ntt(lo, None, w, m - 1, x0, lim, n1, stop, done);
        if x1 < lim {
            ntt(hi, None, w, m - 1, x1, lim, n1, stop, done);
        }
    }
    if m == stop {
        done(x0, &dst[..w << m]);
    }
}
/// The values of the rows of msg on the first 2^m points.
pub fn evals(msg: &[V], w: usize, m: usize) -> Vec<V> {
    let mut v = vec![V::zero(); w << m];
    ntt(&mut v, Some(msg), w, m, 0, 1 << m, msg.len().min(w << m), usize::MAX, &mut |_, _| ());
    v
}
/// Coefficients from the values on the points x0 .. x0 + v.len().
pub fn intt(v: &mut [u64], x0: u64) {
    let h = v.len() / 2;
    if h == 0 {
        return;
    }
    let (a, b) = v.split_at_mut(h);
    intt(a, x0);
    intt(b, x0 + h as u64);
    let t = omega(x0 / h as u64);
    for (x, y) in a.iter_mut().zip(b) {
        *y ^= *x;
        *x ^= kmul(*y, t);
    }
}
/// (X_p(omega(x))) for p < 2^m
pub fn tensor(x: u64, m: usize) -> Vec<u64> {
    let mut t = vec![1; 1 << m];
    for b in 0..m {
        let (s, (lo, hi)) = (omega(x >> b), t.split_at_mut(1 << b));
        if b < 3 {
            lo.iter().zip(hi).for_each(|(x, y)| *y = kmul(*x, s));
        } else {
            for (x, y) in lo.chunks(8).zip(hi.chunks_mut(8)) {
                unsafe { mul_add8(V::load(x.as_ptr()), V::splat64(s), V::zero()).store(y.as_mut_ptr()) }
            }
        }
    }
    t
}

/// The leaves of one level: w words of data, after ns words of salt s if any, stored as (s, data + T s) with T[q][k] = a[q + k].
#[derive(Clone)]
pub struct Leaves {
    pub level: usize,
    pub w: usize,
    pub ns: usize,
    pub a: Vec<u64>,
    pub salts: Salts,
    pub trees: Trees,
}
/// The salt of point x is block x of a stream, or eight words of a list.
#[derive(Clone)]
pub enum Salts {
    Stream(Stream),
    Tape(Vec<u64>),
}
impl Salts {
    /// Word w of the salts of the points x .. x + 8.
    #[inline(always)]
    pub fn eight(&self, x: u64) -> [V; 8] {
        match self {
            Salts::Stream(s) => s.blocks8(x),
            Salts::Tape(t) => std::array::from_fn(|w| V::from_words(std::array::from_fn(|l| t[8 * (x as usize + l) + w]))),
        }
    }
    pub fn at(&self, x: u64) -> [u64; 8] {
        match self {
            Salts::Stream(s) => s.block(x),
            Salts::Tape(t) => t[8 * x as usize..][..8].try_into().unwrap(),
        }
    }
}
impl Leaves {
    /// A level without salt.
    pub fn plain(sh: &Shape, level: usize, trees: &Trees) -> Leaves {
        Leaves { level, w: sh.width(level), ns: 0, a: vec![], salts: Salts::Tape(vec![]), trees: trees.bare(sh.compact) }
    }
    /// The stored column at the point x.
    pub fn dress(&self, x: u64, data: &[u64]) -> Vec<u64> {
        if self.ns == 0 {
            return data[..self.w].to_vec();
        }
        let s = self.salts.at(x);
        let mask = |q: usize| kred((0..8).fold(X::zero(), |u, k| u.xor(kwide(self.a[q + k], s[k]))));
        s.iter().copied().chain((0..self.w).map(|q| data[q] ^ mask(q))).collect()
    }
    /// The digests of the columns in v, at the points from x0 on; their number is a multiple of 16.
    fn hash(&self, v: &[V], x0: u64, out: &mut [Dg]) {
        let (ws, total, key) = (self.w.div_ceil(8), self.w + self.ns, sides(&self.trees.node(self.level, 0, None)));
        let index = self.trees.index();
        let hankel = Hankel::new(&self.a[..self.a.len() * self.ns / 8], ws);
        for (p, out) in out.chunks_mut(16).enumerate() {
            let (x, c, mut cv) = (x0 + 16 * p as u64, &v[16 * p * ws..], key);
            let mut salt = None;
            if self.ns > 0 {
                let (s, t, mut m) = (self.salts.eight(x), self.salts.eight(x + 8), [V::zero(); 16]);
                for i in 0..8 {
                    (m[2 * i], m[2 * i + 1]) = V::split32(s[i], t[i]);
                }
                cv = compress16(&cv, &m, V::zero(), V::zero(), self.trees.leaf_lf(0, total))[..8].try_into().unwrap();
                salt = Some([s, t]);
            }
            let skip = self.ns / 8;
            for b in skip..(total + index).div_ceil(8) {
                let mut m = [V::zero(); 16];
                if b - skip < ws {
                    m = std::array::from_fn(|l| c[l * ws + b - skip]);
                    transpose16(&mut m);
                    if let Some(s) = &salt {
                        hankel.add(b - 1, s, &mut m);
                    }
                }
                if b == total / 8 {
                    m[total % 8 * 2..].fill(V::zero());
                    if index == 1 {
                        (m[total % 8 * 2], m[total % 8 * 2 + 1]) = count16((self.level as u64) << 40 | x);
                    }
                }
                cv = compress16(&cv, &m, V::zero(), V::zero(), self.trees.leaf_lf(b, total))[..8].try_into().unwrap();
            }
            out.copy_from_slice(&digests16(&cv));
        }
    }
}
/// Products with the 8 by 8 blocks of T, by three steps of Karatsuba: 27 products a block in place of 64.
pub struct Hankel(Vec<[V; 27]>);
impl Hankel {
    /// For T = (T0 T1; T1 T2) on halves (s0, s1): T1 (s0 + s1), (T0 + T1) s0 and (T1 + T2) s1 give both halves of T s.
    pub fn new(a: &[u64], blocks: usize) -> Hankel {
        fn split(a: &[u64], o: &mut Vec<u64>) {
            let h = a.len().div_ceil(2) / 2;
            if h == 0 {
                return o.push(a[0]);
            }
            let part = |i: usize| &a[i * h..i * h + 2 * h - 1];
            let xor = |x: &[u64], y: &[u64]| -> Vec<u64> { x.iter().zip(y).map(|(x, y)| x ^ y).collect() };
            split(part(1), o);
            split(&xor(part(0), part(1)), o);
            split(&xor(part(1), part(2)), o);
        }
        let block = |b: usize| {
            let (w, mut o): (Vec<u64>, _) = ((8 * b..8 * b + 15).map(|i| a.get(i).copied().unwrap_or(0)).collect(), vec![]);
            split(&w, &mut o);
            std::array::from_fn(|i| V::splat64(o[i]))
        };
        Hankel(if a.is_empty() { vec![] } else { (0..blocks).map(block).collect() })
    }
    /// The 27 sums of salt words.
    #[inline(always)]
    fn expand(s: [V; 8]) -> [V; 27] {
        let a: [[V; 4]; 3] = [std::array::from_fn(|i| s[i].xor(s[4 + i])), [s[0], s[1], s[2], s[3]], [s[4], s[5], s[6], s[7]]];
        let b = a.map(|s| [[s[0].xor(s[2]), s[1].xor(s[3])], [s[0], s[1]], [s[2], s[3]]]);
        std::array::from_fn(|i| {
            let s = b[i / 9][i / 3 % 3];
            [s[0].xor(s[1]), s[0], s[1]][i % 3]
        })
    }
    /// Adds block b of T s to the message halves m; s is for lanes 0 to 7 and 8 to 15.
    #[inline(always)]
    #[allow(unreachable_code)]
    pub fn add(&self, b: usize, s: &[[V; 8]; 2], m: &mut [V; 16]) {
        let t = &self.0[b];
        #[cfg(target_arch = "aarch64")]
        return crate::neon::hankel_add(t, s, m);
        #[inline(always)]
        fn join<const M: i32>(t: &[V; 27], s: &[V; 27]) -> [V; 8] {
            let two = |i: usize| {
                let p = s[i].clmul::<M>(t[i]);
                [p.xor(s[i + 1].clmul::<M>(t[i + 1])), p.xor(s[i + 2].clmul::<M>(t[i + 2]))]
            };
            let four = |i: usize| {
                let (p, q, r) = (two(i), two(i + 3), two(i + 6));
                [p[0].xor(q[0]), p[1].xor(q[1]), p[0].xor(r[0]), p[1].xor(r[1])]
            };
            let (p, q, r) = (four(0), four(9), four(18));
            std::array::from_fn(|i| p[i & 3].xor(if i < 4 { q[i] } else { r[i - 4] }))
        }
        let half = |s: &[V; 8]| -> [V; 8] {
            let s = &Hankel::expand(*s);
            let (e, o) = (join::<0>(t, s), join::<1>(t, s));
            std::array::from_fn(|i| kred8(e[i], o[i]))
        };
        let (x, y) = (half(&s[0]), half(&s[1]));
        for i in 0..8 {
            let (lo, hi) = V::split32(x[i], y[i]);
            (m[2 * i], m[2 * i + 1]) = (m[2 * i].xor(lo), m[2 * i + 1].xor(hi));
        }
    }
}

/// The nodes of heights 0 to d - 1 of all subtrees, and the root.
pub struct Commit {
    pub root: Dg,
    pub nodes: Vec<Vec<Dg>>,
}
impl Commit {
    /// The tree over the digests of the leaves. Nodes of height d are not hashed: their children go into the root.
    /// A node past the last leaf is zero.
    pub fn new(leaves: Vec<Dg>, trees: &Trees, level: usize, d: usize) -> Commit {
        let (mut nodes, lf) = (vec![leaves], trees.node_lf());
        for h in 1..d {
            let (c, k) = (&nodes[h - 1], trees.node(level, h, None));
            let mut up: Vec<Dg> = zeros(c.len().div_ceil(2));
            let kv = sides(&k);
            let whole = if h + 1 < d { c.len() / 32 * 16 } else { 0 };
            par::pieces(&mut up[..whole], 1024, |i, up| {
                for (o, c) in up.chunks_mut(16).zip(c[2048 * i..].chunks(32)) {
                    let mut m: [V; 16] = std::array::from_fn(|l| unsafe { V::load(c[2 * l..2 * l + 2].as_ptr() as _) });
                    transpose16(&mut m);
                    let mut cv = kv;
                    chain16(&mut cv, &m, lf);
                    o.copy_from_slice(&digests16(&cv));
                }
            });
            for i in whole..up.len() {
                let k = if h + 1 < d { k } else { trees.node(level, h, Some(i / 2)) };
                up[i] = compress(
                    &k[i & 1],
                    &[c[2 * i], c.get(2 * i + 1).copied().unwrap_or_default()].concat().try_into().unwrap(),
                    0,
                    lf,
                );
            }
            nodes.push(up);
        }
        Commit { root: trees.root(level, &nodes[d - 1].concat()), nodes }
    }
    /// The first n siblings of leaf x, from the bottom up.
    pub fn path(&self, x: u64, n: usize, out: &mut Vec<u64>) {
        for (h, l) in self.nodes[..n].iter().enumerate() {
            out.extend(l.get((x as usize >> h) ^ 1).copied().unwrap_or_default());
        }
    }
}
/// Commits to the rows of msg, of 2^m positions at most, as a level.
pub fn commit_level(msg: &[V], f: &Leaves, m: usize, lv: &Level) -> Commit {
    Commit::new(crate::encode::leaves(msg, f, m, lv.n()), &f.trees, f.level, lv.height())
}
/// The same, on t subtrees of 2^d points.
pub fn commit(msg: &[V], f: &Leaves, m: usize, d: usize, t: usize) -> Commit {
    Commit::new(crate::encode::leaves(msg, f, m, t << d), &f.trees, f.level, d)
}
/// The digests of the leaves of level 0 without salt, and the whole codeword, which is written over buf.
pub fn encode_kept(msg: &[V], w: usize, trees: &Trees, d: usize, t: usize, mut buf: Vec<V>) -> (Vec<Dg>, Vec<V>) {
    let f = Leaves { level: 0, w, ns: 0, a: vec![], salts: Salts::Tape(vec![]), trees: *trees };
    let (ws, n) = (w.div_ceil(8), t << d);
    let m = lg(msg.len() / ws).max(d);
    let mut leaves: Vec<Dg> = zeros(n);
    buf.resize(ws * n.next_multiple_of(1 << m), V::zero());
    for (i, b) in buf.chunks_mut(ws << m).enumerate() {
        ntt(b, Some(msg), ws, m, (i << m) as u64, n as u64, msg.len(), 6, &mut |x, v| {
            f.hash(v, x, &mut leaves[x as usize..][..64])
        });
    }
    (leaves, buf)
}
/// The columns of the encoding of msg (w words a position) at the points xs.
pub fn open_columns(msg: &[V], w: usize, m: usize, xs: &[u64]) -> Vec<Vec<u64>> {
    if !xs.is_sorted() {
        let mut rising = xs.to_vec();
        rising.sort();
        let cols = open_columns(msg, w, m, &rising);
        return xs.iter().map(|x| cols[rising.binary_search(x).unwrap()].clone()).collect();
    }
    let (ws, mut out, cosets) = (w.div_ceil(8), vec![], xs.chunk_by(|a, b| a >> m == b >> m));
    if xs.len() < 8 * cosets.clone().count().max(1) || msg.len() <= ws << (m - 1) {
        return columns(msg, w, &xs.iter().map(|&x| tensor(x, m)).collect::<Vec<_>>());
    }
    // many points of one coset share the top layer of the transform
    for xs in cosets {
        let ((lo, hi), t) = (msg.split_at(ws << (m - 1)), V::splat64(omega(xs[0] >> m << 1)));
        let mut half = lo.to_vec();
        half.iter_mut().zip(hi).for_each(|(l, h)| *l = mul_add8(*h, t, *l));
        let n = xs.partition_point(|x| x >> (m - 1) & 1 == 0);
        out.extend(open_columns(&half, w, m - 1, &xs[..n]));
        half.iter_mut().zip(hi).for_each(|(l, h)| *l = l.xor(*h));
        out.extend(open_columns(&half, w, m - 1, &xs[n..]));
    }
    out
}
/// sum_p t[p] msg[p] for each table t. With x t + y u = (x + u)(y + t) + x y + t u, two positions take one product.
pub fn columns(msg: &[V], w: usize, tn: &[Vec<u64>]) -> Vec<Vec<u64>> {
    const RUN: usize = 64;
    let (ws, nt, zero) = (w.div_ceil(8), tn.len(), [0u64; RUN]);
    let n = msg.len() / ws;
    assert!(n % 2 == 0 && tn.iter().all(|t| t.len() >= n));
    // the table after the last one is zero, and so sums x y
    let size = n.div_ceil(16 * RUN).max(4) * RUN;
    let part = |k: usize| {
        let mut acc = vec![[V::zero(); 2]; (nt + 4) * ws];
        for p0 in (k * size..n.min((k + 1) * size)).step_by(RUN) {
            let run = RUN.min(n - p0);
            for j in (0..=nt).step_by(4) {
                let tj: [&[u64]; 4] = std::array::from_fn(|i| tn.get(j + i).map_or(&zero[..run], |t| &t[p0..p0 + run]));
                for c in 0..ws {
                    let mut a: [[V; 2]; 4] = std::array::from_fn(|i| acc[(j + i) * ws + c]);
                    for p in (0..run).step_by(2) {
                        let (x, y) = (msg[(p0 + p) * ws + c], msg[(p0 + p + 1) * ws + c]);
                        for i in 0..4 {
                            let (x, y) = (x.xor(V::splat64(tj[i][p + 1])), y.xor(V::splat64(tj[i][p])));
                            a[i] = [a[i][0].xor(x.clmul::<0>(y)), a[i][1].xor(x.clmul::<0x11>(y))];
                        }
                    }
                    for i in 0..4 {
                        acc[(j + i) * ws + c] = a[i];
                    }
                }
            }
        }
        acc
    };
    let add = |a: Vec<[V; 2]>, b: Vec<[V; 2]>| a.iter().zip(b).map(|(x, y)| [x[0].xor(y[0]), x[1].xor(y[1])]).collect();
    let acc: Vec<[V; 2]> = par::map(n.div_ceil(size).max(1), part).into_iter().reduce(add).unwrap();
    let one = |(c, t): (&[[V; 2]], &Vec<u64>)| {
        let u = V::splat64(kred(t[..n].chunks_exact(2).fold(X::zero(), |s, t| s.xor(kwide(t[0], t[1])))));
        let col = c.iter().zip(&acc[nt * ws..]).flat_map(|(a, b)| kred8(a[0].xor(b[0]), a[1].xor(b[1])).xor(u).words());
        col.take(w).collect()
    };
    acc.chunks(ws).zip(tn).map(one).collect()
}
/// sum_j g[j] tensor(xs[j], m), for one point in each run of 2^d. The upper layers are shared, by transposed butterflies.
pub fn weights(xs: &[u64], g: &[F], m: usize, d: usize) -> Vec<F> {
    fn rec(xs: &[u64], g: &[F], m: usize, d: usize, o: &mut [F]) {
        if xs.is_empty() {
            return;
        }
        if m == d {
            let t = tensor(xs[0], d);
            if d < 3 {
                return o.iter_mut().zip(t).for_each(|(e, k)| *e = g[0].mulk(k));
            }
            return o
                .chunks_mut(8)
                .zip(t.chunks(8))
                .for_each(|(e, k)| F8::all(&g[0]).mulk(unsafe { V::load(k.as_ptr()) }).store(e));
        }
        let (n, (a, b)) = (xs.len().min(1 << (m - 1 - d)), o.split_at_mut(1 << (m - 1)));
        rec(&xs[..n], g, m - 1, d, a);
        rec(&xs[n..], &g[n..], m - 1, d, b);
        let t = omega(xs[0] >> m << 1);
        for (x, y) in a.iter_mut().zip(b) {
            *x += *y;
            *y += x.mulk(t);
        }
    }
    let d = d.min(m);
    let (mut sum, mut o) = (vec![F::ZERO; 1 << m], vec![F::ZERO; 1 << m]);
    for (x, g) in xs.chunks(1 << (m - d)).zip(g.chunks(1 << (m - d))) {
        o.fill(F::ZERO);
        rec(x, g, m, d, &mut o);
        sum.iter_mut().zip(&o).for_each(|(x, y)| *x += *y);
    }
    sum
}
/// The same sum for any points.
pub fn any_weights(xs: &[u64], g: &[F], m: usize) -> Vec<F> {
    let mut s = vec![W8::zero(); (1usize << m).div_ceil(8)];
    for (x, g) in xs.iter().zip(g) {
        let (t, g) = (tensor(*x, m), F8::all(g));
        s.iter_mut().zip(t.chunks(8)).for_each(|(s, k)| s.fmak(g, unsafe { V::load_n(k.as_ptr(), k.len()) }));
    }
    s.iter().flat_map(|s| s.red().un()).take(1 << m).collect()
}
/// Words at a stride of w, as a message.
pub fn message(words: &[u64], w: usize) -> Vec<V> {
    words.chunks(w).flat_map(|p| p.chunks(8).map(|c| unsafe { V::load_n(c.as_ptr(), c.len()) })).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn openings_match_the_tree() {
        let (w, m, d, t) = (55, 7, 6, 5);
        let f = Leaves {
            level: 0,
            w,
            ns: 8,
            a: prg(&[2; 4], 0, 62),
            salts: Salts::Stream(Stream::new(&[3; 8], "salt", 8 * 320)),
            trees: Trees::Keyed([4; 4]),
        };
        let words = prg(&[1; 4], 0, w * 100);
        let msg = message(&words, w);
        let c = commit(&msg, &f, m, d, t);
        let xs = [5, 70, 190, 200, 319];
        for (x, col) in xs.iter().zip(open_columns(&msg, w, m, &xs)) {
            let tn = tensor(*x, m);
            assert_eq!(col[54], (0..100).fold(0, |s, p| s ^ kmul(tn[p], words[p * w + 54])));
            assert_eq!(c.nodes[0][*x as usize], kh(&kx(&[4; 4], 0), &[f.dress(*x, &col), vec![*x]].concat()));
        }
        let g: Vec<F> = elems(&prg(&[5; 4], 0, 15));
        let s = weights(&xs, &g, m, d);
        assert_eq!(s[77], xs.iter().zip(&g).fold(F::ZERO, |s, (x, g)| s + g.mulk(tensor(*x, m)[77])));
    }
}
