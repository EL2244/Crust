//! Encoding and hashing of the leaves in one pass through the cache.
//!
//! Block c of a leaf's hash reads only words 8 c to 8 c + 7 of the column. So we take a *unit* of at most 2^13 points, and encode
//! and hash eight rows at a time, keeping one chaining value a point.
use crate::hash::*;
use crate::pcs::{zeros, Hankel, Leaves};
use crate::simd::*;

/// Butterflies by carry-less products.
#[cfg(not(all(
    target_feature = "gfni",
    target_feature = "avx512vbmi",
    target_feature = "avx512vl",
    target_feature = "vpclmulqdq"
)))]
mod engine {
    use super::*;
    use crate::field::*;
    pub type Tw = V;
    pub struct Engine;
    impl Engine {
        pub fn new() -> Engine {
            Engine
        }
        #[inline(always)]
        pub fn twiddle(&self, x: u64) -> Tw {
            V::splat64(omega(x))
        }
        #[inline(always)]
        pub fn add(a: Tw, b: Tw) -> Tw {
            a.xor(b)
        }
        #[inline(always)]
        pub fn enter(&self, x: V) -> V {
            x
        }
        #[inline(always)]
        pub fn leave(&self, x: V) -> V {
            x
        }
        #[inline(always)]
        pub fn butterfly<const N: usize>(&self, l: &mut V, h: &mut V, t: &Tw) {
            *l = kred8(h.clmul::<0>(*t), h.clmul::<1>(*t)).xor(*l);
            *h = h.xor(*l);
        }
    }
}
/// Butterflies by byte products, in the tower basis.
#[cfg(all(target_feature = "gfni", target_feature = "avx512vbmi", target_feature = "avx512vl", target_feature = "vpclmulqdq"))]
mod engine {
    use super::*;
    use crate::wide::gfni::tower::{butterfly, spread, tower, Tower, Twiddle};
    pub type Tw = Twiddle;
    pub struct Engine(&'static Tower);
    impl Engine {
        pub fn new() -> Engine {
            Engine(tower())
        }
        #[inline(always)]
        pub fn twiddle(&self, x: u64) -> Tw {
            self.0.at(x)
        }
        #[inline(always)]
        pub fn add(a: Tw, b: Tw) -> Tw {
            a ^ b
        }
        #[inline(always)]
        pub fn enter(&self, x: V) -> V {
            V(self.0.enter(x.0))
        }
        #[inline(always)]
        pub fn leave(&self, x: V) -> V {
            V(self.0.leave(x.0))
        }
        #[inline(always)]
        pub fn butterfly<const N: usize>(&self, l: &mut V, h: &mut V, t: &Tw) {
            butterfly::<N>(&mut l.0, &mut h.0, &spread(*t), &self.0.swap)
        }
    }
}
use engine::*;

/// Layer $l of L layers on the 2^L entries of $a; the twiddles are listed from the top layer down.
macro_rules! layer {
    ($e:expr, $a:ident, $t:ident, $n:expr, $big:expr, $l:expr) => {
        for i in 0..1usize << ($big - 1) {
            let (g, o) = (i >> $l, i & ((1 << $l) - 1));
            let (p, q) = ((g << ($l + 1)) + o, (g << ($l + 1)) + o + (1 << $l));
            let (mut l, mut h) = ($a[p], $a[q]);
            $e.butterfly::<$n>(&mut l, &mut h, &$t[(1 << ($big - 1 - $l)) - 1 + g]);
            ($a[p], $a[q]) = (l, h);
        }
    };
}
/// The twiddles of the top layers of the transform on the 2^m points from x0; even has those of 0, 2, .., 14.
#[inline(always)]
fn twiddles<const T: usize>(e: &Engine, even: &[Tw; 8], x0: u64, m: usize) -> [Tw; T] {
    let mut t = [even[0]; T];
    macro_rules! fill {
        ($($l:literal: $($i:literal)*;)*) => { $( if T >= (2 << $l) - 1 {
            let base = e.twiddle(x0 >> (m - 1 - $l));
            $( t[(1 << $l) - 1 + $i] = Engine::add(base, even[$i]); )*
        } )* };
    }
    fill!(0: 0; 1: 0 1; 2: 0 1 2 3; 3: 0 1 2 3 4 5 6 7;);
    t
}
/// Vectors left free between the eighths of a unit, so that they do not meet in the same sets of the cache.
const GAP: usize = 9;
/// Three layers, on eight runs of q vectors that lie at a stride.
#[inline(always)]
fn pass8<const N: usize>(e: &Engine, t: &[Tw; 7], b: &mut [V], q: usize, stride: usize, load: impl Fn(&[V], usize) -> V) {
    assert!(b.len() >= 7 * stride + q);
    for i in 0..q {
        let mut a: [V; 8] = std::array::from_fn(|k| load(b, i + k * stride));
        layer!(e, a, t, N, 3, 2);
        layer!(e, a, t, N, 3, 1);
        layer!(e, a, t, N, 3, 0);
        (0..8).for_each(|k| unsafe { *b.get_unchecked_mut(i + k * stride) = a[k] });
    }
}
fn inner8<const N: usize>(e: &Engine, t: &[Tw; 7], b: &mut [V]) {
    pass8::<N>(e, t, b, b.len() / 8, b.len() / 8, |b, i| unsafe { *b.get_unchecked(i) })
}
/// The same from the coefficients s; with a twiddle top, s is twice as long, and we take one half of the layer above.
fn first8<const N: usize>(e: &Engine, t: &[Tw; 7], b: &mut [V], q: usize, s: &[V], top: Option<Tw>) {
    let half = 8 * (q + GAP);
    assert!(s.len() >= half << top.is_some() as usize);
    let Some(top) = top else { return pass8::<N>(e, t, b, q, q + GAP, |_, i| unsafe { *s.get_unchecked(i) }) };
    pass8::<N>(e, t, b, q, q + GAP, |_, i| {
        let (mut l, mut h) = unsafe { (*s.get_unchecked(i), *s.get_unchecked(i + half)) };
        e.butterfly::<N>(&mut l, &mut h, &top);
        l
    })
}
fn pass2<const N: usize>(e: &Engine, b: &mut [V], x0: u64, m: usize) {
    let (t, (lo, hi)) = (e.twiddle(x0 >> (m - 1)), b.split_at_mut(1 << (m - 1)));
    lo.iter_mut().zip(hi).for_each(|(l, h)| e.butterfly::<N>(l, h, &t));
}
/// Calls $f::<N> with the size in bytes of the subfield that holds omega of all numbers up to $x.
macro_rules! sized {
    ($x:expr, $f:ident, $($arg:expr),*) => {
        if $x < 1 << 8 { $f::<1>($($arg),*) } else if $x < 1 << 16 { $f::<2>($($arg),*) } else { $f::<4>($($arg),*) }
    };
}
/// The last four layers on sixteen points; the lowest WIDE layers have twiddles outside GF(2^16).
fn bottom<const WIDE: usize>(e: &Engine, even: &[Tw; 8], b: &mut [V], x: u64) {
    let (mut a, t): ([V; 16], _) = ((&*b).try_into().unwrap(), twiddles::<15>(e, even, x, 4));
    macro_rules! one {
        ($($l:literal)*) => { $( if WIDE > $l { layer!(e, a, t, 4, 4, $l) } else { layer!(e, a, t, 2, 4, $l) } )* };
    }
    one!(3 2 1 0);
    b.copy_from_slice(&a);
}
/// The transform on the 2^m points from x0. Runs of 16 values go to done as they are ready.
fn transform(e: &Engine, even: &[Tw; 8], b: &mut [V], x0: u64, m: usize, lim: u64, done: &mut impl FnMut(u64, &[V])) {
    if m == 4 {
        match x0 >> 16 {
            0 => bottom::<0>(e, even, b, x0),
            1 => bottom::<1>(e, even, b, x0),
            2..4 => bottom::<2>(e, even, b, x0),
            4..8 => bottom::<3>(e, even, b, x0),
            _ => bottom::<4>(e, even, b, x0),
        }
        return done(x0, b);
    }
    let step = if m >= 7 { 3 } else { 1 };
    if step == 3 {
        sized!((x0 + (1 << m) - 1) >> (m - 3), inner8, e, &twiddles(e, even, x0, m), b);
    } else {
        sized!(x0 >> (m - 1), pass2, e, b, x0, m);
    }
    for (k, c) in b.chunks_mut(1 << (m - step)).enumerate() {
        let x = x0 + (k << (m - step)) as u64;
        if x < lim {
            transform(e, even, c, x, m - step, lim, done);
        }
    }
}
/// The digests of the first n columns of the encoding of msg, which has at most 2^m positions.
pub fn leaves(msg: &[V], f: &Leaves, m: usize, n: usize) -> Vec<Dg> {
    let (e, ws, total) = (Engine::new(), f.w.div_ceil(8), f.w + f.ns);
    // short rows are taken as rows of 2^7 coefficients
    let m = m.max(7);
    let u = if m > 13 { m - 1 } else { m };
    assert!(n % 16 == 0 && n <= 1 << 24 && (f.ns == 0 || f.ns == 8));
    let q = 1 << (u - 3);
    let (len, even) = ((q + GAP) << (m - u + 3), std::array::from_fn(|i| e.twiddle(2 * i as u64)));
    let mut rows = vec![V::zero(); ws * len];
    for (p, c) in msg.chunks(ws).enumerate() {
        c.iter().enumerate().for_each(|(i, v)| rows[i * len + p / q * (q + GAP) + p % q] = e.enter(*v));
    }
    let (key, hankel, z) = (sides(&f.trees.node(f.level, 0, None)), Hankel::new(&f.a[..f.a.len() * f.ns / 8], ws), V::zero());
    let (mut out, mut buf): (Vec<Dg>, Vec<V>) = (zeros(n), zeros(8 * (q + GAP)));
    let (mut cv, mut salts) = (vec![key; 1 << (u - 4)], vec![[[z; 8]; 2]; if f.ns > 0 { 1 << (u - 4) } else { 0 }]);
    // the index, if leaves have one, follows the data, in the last block or in a block of its own
    let index = |b: &mut [V; 16], x: u64| {
        b[total % 8 * 2..].fill(z);
        if f.trees.index() == 1 {
            (b[total % 8 * 2], b[total % 8 * 2 + 1]) = count16((f.level as u64) << 40 | x);
        }
    };
    for x0 in (0..n as u64).step_by(1 << u) {
        let groups = (n - x0 as usize).min(1 << u) / 16;
        cv.fill(key);
        for (g, s) in salts.iter_mut().enumerate().take(groups) {
            let (x, mut b) = (x0 + 16 * g as u64, [z; 16]);
            *s = [f.salts.eight(x), f.salts.eight(x + 8)];
            (0..8).for_each(|i| (b[2 * i], b[2 * i + 1]) = V::split32(s[0][i], s[1][i]));
            cv[g] = compress16(&key, &b, z, z, f.trees.leaf_lf(0, total))[..8].try_into().unwrap();
        }
        let (t, top) = (twiddles(&e, &even, x0, u), (u < m).then(|| e.twiddle(x0 >> u)));
        for (c, rows) in rows.chunks(len).enumerate() {
            let block = c + f.ns / 8;
            let mut hash = |x: u64, b: &[V]| {
                let (g, mut b): (_, [V; 16]) = ((x - x0) as usize / 16, std::array::from_fn(|i| e.leave(b[i])));
                transpose16(&mut b);
                if let Some(s) = salts.get(g) {
                    hankel.add(c, s, &mut b);
                }
                if block == total / 8 {
                    index(&mut b, x);
                }
                cv[g] = compress16(&cv[g], &b, z, z, f.trees.leaf_lf(block, total))[..8].try_into().unwrap();
            };
            sized!((x0 + (1 << u) - 1) >> (u - 3), first8, &e, &t, &mut buf, q, rows, top);
            for (k, b) in buf.chunks_mut(q + GAP).take((16 * groups).div_ceil(q)).enumerate() {
                transform(&e, &even, &mut b[..q], x0 + (k * q) as u64, u - 3, n as u64, &mut hash);
            }
        }
        for (g, o) in out[x0 as usize..].chunks_mut(16).take(groups).enumerate() {
            if total % 8 == 0 && f.trees.index() == 1 {
                let mut b = [z; 16];
                index(&mut b, x0 + 16 * g as u64);
                cv[g] = compress16(&cv[g], &b, z, z, f.trees.leaf_lf(total / 8, total))[..8].try_into().unwrap();
            }
            o.copy_from_slice(&digests16(&cv[g]));
        }
    }
    out
}
