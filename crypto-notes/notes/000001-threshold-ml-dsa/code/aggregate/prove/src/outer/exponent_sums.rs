//! The kernels of the sumchecks of the arithmetic table's prover. Each round is one pass that folds by the
//! last challenge and evaluates the next round's polynomial at 0, infinity and, for four factors, X and X +
//! 1.
use crate::outer::field::*;
use crate::outer::pool::Buf;
use crate::outer::pool::Shared;
use crate::outer::simd::*;
use aggregate_simd::isa::*;
use rayon::prelude::*;

/// A round's values at 0, infinity, X and X + 1.
pub type T4 = [E; 4];
/// Sums of those values.
pub type W4 = [Sum; 4];
/// A sum of products, kept as the sums of the Karatsuba products and put together once, when the sum is read.
#[derive(Clone, Copy)]
pub struct Sum([K8W; KAR]);
impl Sum {
    /// The empty sum.
    #[inline(always)]
    pub fn zero() -> Sum {
        Sum([K8W::zero(); KAR])
    }
    /// Adds a b.
    #[inline(always)]
    pub fn add(&mut self, a: E8, b: E8) {
        let (a, b) = (a.kar(), b.kar());
        for i in 0..KAR {
            self.0[i] = self.0[i] + a[i].mul_wide(b[i])
        }
    }
    /// The sum.
    #[inline(always)]
    pub fn reduce(&self) -> E8 {
        E8::kar_end(self.0).reduce()
    }
}
/// One in every lane.
pub fn ones() -> E8 {
    E8::splat(E::ONE)
}
/// The sum of two sets of values.
pub fn add4(a: T4, b: T4) -> T4 {
    crate::outer::arr::from_fn(|i| a[i] + b[i])
}
/// The values, summed over the lanes.
pub fn hsum4(a: &W4) -> T4 {
    crate::outer::arr::from_fn(|i| a[i].reduce().hsum())
}
/// The sum of f over 0..n in chunks of ch, in parallel when there are several.
pub fn psum(n: usize, ch: usize, f: impl Fn(usize, usize) -> T4 + Sync) -> T4 {
    if n <= 2 * ch {
        return f(0, n);
    }
    (0..n.div_ceil(ch)).into_par_iter().map(|i| f(i * ch, n.min(i * ch + ch))).reduce(|| [E::ZERO; 4], add4)
}
/// Calls f over 0..n in chunks of ch, in parallel when there are several.
pub fn pfor(n: usize, ch: usize, f: impl Fn(usize, usize) + Sync) {
    psum(n, ch, |a, b| {
        f(a, b);
        [E::ZERO; 4]
    });
}
/// The inverses of non-zero elements, with one inversion.
pub fn inv_all(v: &[E]) -> Vec<E> {
    let mut pre = Vec::with_capacity(v.len());
    let mut a = v
        .iter()
        .fold(E::ONE, |a, &x| {
            pre.push(a);
            a * x
        })
        .inv();
    for i in (0..v.len()).rev() {
        pre[i] *= a;
        a *= v[i]
    }
    pre
}
/// a + r (a + b): the line through a at 0 and b at 1.
#[inline(always)]
pub fn lerp(a: E8, b: E8, r: E8) -> E8 {
    let m = r.mul_wide(a + b).0;
    E8(crate::outer::arr::from_fn(|l| m[l].reduce_add(a.0[l])))
}
/// v times X in each lane.
#[inline(always)]
pub fn mulx(v: E8) -> E8 {
    E8(crate::outer::arr::map(v.0, |k| {
        K8(_mm512_ternarylogic_epi64::<0x78>(
            _mm512_add_epi64(k.0, k.0),
            _mm512_srai_epi64::<63>(k.0),
            _mm512_set1_epi64(0x1b),
        ))
    }))
}
/// The values at 0, infinity, X and X + 1 of a quadratic from those at 0, 1 and infinity.
#[inline(always)]
pub fn points(a0: E8, q1: E8, a2: E8) -> [E8; 4] {
    let w = a0 + mulx(q1 + a0 + a2 + mulx(a2));
    [a0, a2, w, w + q1 + a0]
}
/// points of the product of two lines.
#[inline(always)]
fn quad(x: [E8; 2], y: [E8; 2]) -> [E8; 4] {
    points(x[0] * y[0], x[1] * y[1], (x[0] + x[1]) * (y[0] + y[1]))
}
/// Adds the values of the product of A lines; the factors from index live on are the constant one.
#[inline(always)]
pub fn eval<const A: usize>(acc: &mut W4, v: &[[E8; 2]; A], live: usize) {
    if A == 2 {
        acc[0].add(v[0][0], v[1][0]);
        acc[1].add(v[0][0] + v[0][1], v[1][0] + v[1][1]);
        return;
    }
    if live <= 1 {
        let d = v[0][0] + v[0][1];
        let w = v[0][0] + mulx(d);
        for (i, x) in [(0, v[0][0]), (2, w), (3, w + d)] {
            acc[i].add(x, ones())
        }
        return;
    }
    if live == 2 {
        let (c, d) = (v[0][0] + v[0][1], v[1][0] + v[1][1]);
        let (x, y) = (v[0][0] + mulx(c), v[1][0] + mulx(d));
        acc[0].add(v[0][0], v[1][0]);
        acc[2].add(x, y);
        acc[3].add(x + c, y + d);
        return;
    }
    let p = quad(v[0], v[1]);
    if live == 3 {
        let d = v[2][0] + v[2][1];
        let w = v[2][0] + mulx(d);
        acc[0].add(p[0], v[2][0]);
        acc[2].add(p[2], w);
        acc[3].add(p[3], w + d);
    } else {
        let q = quad(v[2], v[A - 1]);
        for i in 0..4 {
            acc[i].add(p[i], q[i])
        }
    }
}
/// Adds the first A sums of x, times w.
#[inline(always)]
pub fn scale_into<const A: usize>(acc: &mut W4, x: &W4, w: E8) {
    for i in 0..A {
        acc[i].add(x[i].reduce(), w)
    }
}

/// A product table: entry i is the product over bits j of `f[j]`.0 or `f[j]`.1.
pub struct Tensor {
    lo: Vec<E8>,
    hi: Vec<E8>,
    sh: usize,
}
impl Tensor {
    /// The table of these pairs of factors, lowest bit first.
    pub fn new(f: &[(E, E)]) -> Tensor {
        let tab = |f: &[(E, E)]| {
            f.iter().fold(vec![E::ONE], |t, &(a, b)| {
                t.iter().map(|&x| x * a).chain(t.iter().map(|&x| x * b)).collect::<Vec<_>>()
            })
        };
        let m = f.len().min(3.max(f.len() / 2 + 2));
        let wider = |t: Vec<E8>, &(a, b): &(E, E)| {
            let (a, b) = (E8::splat(a), E8::splat(b));
            t.iter().map(|&x| x * a).chain(t.iter().map(|&x| x * b)).collect()
        };
        Tensor {
            lo: f[3..m].iter().fold(pack(&tab(&f[..3])), wider),
            hi: tab(&f[m..]).into_iter().map(E8::splat).collect(),
            sh: m - 3,
        }
    }
    /// The table of eq(p, .).
    pub fn eq(p: &[E]) -> Tensor {
        Self::new(&p.iter().map(|&p| (p + E::ONE, p)).collect::<Vec<_>>())
    }
    /// The table of 1 / eq(p, .), for points with no coordinate 0 or 1.
    pub fn eq_inv(p: &[E]) -> Tensor {
        let i = inv_all(&p.iter().flat_map(|&p| [p + E::ONE, p]).collect::<Vec<_>>());
        Self::new(&i.chunks(2).map(|c| (c[0], c[1])).collect::<Vec<_>>())
    }
    /// Block k of eight entries.
    #[inline(always)]
    pub fn at(&self, k: usize) -> E8 {
        self.lo[k & ((1 << self.sh) - 1)] * self.hi[k >> self.sh]
    }
    /// The first n blocks.
    pub fn table(&self, n: usize) -> Buf<E8> {
        let mut o = Buf::pooled(n);
        let p = Shared(o.as_mut_ptr());
        pfor(n, 128, |s, t| {
            for k in s..t {
                // SAFETY: k < n, the length of the buffer, and each task writes its own range of k.
                unsafe { *p.at(k) = self.at(k) }
            }
        });
        o
    }
    /// The blocks of the whole table.
    pub fn blocks(&self) -> usize {
        self.lo.len() * self.hi.len()
    }
}
/// The whole table of eq(p, .).
pub fn eq_buf(p: &[E]) -> Buf<E8> {
    let t = Tensor::eq(p);
    t.table(t.blocks())
}
/// The table of eq that rows takes: over all coordinates but the last, and at least three.
pub fn eq_rows(p: &[E]) -> Buf<E8> {
    eq_buf(&p[..3.max(p.len() - 1)])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::field::CheckRng;

    #[test]
    fn tables_of_eq_are_eq() {
        let p = CheckRng::new(5).es(7);
        let (t, plain) = (Tensor::eq(&p), eq_table(&p));
        for (k, e) in t.table(t.blocks()).iter().enumerate() {
            assert_eq!(e.to_array()[..], plain[8 * k..8 * k + 8]);
        }
        let inv = inv_all(&p);
        assert!(p.iter().zip(&inv).all(|(a, b)| *a * *b == E::ONE));
    }
}
