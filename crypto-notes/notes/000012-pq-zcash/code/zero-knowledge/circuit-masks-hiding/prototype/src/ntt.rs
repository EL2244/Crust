//! Transforms on subgroups of F, with sixteen lanes.
use crate::field::*;

pub fn reverse(i: usize, bits: usize) -> usize {
    if bits == 0 { 0 } else { i.reverse_bits() >> (usize::BITS as usize - bits) }
}

/// Values in natural order from coefficients in bit-reversed order. The table holds the powers of the root, of which
/// every stride-th is used. Halves are finished first, so that the work stays in the cache.
fn dit(a: &mut [V], powers: &[F], stride: usize) {
    let (x, y) = a.split_at_mut(a.len() / 2);
    if x.len() > 1 {
        dit(x, powers, 2 * stride);
        dit(y, powers, 2 * stride)
    }
    for j in 0..x.len() {
        let t = y[j].scale(powers[j * stride]);
        y[j] = x[j] - t;
        x[j] = x[j] + t
    }
}
fn permute(a: &mut [V]) {
    let k = a.len().trailing_zeros() as usize;
    for i in 0..a.len() {
        let j = reverse(i, k);
        if i < j {
            a.swap(i, j)
        }
    }
}

/// Coefficients of the columns, from their values on shift * (the subgroup of order n). Sixteen columns share a
/// transform.
pub fn interpolate(cols: &[Vec<F>], shift: F) -> Vec<Vec<F>> {
    let n = cols[0].len();
    let w = powers(F::root(n.trailing_zeros() as usize).inv(), n / 2);
    let s: Vec<F> = powers(shift.inv(), n).iter().map(|&x| x * F::new(n as u32).inv()).collect();
    let mut out = vec![];
    for g in cols.chunks(16) {
        let mut a: Vec<V> = (0..n).map(|i| V::from(|k| if k < g.len() { g[k][i] } else { F::ZERO })).collect();
        permute(&mut a);
        dit(&mut a, &w, 1);
        for k in 0..g.len() {
            out.push((0..n).map(|i| a[i].0[k] * s[i]).collect())
        }
    }
    out
}

/// Values of w polynomials on a coset of order n. Entry i * w + c holds polynomial c at the points 16 i, ..., 16 i +
/// 15.
pub struct Code {
    pub w: usize,
    pub n: usize,
    pub data: Vec<V>,
}
impl Code {
    pub fn block(&self, i: usize) -> &[V] {
        &self.data[i * self.w..(i + 1) * self.w]
    }
    pub fn row(&self, x: usize) -> Vec<F> {
        self.block(x / 16).iter().map(|v| v.0[x % 16]).collect()
    }
}
/// Evaluates w polynomials of len coefficients at shift * root^x for x < n. Lane k works on the coset of root^k.
pub fn encode(w: usize, len: usize, coef: impl Fn(usize, usize) -> F, n: usize, shift: F) -> Code {
    let (m, root) = (n / 16, F::root(n.trailing_zeros() as usize));
    let bits = m.trailing_zeros() as usize;
    let s = powers(V::from(|k| shift * pow(root, k as u64)), len);
    let mut data = vec![V::default(); m * w];
    let (mut a, tw) = (vec![V::default(); m], powers(pow(root, 16), m / 2));
    for c in 0..w {
        a.fill(V::default());
        for j in 0..len {
            let r = reverse(j % m, bits);
            a[r] = a[r] + s[j].scale(coef(c, j))
        }
        dit(&mut a, &tw, 1);
        for i in 0..m {
            data[i * w + c] = a[i]
        }
    }
    Code { w, n, data }
}
pub fn encode_cols(coefs: &[Vec<F>], n: usize, shift: F) -> Code {
    encode(coefs.len(), coefs[0].len(), |c, j| coefs[c][j], n, shift)
}

/// The sums of w[i] * col[i], for each column.
pub fn weigh(cols: &[Vec<F>], w: &[E]) -> Vec<E> {
    let wv: Vec<EV> = w.chunks(16).map(|c| EV::from(|k| c[k])).collect();
    cols.iter()
        .map(|c| c.chunks(16).zip(&wv).fold(EV::zero(), |s, (x, &y)| s + y.times(V::from(|k| x[k]))).sum())
        .collect()
}
/// The combination of the columns under the weights w.
pub fn combine(cols: &[Vec<F>], w: &[E]) -> Vec<E> {
    let wv: Vec<EV> = w.iter().map(|e| e.wide()).collect();
    let mut out = vec![];
    for i in (0..cols[0].len()).step_by(16) {
        let s = cols.iter().zip(&wv).fold(EV::zero(), |s, (c, &y)| s + y.times(V::from(|k| c[i + k])));
        out.extend((0..16).map(|k| s.lane(k)))
    }
    out
}
