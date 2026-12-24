//! Polynomials in the novel basis X_p = prod s_b^(p_b), s_0 = X, s_(b+1) = s_b^2 + s_b. Wide buffers are
//! [position][lane].
use crate::field::*;
use rayon::prelude::*;
/// Coefficients to values on points x0 .. x0 + 2^m (x0 a multiple of 2^m).
pub fn ntt<F: Fld>(a: &mut [F], m: usize, x0: u64) {
    if m == 0 {
        return;
    }
    let t = F::omega(x0 >> (m - 1));
    let (l, h) = a.split_at_mut(a.len() / 2);
    if t == 0 {
        for (x, y) in l.iter().zip(h.iter_mut()) {
            *y += *x;
        }
    } else {
        for (x, y) in l.iter_mut().zip(h.iter_mut()) {
            *x += y.mulk(t);
            *y += *x;
        }
    }
    if m > 1 {
        ntt(l, m - 1, x0);
        ntt(h, m - 1, x0 + (1 << (m - 1)));
    }
}
pub fn intt<F: Fld>(a: &mut [F], m: usize, x0: u64) {
    if m == 0 {
        return;
    }
    let t = F::omega(x0 >> (m - 1));
    let (l, h) = a.split_at_mut(a.len() / 2);
    if m > 1 {
        intt(l, m - 1, x0);
        intt(h, m - 1, x0 + (1 << (m - 1)));
    }
    if t == 0 {
        for (x, y) in l.iter().zip(h.iter_mut()) {
            *y += *x;
        }
    } else {
        for (x, y) in l.iter_mut().zip(h.iter_mut()) {
            *y += *x;
            *x += y.mulk(t);
        }
    }
}
/// Interleaved RS encoding of equal-length rows at rate 2^-b: out[x * rows + i] = row_i(w_x).
pub fn encode<F: Fld>(rows: &[&[F]], b: usize) -> Vec<F> {
    let (w, k) = (rows.len(), rows[0].len());
    let lk = k.ilog2() as usize;
    let t: Vec<F> = (0..k * w).map(|i| rows[i % w][i / w]).collect();
    let n = (k * w) << b;
    let mut o = vec![rows[0][0]; n];
    let job = |(c, s): (usize, &mut [F])| {
        s.copy_from_slice(&t);
        ntt(s, lk, (c << lk) as u64)
    };
    if n > 1 << 14 {
        o.par_chunks_mut(k * w).enumerate().for_each(job)
    } else {
        o.chunks_mut(k * w).enumerate().for_each(job)
    }
    o
}
/// As encode, but rows with direct[i] set are computed point by point.
pub fn encode_with<F: Fld>(rows: &[&[F]], b: usize, direct: &[Option<Box<dyn Fn(usize) -> F + Sync + '_>>]) -> Vec<F> {
    let (w, k) = (rows.len(), rows[0].len());
    let ix: Vec<usize> = (0..w).filter(|&i| direct[i].is_none()).collect();
    let v = ix.len();
    if v == w {
        return encode(rows, b);
    }
    let t: Vec<F> = (0..k * v).map(|i| rows[ix[i % v]][i / v]).collect();
    let n = (k * w) << b;
    let mut o = vec![rows[0][0]; n];
    o.par_chunks_mut(k * w).enumerate().for_each_init(
        || t.clone(),
        |u, (c, s)| {
            u.copy_from_slice(&t);
            ntt(u, k.ilog2() as usize, (c * k) as u64);
            for (x, (l, e)) in s.chunks_mut(w).zip(u.chunks(v)).enumerate() {
                for (i, y) in ix.iter().zip(e) {
                    l[*i] = *y;
                }
                for (y, d) in l.iter_mut().zip(direct) {
                    if let Some(f) = d {
                        *y = f(c * k + x);
                    }
                }
            }
        },
    );
    o
}
pub fn refs<F>(m: &[Vec<F>]) -> Vec<&[F]> {
    m.iter().map(|r| &r[..]).collect()
}
/// s_0(x) .. s_(n-1)(x)
pub fn spt<F: Fld>(x: F, n: usize) -> Vec<F> {
    let mut v = vec![x];
    for i in 1..n {
        v.push(v[i - 1] * v[i - 1] + v[i - 1]);
    }
    v.truncate(n);
    v
}
/// Tensor factor: Some(p) = (1, p), None = (0, 1). Factor b acts on index bit b.
pub type Pt<F> = Vec<Option<F>>;
pub fn some<F: Fld>(v: &[F]) -> Pt<F> {
    v.iter().map(|x| Some(*x)).collect()
}
pub fn tensor<F: Fld>(p: &[Option<F>], c: F) -> Vec<F> {
    let mut t = vec![F::ZERO; 1 << p.len()];
    t[0] = c;
    for (b, f) in p.iter().enumerate() {
        let (l, h) = t.split_at_mut(1 << b);
        for (x, y) in l.iter_mut().zip(h) {
            match f {
                Some(s) => *y = *x * *s,
                None => {
                    *y = *x;
                    *x = F::ZERO
                }
            }
        }
    }
    t
}
/// Value of the folded weight: prod (p_b + r_b), times c if given.
pub fn wfold<F: Fld>(p: &[Option<F>], r: &[F], c: Option<F>) -> F {
    p.iter().zip(r).filter_map(|(p, r)| p.map(|p| p + *r)).chain(c).reduce(|a, b| a * b).unwrap_or(F::ONE)
}
pub fn dpt<F: Fld>(x: u64, n: usize) -> Pt<F> {
    (0..n).map(|b| Some(F::dom(x >> b))).collect()
}
/// Multilinear value sum_i f_i prod r_b^(i_b).
pub fn mle<F: Fld>(f: &[F], r: &[F]) -> F {
    let mut f = f.to_vec();
    for x in r.iter().rev() {
        fold(&mut f, *x);
    }
    f[0]
}
pub fn eval<F: Fld>(f: &[F], x: F) -> F {
    mle(f, &spt(x, f.len().ilog2() as usize))
}
pub fn fold<F: Fld>(f: &mut Vec<F>, r: F) {
    let n = f.len() / 2;
    let (l, h) = f.split_at_mut(n);
    for (x, y) in l.iter_mut().zip(h) {
        *x += *y * r;
    }
    f.truncate(n);
}
pub fn foldw<F: Fld>(w: &mut Vec<F>, r: F) {
    let n = w.len() / 2;
    let (l, h) = w.split_at_mut(n);
    for (x, y) in l.iter_mut().zip(h) {
        *x = *x * r + *y;
    }
    w.truncate(n);
}
/// Round polynomial (f0 + X f1)(w1 + X w0) without its middle coefficient, which is the running claim.
pub fn round<F: Fld>(f: &[F], w: &[F]) -> [F; 2] {
    let n = f.len() / 2;
    [F::dot(&f[..n], &w[n..]), F::dot(&f[n..], &w[..n])]
}
pub fn next<F: Fld>(claim: F, m: &[F], r: F) -> F {
    m[0] + r * (claim + r * m[1])
}
/// out += sum c * tensor(dpt(x)), by a pruned transposed transform.
pub fn dom_weights<F: Fld>(pts: &mut Vec<(u64, F)>, out: &mut [F]) {
    fn go<F: Fld>(p: &[(u64, F)], b: usize, o: &mut [F]) {
        if b == 0 {
            o[0] = p.iter().fold(F::ZERO, |s, x| s + x.1);
            return;
        }
        let s = p.partition_point(|x| x.0 >> (b - 1) & 1 == 0);
        let (l, h) = o.split_at_mut(1 << (b - 1));
        if s == 0 || s == p.len() {
            go(p, b - 1, l);
            let t = F::omega(p[0].0 >> (b - 1));
            for (x, y) in l.iter().zip(h) {
                *y = x.mulk(t);
            }
        } else {
            go(&p[..s], b - 1, l);
            go(&p[s..], b - 1, h);
            let t = F::omega(p[0].0 >> (b - 1));
            for (x, y) in l.iter_mut().zip(h) {
                *x += *y;
                *y += x.mulk(t);
            }
        }
    }
    let m = out.len().ilog2() as usize;
    pts.sort_by_key(|x| x.0);
    let mut t = vec![F::ZERO; out.len()];
    for g in pts.chunk_by(|a, b| a.0 >> m == b.0 >> m) {
        go(g, m, &mut t);
        for (x, y) in out.iter_mut().zip(&t) {
            *x += *y;
        }
    }
}
/// Values on V_j (wide) with leading coefficients lc of s_j, extended to V_(j+1).
fn extend<F: Fld>(e: &[F], j: usize, lc: Option<&[F]>) -> Vec<F> {
    let mut o = e.to_vec();
    intt(&mut o, j, 0);
    ntt(&mut o, j, 1 << j);
    if let Some(l) = lc {
        for r in o.chunks_mut(l.len()) {
            for (x, y) in r.iter_mut().zip(l) {
                *x += *y;
            }
        }
    }
    o
}
/// prod (X + t), padded to k coefficients; needs |s| < k.
pub fn from_roots<F: Fld>(s: &[F], k: usize) -> Vec<F> {
    assert!(s.len() < k);
    let n = (s.len() + 1).next_power_of_two();
    let mut e = s.to_vec();
    e.resize(n, F::ONE);
    let mut lc = vec![F::ONE; s.len()];
    lc.resize(n, F::ZERO);
    let m = n.ilog2() as usize;
    for j in 0..m {
        let (w, o) = (n >> j, extend(&e, j, Some(&lc)));
        e = e.chunks(w).chain(o.chunks(w)).flat_map(|r| (0..w / 2).map(move |b| r[b] * r[b + w / 2])).collect();
        lc = lc[w / 2..].to_vec();
    }
    intt(&mut e, m, 0);
    e.resize(k, F::ZERO);
    e
}
/// Row [P | P'] with P^2 + PP' + (aX + c)P'^2 = scale * prod (X + t); None if a root of the wrong side has odd
/// multiplicity.
pub fn norm_hint<F: Fld>(s: &[F], scale: F, a: F, c: F, k: usize) -> Option<Vec<F>> {
    let (good, mut bad): (Vec<F>, Vec<F>) = s.iter().partition(|t| !(a * **t + c).tr());
    bad.sort_by_key(|x| x.to_w());
    if bad.len() % 2 == 1 || bad.chunks(2).any(|p| p[0] != p[1]) {
        return None;
    }
    let mut b: Vec<[F; 3]> = bad.chunks(2).map(|p| [p[0], F::ONE, F::ZERO]).collect();
    let u: Vec<F> = good.iter().map(|t| (a * *t + c).as_root()).collect();
    b.extend(
        u.chunks(2)
            .map(|p| if p.len() == 2 { [p[0] * p[1] + c, a, p[0] + p[1] + F::ONE] } else { [p[0], F::ZERO, F::ONE] }),
    );
    let n = (s.len() / 2 + 1).next_power_of_two();
    assert!(2 * n <= k);
    b.resize(n, [F::ONE, F::ZERO, F::ZERO]);
    let m = n.ilog2() as usize;
    let col = |i: usize| b.iter().map(|x| x[i]).collect::<Vec<F>>();
    let (mut p, mut lc, mut q) = (col(0), col(1), col(2));
    for j in 0..m {
        let (w, po, qo) = (n >> j, extend(&p, j, Some(&lc)), extend(&q, j, None));
        let h = w / 2;
        let (mut p2, mut q2) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for (x, (r, t)) in p.chunks(w).chain(po.chunks(w)).zip(q.chunks(w).chain(qo.chunks(w))).enumerate() {
            let z = a.mulk(F::omega(x as u64)) + c;
            for i in 0..h {
                let (pp, qq) = (r[i] * r[i + h], t[i] * t[i + h]);
                p2.push(pp + z * qq);
                q2.push((r[i] + t[i]) * (r[i + h] + t[i + h]) + pp);
            }
        }
        p = p2;
        q = q2;
        lc = (0..h).map(|i| lc[i] * lc[i + h]).collect();
    }
    intt(&mut p, m, 0);
    intt(&mut q, m, 0);
    let f = (scale * a.pow(good.len() as u64).inv()).sqrt();
    p.resize(k / 2, F::ZERO);
    q.resize(k / 2, F::ZERO);
    p.extend(q);
    Some(p.into_iter().map(|x| x * f).collect())
}
/// The polynomial of degree < k with the values of f on the first k domain points.
pub fn interp<F: Fld>(k: usize, f: impl Fn(u64) -> F) -> Vec<F> {
    let mut v: Vec<F> = (0..k as u64).map(f).collect();
    intt(&mut v, k.ilog2() as usize, 0);
    v
}
/// Lagrange interpolation through distinct points (quadratic; toy sizes).
pub fn lagrange<F: Fld>(xs: &[F], ys: &[F], k: usize) -> Vec<F> {
    let mut d: Vec<F> =
        (0..xs.len()).map(|i| (0..xs.len()).filter(|&j| j != i).fold(F::ONE, |p, j| p * (xs[i] + xs[j]))).collect();
    batch_inv(&mut d);
    interp(k, |x| {
        let x = F::dom(x);
        let (mut s, mut p) = (F::ZERO, F::ONE);
        for i in 0..xs.len() {
            s = s * (x + xs[i]) + p * d[i] * ys[i];
            p = p * (x + xs[i]);
        }
        s
    })
}
pub fn deg<F: Fld>(f: &[F]) -> Option<usize> {
    f.iter().rposition(|x| *x != F::ZERO)
}
