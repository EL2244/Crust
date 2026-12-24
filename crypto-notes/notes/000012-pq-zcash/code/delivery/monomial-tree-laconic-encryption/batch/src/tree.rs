// The monomial tree: interpolation, random rounding, node tests, digests and witnesses. Ring vectors are kept as
// residues.
use crate::ring::*;
pub const N: usize = 9;
pub type V = Vec<P>;
pub type C = (f64, f64);
pub type Z = Vec<[i64; D]>;
pub fn nt(r: &Rq, mut v: V) -> V {
    for x in v.iter_mut() {
        r.ntt(x)
    }
    v
}
pub fn it(r: &Rq, mut v: V) -> V {
    for x in v.iter_mut() {
        r.intt(x)
    }
    v
}
pub fn mv(r: &Rq, a: &[V], x: &[P]) -> V {
    a.iter().map(|w| r.dot(w, x)).collect()
}
pub fn tr(a: &[V]) -> Vec<V> {
    (0..a[0].len()).map(|j| a.iter().map(|x| x[j]).collect()).collect()
}
pub fn below(x: &mut Xof, m: u64) -> u64 {
    let k = m.next_power_of_two() - 1;
    loop {
        let v = x.u64() & k;
        if v < m {
            return v;
        }
    }
}
pub fn fft(a: &mut [C], tb: &[C]) {
    let n = a.len();
    let s = usize::BITS - n.trailing_zeros();
    for i in 0..n {
        let j = i.reverse_bits() >> s;
        if i < j {
            a.swap(i, j)
        }
    }
    let mut l = 1;
    while l < n {
        let st = 256 / l;
        for b in (0..n).step_by(2 * l) {
            for j in 0..l {
                let w = tb[j * st];
                let y = a[b + j + l];
                let t = (y.0 * w.0 - y.1 * w.1, y.0 * w.1 + y.1 * w.0);
                let x = a[b + j];
                a[b + j] = (x.0 + t.0, x.1 + t.1);
                a[b + j + l] = (x.0 - t.0, x.1 - t.1)
            }
        }
        l <<= 1
    }
}
// max over the 512 points of the two squared norms of sum_i mu^i h_i
pub fn norms(h: &[Vec<[i64; D]>], tb: &[C]) -> (f64, f64) {
    let mut acc = vec![[0f64; 128]; 512];
    let mut e = vec![[(0f64, 0f64); 512]; 128];
    for c in 0..N {
        for x in e.iter_mut() {
            *x = [(0.0, 0.0); 512]
        }
        for (i, hi) in h.iter().enumerate() {
            let mut b = [(0f64, 0f64); 256];
            for j in 0..D {
                let v = hi[c][j] as f64;
                b[j] = (v * tb[j].0, v * tb[j].1)
            }
            fft(&mut b, tb);
            for k in 0..128 {
                e[k][i] = b[k]
            }
        }
        for k in 0..128 {
            fft(&mut e[k], tb);
            for a in 0..512 {
                let y = e[k][a * (2 * k + 1) % 512];
                acc[a][k] += y.0 * y.0 + y.1 * y.1
            }
        }
    }
    let (mut o, mut s) = (0f64, 0f64);
    for a in acc.iter_mut() {
        a.sort_by(|x, y| y.partial_cmp(x).unwrap());
        o = o.max(a[0]);
        s = s.max(a[..14].iter().sum::<f64>() / 14.0)
    }
    (o, s)
}
// squared embedding norms of one vector, and from them the two squared norms
pub fn embed(w: &[[i64; D]], tb: &[C], acc: &mut [f64; 128]) {
    for p in w {
        let mut b = [(0f64, 0f64); 256];
        for j in 0..D {
            let v = p[j] as f64;
            b[j] = (v * tb[j].0, v * tb[j].1)
        }
        fft(&mut b, tb);
        for k in 0..128 {
            acc[k] += b[k].0 * b[k].0 + b[k].1 * b[k].1
        }
    }
}
pub fn norm2(w: &[[i64; D]], tb: &[C]) -> (f64, f64) {
    let mut a = [0f64; 128];
    embed(w, tb, &mut a);
    a.sort_by(|x, y| y.partial_cmp(x).unwrap());
    (a[0], a[..14].iter().sum::<f64>() / 14.0)
}
// triangle inequality over the parts: upper bounds on both squared norms at every monomial
fn norms_sum(h: &[Z], tb: &[C]) -> (f64, f64) {
    let (mut a, mut b) = (0.0, 0.0);
    for x in h {
        let n = norm2(x, tb);
        a += n.0.sqrt();
        b += n.1.sqrt()
    }
    (a * a * (1.0 + 1e-9), b * b * (1.0 + 1e-9))
}
// interpolation by transforms, for many points
fn interp_dense(r: &Rq, kids: &[(usize, V)], y0: &V) -> Vec<V> {
    let d = kids.len();
    let full = d == 512;
    let mut a = vec![vec![[0u64; D]; N]; if full { 512 } else { d + 1 }];
    let g = 3u64;
    let mut gp = vec![1u64; 512];
    for i in 1..512 {
        gp[i] = r.mul(gp[i - 1], g)
    }
    let gi = r.inv(g);
    let mut gq = vec![r.i512; 512];
    for i in 1..512 {
        gq[i] = r.mul(gq[i - 1], gi)
    }
    for k in 0..D {
        let e: Vec<usize> = kids.iter().map(|u| u.0 * r.ex[k] % 512).collect();
        if full {
            for c in 0..N {
                let mut b = [0u64; 512];
                for (j, u) in kids.iter().enumerate() {
                    b[e[j]] = u.1[c][k]
                }
                r.dft(&mut b, true);
                for j in 0..512 {
                    a[j][c][k] = r.mul(b[j], r.i512)
                }
            }
            continue;
        }
        for c in 0..N {
            a[0][c][k] = y0[c][k]
        }
        if d == 0 {
            continue;
        }
        if d == 1 {
            for c in 0..N {
                a[1][c][k] = r.mul(r.sub(kids[0].1[c][k], y0[c][k]), r.pw[(512 - e[0]) % 512])
            }
            continue;
        }
        let mut has = [false; 512];
        for x in &e {
            has[*x] = true
        }
        let mut z = [0u64; 512];
        z[0] = 1;
        let mut dg = 0;
        for j in 0..512 {
            if !has[j] {
                dg += 1;
                for i in (0..=dg).rev() {
                    let lo = if i > 0 { z[i - 1] } else { 0 };
                    z[i] = r.sub(lo, r.mul(z[i], r.pw[j]))
                }
            }
        }
        let mut zv = z;
        r.dft(&mut zv, false);
        let mut zc = z;
        for i in 0..512 {
            zc[i] = r.mul(zc[i], gp[i])
        }
        r.dft(&mut zc, false);
        let mut pre = [1u64; 513];
        for i in 0..512 {
            pre[i + 1] = r.mul(pre[i], zc[i])
        }
        let mut iv = r.inv(pre[512]);
        for i in (0..512).rev() {
            let t = r.mul(iv, pre[i]);
            iv = r.mul(iv, zc[i]);
            zc[i] = r.mul(t, r.i512)
        }
        let w: Vec<u64> = e.iter().map(|x| r.mul(zv[*x], r.pw[(512 - x) % 512])).collect();
        for c in 0..N {
            let mut b = [0u64; 512];
            for (j, u) in kids.iter().enumerate() {
                b[e[j]] = r.mul(r.sub(u.1[c][k], y0[c][k]), w[j])
            }
            r.dft(&mut b, true);
            for i in 0..512 {
                b[i] = r.mul(b[i], gp[i])
            }
            r.dft(&mut b, false);
            for i in 0..512 {
                b[i] = r.mul(b[i], zc[i])
            }
            r.dft(&mut b, true);
            for i in 0..d {
                a[i + 1][c][k] = r.mul(b[i], gq[i])
            }
        }
    }
    a
}
// interpolation by divided differences, for few points; dv[i] = 1/(psi^i - 1)
fn interp_sparse(r: &Rq, dv: &[u64], kids: &[(usize, V)], y0: &V) -> Vec<V> {
    let d = kids.len();
    let mut a = vec![vec![[0u64; D]; N]; d + 1];
    a[0] = y0.clone();
    let mut t = vec![[0u64; N]; d];
    for k in 0..D {
        let e: Vec<usize> = kids.iter().map(|u| u.0 * r.ex[k] % 512).collect();
        for i in 0..d {
            let w = r.pw[(512 - e[i]) % 512];
            for c in 0..N {
                t[i][c] = r.mul(r.sub(kids[i].1[c][k], y0[c][k]), w)
            }
        }
        for s in 1..d {
            for i in (s..d).rev() {
                let w = r.mul(dv[(512 + e[i] - e[i - s]) % 512], r.pw[(512 - e[i - s]) % 512]);
                for c in 0..N {
                    t[i][c] = r.mul(r.sub(t[i][c], t[i - 1][c]), w)
                }
            }
        }
        for s in (0..d.saturating_sub(1)).rev() {
            let x = r.pw[e[s]];
            for i in s..d - 1 {
                for c in 0..N {
                    t[i][c] = r.sub(t[i][c], r.mul(x, t[i + 1][c]))
                }
            }
        }
        for i in 0..d {
            for c in 0..N {
                a[i + 1][c][k] = t[i][c]
            }
        }
    }
    a
}
pub fn ser(k: &[(usize, V)]) -> Vec<u8> {
    let mut o = vec![];
    for (a, y) in k {
        o.extend((*a as u16).to_le_bytes());
        for x in y.iter().flatten() {
            o.extend(&x.to_le_bytes()[..6])
        }
    }
    o
}
fn horner(r: &Rq, h: &[Vec<[i64; D]>], u: usize, off: usize) -> V {
    let mut o = vec![[0i64; D]; N];
    for (i, x) in h.iter().enumerate() {
        let s = u * (i + off) % 512;
        for c in 0..N {
            for j in 0..D {
                let t = (j + s) % 512;
                if t < D { o[c][t] += x[c][j] } else { o[c][t - D] -= x[c][j] }
            }
        }
    }
    nt(
        r,
        o.iter()
            .map(|a| {
                let mut p = [0; D];
                for j in 0..D {
                    p[j] = r.lift(a[j])
                }
                p
            })
            .collect(),
    )
}
pub fn rd(x: &mut Xof, w: i64, b: u64) -> (i64, i64) {
    let h = w.div_euclid(b as i64) + ((below(x, b) as i64) < w.rem_euclid(b as i64)) as i64;
    (h, w - h * b as i64)
}
pub fn split(r: &Rq, x: &mut Xof, w: u64, b: u64) -> (i64, i64) {
    let v = w as i64 - if below(x, r.q) < w { r.q as i64 } else { 0 };
    rd(x, v, b)
}
pub fn lift(r: &Rq, w: &[[i64; D]]) -> V {
    nt(
        r,
        w.iter()
            .map(|a| {
                let mut p = [0; D];
                for j in 0..D {
                    p[j] = r.lift(a[j])
                }
                p
            })
            .collect(),
    )
}
pub fn centre(r: &Rq, w: &[P]) -> Z {
    it(r, w.to_vec())
        .iter()
        .map(|a| {
            let mut p = [0; D];
            for j in 0..D {
                p[j] = r.cen(a[j])
            }
            p
        })
        .collect()
}
// rows . s - b X^u s
pub fn blk(r: &Rq, rows: &[V], b: u64, s: &V, u: usize) -> V {
    let mut c = mv(r, rows, s);
    for k in 0..D {
        let m = r.mul(b, r.pw[u * r.ex[k] % 512]);
        for i in 0..N {
            c[i][k] = r.sub(c[i][k], r.mul(m, s[i][k]))
        }
    }
    c
}
#[derive(Clone, Copy, PartialEq)]
pub enum Tests {
    Off,
    Full,
    Shortcut,
}
pub struct Level {
    pub mat: Vec<V>,
    pub cols: Vec<V>,
    pub b: u64,
    pub cap: usize,
    pub pv: f64,
    pub pl: f64,
}
#[derive(Default)]
pub struct Stats {
    pub nodes: usize,
    pub visited: usize,
    pub retries: usize,
    pub top: [f64; 2],
}
pub struct Tree<'a> {
    pub r: &'a Rq,
    pub pid: Vec<u8>,
    pub lv: Vec<Level>,
    pub uo: f64,
    pub us: f64,
    pub tb: Vec<C>,
    pub dv: Vec<u64>,
}
impl<'a> Tree<'a> {
    // value of the node and, at point u, the pair (v, lambda)
    pub fn node(
        &self,
        ctx: u32,
        pre: &[u16],
        kids: &[(usize, V)],
        u: Option<usize>,
        mode: Tests,
        st: &mut Stats,
    ) -> Option<(V, Option<(V, V)>)> {
        let (r, l) = (self.r, &self.lv[pre.len()]);
        assert!(kids.len().min(511) <= l.cap);
        st.nodes += 1;
        let (s, cx) = (ser(kids), ctx.to_le_bytes());
        let pb: Vec<u8> = pre.iter().flat_map(|a| a.to_le_bytes()).collect();
        let y0 = Xof::new("dummy", &[&self.pid, &cx, &pb, &s]).unif(r, N);
        let a = if kids.len() <= 128 { interp_sparse(r, &self.dv, kids, &y0) } else { interp_dense(r, kids, &y0) };
        for salt in 1u16..=512 {
            let mut x = Xof::new("coin", &[&self.pid, &cx, &pb, &s, &salt.to_le_bytes()]);
            let mut w = a[a.len() - 1].clone();
            let (mut hi, mut lo) = (vec![], vec![]);
            for i in (0..a.len() - 1).rev() {
                let wc = it(r, w);
                let (mut h, mut o) = (vec![[0i64; D]; N], vec![[0i64; D]; N]);
                for c in 0..N {
                    for j in 0..D {
                        (h[c][j], o[c][j]) = split(r, &mut x, wc[c][j], l.b)
                    }
                }
                w = mv(r, &l.mat, &lift(r, &h));
                for c in 0..N {
                    r.padd(&mut w[c], &a[i][c])
                }
                hi.push(h);
                lo.push(o)
            }
            hi.reverse();
            lo.reverse();
            let (mut ok, mut seen) = (true, false);
            for (h, p) in [(&hi, l.pv), (&lo, l.pl)] {
                let pass = |n: (f64, f64)| n.0 <= self.uo * p && n.1 <= self.us * p;
                if mode == Tests::Off || mode == Tests::Shortcut && h.len() <= 64 && pass(norms_sum(h, &self.tb)) {
                    continue;
                }
                let n = norms(h, &self.tb);
                seen = true;
                st.top = [st.top[0].max(n.0 / p), st.top[1].max(n.1 / p)];
                ok &= pass(n)
            }
            st.visited += seen as usize;
            if ok {
                return Some((w, u.map(|u| (horner(r, &hi, u, 0), horner(r, &lo, u, 1)))));
            }
            st.retries += 1
        }
        None
    }
    // value of the subtree at prefix pre over sorted indices; path collects (v, lambda) along the index want
    pub fn walk(
        &self,
        ctx: u32,
        pre: &mut Vec<u16>,
        idx: &[(Vec<u16>, [u8; 32])],
        leaf: &dyn Fn(&[u16], &[u8; 32]) -> V,
        want: Option<&[u16]>,
        path: &mut Vec<(V, V)>,
        mode: Tests,
        st: &mut Stats,
    ) -> Option<V> {
        let j = pre.len();
        let mut kids = vec![];
        for g in idx.chunk_by(|a, b| a.0[j] == b.0[j]) {
            let a = g[0].0[j];
            let y = if j + 1 == self.lv.len() {
                leaf(&g[0].0, &g[0].1)
            } else {
                pre.push(a);
                let y = self.walk(ctx, pre, g, leaf, want.filter(|w| w[j] == a), path, mode, st);
                pre.pop();
                y?
            };
            kids.push((a as usize, y))
        }
        let (y, w) = self.node(ctx, pre, &kids, want.map(|w| w[j] as usize), mode, st)?;
        if let Some(w) = w {
            path[j] = w
        }
        Some(y)
    }
}
