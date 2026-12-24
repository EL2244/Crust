//! The verifier V of Sections B.4 and B.5.
use crate::class::*;
use crate::hash::*;
use crate::large::*;
use crate::lead::{powers, weights, Point};
use crate::small::*;

pub fn proof_len(c: &Class) -> usize {
    let (t, lf) = (LEVELS[0].0, (2 * (c.m + 192)) << c.kappa());
    32 * (c.k + 2)
        + 24
        + c.slots() / 4
        + 24 * (2 * c.m + 11)
        + 24
        + 72 * c.b
        + 96
        + 72 * 14
        + 96
        + 3 * 64
        + 108 * 24
        + 8
        + 19 * 48
        + t * (c.k * (lf + 32) + 2 * (c.m + 32))
        + t * c.k * 64 * height(8)
        + LEVELS.iter().enumerate().map(|(j, l)| l.0 * (64 * height(l.1) + if j > 0 { 384 } else { 0 })).sum::<usize>()
}
struct Reader<'a> {
    p: &'a [u8],
    t: Transcript,
}
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> &'a [u8] {
        let (a, b) = self.p.split_at(n);
        self.p = b;
        a
    }
    fn recv(&mut self, n: usize, k: usize) -> (&'a [u8], Vec<F>) {
        let m = self.take(n);
        (m, self.t.draw(m, k))
    }
    /// A sumcheck round of degree d, after a prefix of pre elements. start gives the claim, from the prefix.
    fn round(&mut self, pre: usize, d: usize, claim: &mut F, start: impl FnOnce(&[F], &mut F)) -> F {
        let (m, x) = self.recv(24 * (pre + d), 1);
        let (m, x) = (read_fs(m), x[0]);
        start(&m[..pre], claim);
        let (p0, p2, p3) = (m[pre], m[pre + 1], if d == 3 { m[pre + 2] } else { F::ZERO });
        *claim = p0 + x * (*claim + p2 + p3 + x * (p2 + x * p3));
        x
    }
}
fn need(b: bool) -> Option<()> {
    b.then_some(())
}
fn set(b: &[u8]) -> Vec<bool> {
    (0..8 * b.len()).map(|i| b[i / 8] >> (i % 8) & 1 == 1).collect()
}
fn ip(a: &[F], b: &[F]) -> F {
    a.iter().zip(b).fold(F::ZERO, |s, (x, y)| s + *x * *y)
}

/// Returns the accepted set S, as one flag for each slot.
pub fn verify(c: &Class, xs: &[Vec<u8>], proof: &[u8]) -> Option<Vec<bool>> {
    let (m, n, b, kappa, k) = (c.m, c.slots(), c.b, c.kappa(), c.k);
    need(proof.len() == proof_len(c) && xs.len() == n - 1 && xs.iter().all(|x| x.len() == c.statement))?;
    let mut r = Reader { p: proof, t: Transcript::new(c.number) };
    let (id, head) = (r.take(32), r.take(32 * k + 24));
    let ch = r.t.draw(&[id, &xs.concat(), head].concat(), 11);
    let tau = &ch[..10];
    let (theta, y0, yw) = c.compress_glue(ch[10]);
    let (m2, xi1) = r.recv(32 + n / 8, b);
    let s1 = set(&m2[32..]);
    need(!s1[0])?;
    let g1 = weights(&xi1, &s1);
    let (m3, x) = r.recv(24 * (2 * m + 11), 1);
    let x = x[0];
    need(full_degree(x))?;
    let mut t = read_fs(m3);
    t.insert(
        m - 1,
        (1..n).filter(|&s| s1[s]).fold(read_f(&head[32 * k..]), |a, s| a + g1[s] * right_side(y0, &yw, &xs[s - 1])),
    );
    let (m4, ch) = r.recv(n / 8, b + 1);
    let s = set(m4);
    need((0..n).all(|i| s1[i] || !s[i]))?;
    let (g0, nu) = (weights(&ch[..b], &s), ch[b]);
    let (mut claim, mut eps, mut l, mut ok) = (F::ZERO, F::ZERO, vec![], true);
    let rho: Vec<F> = (0..b)
        .map(|i| {
            r.round((i == 0) as usize, 3, &mut claim, |p, cl| {
                if i == 0 {
                    eps = p[0];
                    *cl = eps + nu * eval(&t, x)
                }
            })
        })
        .collect();
    let er = eq_table(&rho, F::ONE);
    let sg: Vec<F> = (0..14)
        .map(|i| {
            r.round(if i == 0 { 4 } else { 0 }, 3, &mut claim, |p, cl| {
                if i == 0 {
                    ok = *cl == ip(&g0, &er) * (p[0] + p[1]) + nu * (ip(&g1, &er) * p[2] + er[0] * p[3]);
                    *cl = p[0];
                    l = p.to_vec()
                }
            })
        })
        .collect();
    let (ab, al) = r.recv(48, 1);
    let (ab, psi) = (read_fs(ab), psi(tau));
    need(ok && claim == ip(&psi, &eq_table(&sg, F::ONE)) * ab[0] * ab[1])?;
    let lambda = plane_weights(m, x);
    let pt = Point::new(c, &theta, &lambda, x);
    let (m0, mm) = pt.merge(&psi, &sg, al[0]);
    claim = m0 + ip(&powers(al[0], 6)[1..], &[ab[0], ab[1], l[1], l[2], l[3]]);
    let (cr, ch) = r.recv(48, 2);
    let (cr, eta, vt) = (read_fs(cr), ch[0], ch[1]);
    claim += eta * cr[0] + vt * cr[1] + eta * vt * eps;
    let (mut pts, mut added, mut root): (Vec<F>, Vec<(Query, Option<F>)>, &[u8]) = (vec![], vec![], &m2[..32]);
    for j in 1..=4 {
        let (mut next, mut zeta) = (root, None);
        if j < 4 {
            let (rt, z) = r.recv(32, 1);
            (next, zeta) = (rt, Some(z[0]));
        }
        let msg = r.take(if j < 4 { 32 } else { 108 * 24 + 8 });
        let q = r.t.query(msg, j - 1);
        need(q.ok)?;
        let (nq, d) = (q.xs.len(), LEVELS[j - 1].1);
        let dl = powers(q.delta, 2 + nq * if j == 1 { 16 } else { 1 });
        if j < 4 {
            claim += dl[1] * read_f(msg);
        }
        let vals = if j == 1 {
            let (lf, lq, pl) = ((2 * (m + 192)) << kappa, 2 * (m + 32), 64 * height(8));
            let mut sum = vec![0u8; nq * lf];
            for i in 0..k {
                let o = r.take(nq * (lf + 32 + pl));
                need(
                    bytes(&opened_root(c.number, i as u64, 8, &q.xs, lf / 64, true, o)) == &head[32 * i..32 * i + 32],
                )?;
                for (s, o) in sum.chunks_mut(lf).zip(o.chunks(lf + 32 + pl)) {
                    xor_into(s, &o[..lf]);
                }
            }
            let o = r.take(nq * (lq + pl));
            need(bytes(&opened_root(c.number, QUOTIENTS, 8, &q.xs, lq / 64, false, o)) == root)?;
            // one byte for eight rows, one column of bytes for each pair (position, u)
            let (st, rows) = ((16 * nq).next_multiple_of(64), (lf + lq) / 16);
            let mut by = vec![0u8; rows * st];
            for (p, (a, b)) in sum.chunks(lf).zip(o.chunks(lq + pl)).enumerate() {
                for (i, blk) in a.chunks(64).chain(b[..lq].chunks(64)).enumerate() {
                    let y: [[u8; 8]; 8] = unsafe { std::mem::transmute(flip8(ld(blk.as_ptr()))) };
                    for (g, y) in y.iter().enumerate() {
                        let (row, h) =
                            if 64 * (i + 1) < lf + lq { (i / 2 * 8 + g, i % 2) } else { (i / 2 * 8 + g % 4, g / 4) };
                        by[row * st + 16 * p + 8 * h..][..8].copy_from_slice(y);
                    }
                }
            }
            let mut wt: Vec<F> =
                eq_table(&rho[..kappa], F::ONE).iter().flat_map(|e| lambda.iter().map(move |l| *l * *e)).collect();
            wt.extend(helper_weights(m, x).iter().map(|l| *l * eta));
            let map = BitMap::new(&wt);
            (0..st)
                .step_by(64)
                .flat_map(|i| elements(&unsafe { map.elements(by.as_ptr().add(i), st) }))
                .collect::<Vec<F>>()
        } else {
            let len = 384 + 64 * height(d);
            let o = r.take(nq * len);
            need(bytes(&opened_root(c.number, QUOTIENTS + j as u64 - 1, d, &q.xs, 6, false, o)) == root)?;
            let e = blocks(&eq_table(&pts[pts.len() - 4..], F::ONE));
            o.chunks(len)
                .map(|o| {
                    let mut s = [Z3; 2];
                    bytes_mut(&mut s).copy_from_slice(&o[..384]);
                    dot(&s, &e)
                })
                .collect()
        };
        claim += ip(&dl[2..], &vals);
        for _ in 0..if j < 4 { 4 } else { 7 } {
            pts.push(r.round(0, 2, &mut claim, |_, _| ()));
        }
        if j == 4 {
            let last = ip(&read_fs(&msg[..108 * 24]), &eq_table(&pts[12..], F::ONE));
            added.push((q, None));
            need(pts.iter().all(|p| !p.is_zero()))?;
            // the folded weight vector at the last point
            let (lo, hi, eh) =
                (eq_table(&pts[..10], F::ONE), eq_table(&pts[10..], F::ONE), eq_table(&rho[kappa..], F::ONE));
            let mut om = mm.chunks(1024).enumerate().fold(F::ZERO, |s, (i, v)| {
                s + ip(v, &lo) * (0..32).fold(F::ZERO, |s, h| s + eh[h] * hi[4 + 13 * h + i])
            });
            om += vt
                * ip(&g0, &eq_table(&pts[8..], F::ONE))
                * ip(&pad_weights(pt.z, F::ZERO)[..192], &eq_table(&pts[..8], F::ONE));
            for (i, (q, zeta)) in added.iter().enumerate() {
                let p = &pts[4 * i..];
                let dl = powers(q.delta, 2 + q.xs.len() * if i == 0 { 16 } else { 1 });
                if let Some(z) = zeta {
                    om += dl[1] * ten_at(&s_all(*z, p.len()), p);
                }
                if i == 0 {
                    om += bit_weights_at(&q.xs, &dl[2..], p)
                } else {
                    for (x, e) in q.xs.iter().zip(&dl[2..]) {
                        om += *e * ten_at(&(0..p.len()).map(|i| F::k(omega((x >> i) as u64))).collect::<Vec<_>>(), p);
                    }
                }
            }
            return (last * om == claim).then_some(s);
        }
        added.push((q, zeta));
        root = next;
    }
    None
}
/// The extension at p of the sum of dl[16 o + u] wt_{xs[o], u}, from [y]_u = sum over t of (theta_u y)^(2^t)
fn bit_weights_at(xs: &[usize], dl: &[F], p: &[F]) -> F {
    let t = tables();
    let sq = |a: u64| prover::field::kmul(a, a);
    let (mut beta, mut theta, e) = (t.beta, t.theta.map(embed), eq_table(&p[..4], F::ONE));
    let mut s: Vec<[u64; 15]> = xs.iter().map(|x| std::array::from_fn(|i| omega((x >> i) as u64))).collect();
    let mut sum = F::ZERO;
    for _ in 0..16 {
        let mut a = F::ZERO;
        for (s, d) in s.iter_mut().zip(dl.chunks(16)) {
            let c = d.iter().zip(theta).fold(F::ZERO, |c, (d, h)| c + d.mulk(h));
            a += s.iter().zip(&p[4..]).fold(c, |c, (s, r)| c * (F::ONE + *r + r.mulk(*s)));
            *s = s.map(sq);
        }
        sum += a * e.iter().zip(beta).fold(F::ZERO, |c, (e, b)| c + e.mulk(b));
        beta = beta.map(sq);
        theta = theta.map(sq);
    }
    sum
}
