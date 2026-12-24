//! Prover of the ten-message leaf argument.
use crate::block::*;
use crate::circuit::*;
use crate::field::*;
use crate::oracle::*;
use crate::hash::*;
use crate::leaf::*;
use crate::pcs::*;
use crate::prove::*;
use crate::verify::*;
use rayon::prelude::*;
use std::time::Instant;
/// values on H_k -> values on H'_k, in place
pub fn ext(v: &mut [F]) {
    let n = v.len();
    let k = n.trailing_zeros() as usize;
    for m in 0..k {
        let h = 1 << m;
        for s in (0..n).step_by(2 * h) {
            let t = omega_fast((s >> m) as u64);
            for i in s..s + h {
                let a = v[i];
                v[i + h] += a;
                if t != 0 {
                    v[i] = a + v[i + h].mulk(t);
                }
            }
        }
    }
    for m in (0..k).rev() {
        let h = 1 << m;
        for s in (0..n).step_by(2 * h) {
            let t = omega_fast(((s + n) >> m) as u64);
            for i in s..s + h {
                let a = v[i] + v[i + h].mulk(t);
                v[i] = a;
                v[i + h] += a;
            }
        }
    }
}
fn prods(a: &mut [F], b: &mut [F], s: &mut [Wide]) {
    let n = a.len();
    for i in 0..n {
        s[i].acc(a[i].wide(&b[i]));
    }
    ext(a);
    ext(b);
    for i in 0..n {
        s[n + i].acc(a[i].wide(&b[i]));
    }
}
fn fin(s: &[Wide], c: &[F]) -> Vec<F> {
    let mut e = c.to_vec();
    ext(&mut e);
    s.iter().zip(c.iter().chain(&e)).map(|(w, c)| w.red() + *c).collect()
}
fn red(s: &[Wide]) -> Vec<F> {
    s.iter().map(|w| w.red()).collect()
}
fn dot3(v: &[T3], w: &[F]) -> T3 {
    let mut s = [Wide::zero(); 3];
    for (x, y) in v.iter().zip(w) {
        for k in 0..3 {
            s[k].acc(x[k].wide(y));
        }
    }
    s.map(|w| w.red())
}
fn twist(v: &[F], base: &[u64; 64], n: usize) -> Vec<Vec<F>> {
    (0..64usize)
        .into_par_iter()
        .map(|t| {
            let b = base.map(|mut x| {
                for _ in 0..t {
                    x = kmul(x, x);
                }
                x
            });
            (0..n)
                .map(|j| {
                    let mut s = Wide::zero();
                    for u in 0..64 {
                        s.acc(v[u * 256 + j].widek(b[u]));
                    }
                    lm3(&st().inv63, &s.red()).frob(63 - t)
                })
                .collect()
        })
        .collect()
}
struct Tx<'a> {
    c: Cx,
    tr: Tr,
    p: Vec<u64>,
    g: G,
    s: Stub,
    co: Co,
    i: usize,
    sh: &'a Shape,
    pa: &'a Par,
    tg: f64,
}
impl<'a> Tx<'a> {
    fn done(&mut self) {
        let d: Dg = std::array::from_fn(|i| self.tr.st[i].v());
        let t = Instant::now();
        let n = self.g.grind(&d, self.pa.g[self.i]);
        self.tg += t.elapsed().as_secs_f64();
        assert!(self.g.query(&d, n, self.pa.g[self.i]));
        self.s.d[self.i] = d;
        self.s.n[self.i] = n;
        self.co.step(self.sh, self.i, &mut self.g);
        self.i += 1;
    }
    fn send(&mut self, e: &[F]) {
        let w: Vec<u64> = e.iter().flat_map(|x| x.0).collect();
        self.tr.fresh(&mut self.c, &w);
        self.p.extend(w);
        self.done();
    }
}
/// cheat (negative tests): 0 honest; k = 1 to 3 edits one message entry for each of the first k linear checks; 4 and 5
/// also edit the last folded row or the hint; adding 100 flips a trace bit first
pub fn prove_leaf(ci: &Circuit, pa: &Par, mut wit: Witness, seed: &Dg, cheat: usize, log: bool) -> (Stub, Vec<u64>) {
    let sh = &ci.sh;
    let (nb, ln, st0, zb, m0, m1, k1) = (sh.nb, sh.lanes, sh.stride(), sh.zb(), sh.m(0), sh.m(1), sh.lv[1].k);
    let (m, nbl) = (sh.rows + 3, 1usize << nb);
    let s2 = (4 * m + 7) & !7;
    assert!(
        sh.k0() == 6
            && sh.zk
            && zb == 2 << N2
            && sh.lv[0].t <= 64
            && sh.rows >= 48
            && m <= 64
            && m1 >= 8
            && wit.ab.len().max(ci.m[3].ptr.len()) <= 3 * ln * (nbl - zb)
    );
    let mut t0 = Instant::now();
    let mut lap = |s: &str| {
        if log {
            eprint!("{} {:.1} | ", s, t0.elapsed().as_secs_f64() * 1e3);
        }
        t0 = Instant::now();
    };
    let sk = skip();
    let n8 = nbl / 8;
    let mut ab = vec![0u64; n8 * 2 * RW * 8];
    wit.w.par_chunks_mut(8 * st0).zip(ab.par_chunks_mut(2 * RW * 8)).enumerate().for_each(|(g, (w, o))| {
        let (mut a, mut b) = ([0; RW], [0; RW]);
        for l in 0..8 {
            if 8 * g + l >= zb {
                trace(&mut w[l * st0..(l + 1) * st0], &mut a, &mut b);
                for j in 0..RW {
                    o[8 * j + l] = a[j];
                    o[8 * (RW + j) + l] = b[j];
                }
            }
        }
    });
    if cheat >= 100 {
        wit.w[(zb + 5) * st0 + 17] ^= 4;
    }
    let cheat = cheat % 100;
    let mut w = vec![0u64; s2 * nbl];
    let (rz, rg) = (prg(seed, 0, zb * s2), prg(seed, 1, 12 * nbl + 2));
    for b in 0..nbl {
        let o = &mut w[b * s2..];
        if b < zb {
            o[..4 * m].copy_from_slice(&rz[b * s2..b * s2 + 4 * m]);
        } else {
            o[..sh.words()].copy_from_slice(&wit.w[b * st0..b * st0 + sh.words()]);
            o[sh.words()..4 * m].copy_from_slice(&rg[12 * b..12 * b + 12]);
        }
    }
    let at = |p: usize, r: usize| (p >> 2) * s2 + 4 * r + (p & 3);
    let np: usize = lens(sh).iter().sum();
    assert!(PAD0 + (np + 192 + 2 * ln + 15) / 16 <= 4 * zb);
    let sx = [0, m - 3, 63];
    let wp: Vec<[u64; 3]> = (0..64).map(|r| sx.map(|s| (0..s).fold(1, |a, _| kmul(a, omega(r))))).collect();
    for i in 0..3 {
        let mut s = 0;
        for k in 0..3 {
            for r in 0..m {
                s ^= kmul(wp[r][k], w[at(PADCOL + 3 * k + i, r)]);
            }
        }
        w[at(PADCOL + i, 0)] ^= s;
    }
    let mut pad: Vec<F> =
        (0..np + 192 + 2 * ln).map(|n| F(std::array::from_fn(|i| w[at(PAD0 + n / 16, 3 * (n % 16) + i)]))).collect();
    let hor = |y: &[F]| y[..63].iter().rev().fold(y[63], |a, x| a.sq() + *x);
    let e = hor(&pad[np + 128..]);
    pad[np + 128] += e;
    let n = np + 128;
    for i in 0..3 {
        w[at(PAD0 + n / 16, 3 * (n % 16) + i)] = pad[n].0[i];
    }
    let mut msg = vec![0u64; (m << m0) + 8];
    msg[..m << m0].par_chunks_mut(m).with_min_len(256).enumerate().for_each(|(p, o)| {
        for r in 0..m {
            o[r] = w[at(p, r)];
        }
    });
    lap("trace");
    let cm0 = commit(&msg, f0(sh), m0, sh.lv[0].d, sh.lv[0].t, seed);
    lap("commit0");
    let c = Cx::native();
    let salt = [rg[12 * nbl], rg[12 * nbl + 1]];
    let mut tx = Tx {
        tr: Tr::new(c.cd(&cm0.root), T_TR),
        c,
        p: vec![],
        g: start(&ci.vk, pa, &xdig(&wit.x), &salt),
        s: Stub { salt, d: [[0; 4]; R], n: [0; R] },
        co: Co::default(),
        i: 0,
        sh,
        pa,
        tg: 0.,
    };
    tx.done();
    let eh = eq_table(&tx.co.r, F::ONE);
    let mut po = 0;
    let mut sent = vec![];
    macro_rules! padded {
        ($v:expr) => {{
            let v: Vec<F> = $v.iter().zip(&pad[po..]).map(|(a, b)| *a + *b).collect();
            po += v.len();
            tx.send(&v);
            sent.extend(v);
        }};
    }
    let av = skip_acc(&ab, &eh, zb);
    let rv: Vec<F> = (0..64)
        .map(|z| {
            let mut s = Wide::zero();
            for p in 0..8 {
                s.acc(av[8 * z + p].widek(sk.gp[p]));
            }
            for i in 0..64 {
                s.acc(av[512 + i].widek(sk.lag[z ^ i]));
            }
            s.red()
        })
        .collect();
    padded!(rv);
    lap("skip");
    let lm = LinMap::new(&tx.co.lz);
    let col = |g: usize, j: usize| {
        let o = (g / 24) * 2 * RW * 8 + 8 * (64 * (g % 3) + j) + g / 3 % 8;
        (ab[o], ab[o + 8 * RW])
    };
    let s = (3 * zb..3 * nbl)
        .into_par_iter()
        .with_min_len(24)
        .fold(
            || vec![Wide::zero(); 128],
            |mut s, g| {
                let e = eh[g % 3 + 4 * (g / 3)];
                let (mut a, mut b) = ([F::ZERO; 64], [F::ZERO; 64]);
                for j in 0..64 {
                    let (x, y) = col(g, j);
                    a[j] = lm.word(0, x) * e;
                    b[j] = lm.word(0, y);
                }
                prods(&mut a, &mut b, &mut s);
                s
            },
        )
        .reduce_with(wsum)
        .unwrap();
    let cs = (3 * zb..3 * nbl)
        .into_par_iter()
        .with_min_len(24)
        .fold(
            || vec![Wide::zero(); 64],
            |mut s, g| {
                let e = eh[g % 3 + 4 * (g / 3)];
                for j in 0..64 {
                    let (x, y) = col(g, j);
                    s[j].acc(lm.word(0, x & y).wide(&e));
                }
                s
            },
        )
        .reduce_with(wsum)
        .unwrap();
    padded!(fin(&s, &red(&cs)));
    let l1 = &tx.co.l1;
    let mut cols: Vec<Vec<T3>> = vec![
        (0..3 * nbl)
            .into_par_iter()
            .with_min_len(24)
            .map(|g| {
                let mut s = [Wide::zero(); 3];
                for j in 0..64 {
                    let (x, y) = col(g, j);
                    for (k, v) in [x, y, x & y].iter().enumerate() {
                        s[k].acc(lm.word(0, *v).wide(&l1[j]));
                    }
                }
                s.map(|w| w.red())
            })
            .collect(),
    ];
    for l in 0..ln {
        let mut u = vec![[F::ZERO; 3]; 3 * nbl];
        for (o, &(a, b)) in u[3 * zb..].iter_mut().zip(wit.ab.iter().skip(l).step_by(ln)) {
            *o = [a, b, a * b];
        }
        cols.push(u);
    }
    lap("z1");
    let d2 = 1 << N2;
    let e3 = eq_table(&tx.co.r[2 + N2..], F::ONE);
    let qx: Vec<Vec<F>> = (0..5).map(|q| lagn(F::k(omega(q)), 3)).collect();
    let (mut s, mut cs) = (vec![Wide::zero(); 10 * d2], vec![F::ZERO; 5 * d2]);
    for (c, mu) in cols.iter().zip(&tx.co.mu) {
        for (ch, e) in c.chunks(3 * d2).zip(&e3) {
            let e = *e * *mu;
            for q in 0..5 {
                let v: Vec<T3> = ch.chunks(3).map(|x| if q < 3 { x[q] } else { dot3(x, &qx[q]) }).collect();
                for i in 0..d2 {
                    cs[q * d2 + i] += v[i][2] * e;
                }
                prods(
                    &mut v.iter().map(|x| x[0] * e).collect::<Vec<_>>(),
                    &mut v.iter().map(|x| x[1]).collect::<Vec<_>>(),
                    &mut s[2 * d2 * q..2 * d2 * (q + 1)],
                );
            }
        }
    }
    padded!(s.chunks(2 * d2).zip(cs.chunks(d2)).flat_map(|(a, b)| fin(a, b)).collect::<Vec<_>>());
    let l2 = outer(&tx.co.lb, &tx.co.lq);
    let d3 = nbl / d2;
    let (mut s, mut cs) = (vec![Wide::zero(); 2 * d3], vec![F::ZERO; d3]);
    for (l, c) in cols.iter_mut().enumerate() {
        *c = c.chunks(3 * d2).map(|x| dot3(x, &l2)).collect();
        let mu = tx.co.mu[l];
        let mut a: Vec<F> = c.iter().map(|x| x[0]).collect();
        let mut b: Vec<F> = c.iter().map(|x| x[1] * mu).collect();
        a[0] = if l == 0 { hor(&pad[np..]) } else { pad[np + 190 + 2 * l] };
        b[1] = mu * if l == 0 { hor(&pad[np + 64..]) } else { pad[np + 191 + 2 * l] };
        for i in 0..d3 {
            cs[i] += c[i][2] * mu;
        }
        prods(&mut a, &mut b, &mut s);
    }
    padded!(fin(&s, &cs));
    let _ = po;
    drop(ab);
    lap("z23");
    let (eb, ew) = (tx.co.eb(), tx.co.ew());
    let uu = twist(&bit_sum(&w, s2, &eb, nbl), &std::array::from_fn(|i| 1 << i), 4 * m);
    let dd: Vec<Vec<Vec<F>>> = (0..3)
        .map(|k| {
            let mut c = [F::ZERO; 3];
            c[k] = F::ONE;
            twist(&left_mul(c, &tx.co.lz, &ew), &st().bs, J_AUX)
        })
        .collect();
    let mut y: Vec<F> = (0..192).map(|i| dot(&dd[i / 64][i % 64], &uu[i % 64])).collect();
    y[128] += dot(&tx.co.bw, &pad) + (0..8).fold(F::ZERO, |a, i| a + tx.co.th[i].mulk(wit.x[i]));
    for l in 1..=ln {
        let v = dot3(&cols[l], &tx.co.l3);
        y.extend([v[0], v[1]]);
        y[128] += v[2] * tx.co.mu[l];
    }
    for i in 0..y.len() {
        y[i] += tx.co.mk[i] * pad[np + i];
    }
    if cheat >= 1 {
        let mut e = dot(&tx.co.bw, &sent)
            + hor(&y) * hor(&y[64..])
            + hor(&y[128..])
            + (0..8).fold(F::ZERO, |a, i| a + tx.co.th[i].mulk(wit.x[i]));
        for l in 1..=ln {
            e += tx.co.mu[l] * y[190 + 2 * l] * y[191 + 2 * l];
        }
        y[128] += e;
    }
    tx.send(&y);
    lap("y");
    let co = tx.co.clone();
    let ct: Vec<Vec<F>> =
        (0..64)
            .map(|t| {
                (0..sh.words())
                    .map(|j| {
                        if j < J_AUX {
                            (0..3).fold(F::ZERO, |s, k| s + co.ga[64 * k + t] * dd[k][t][j])
                        } else {
                            F::ZERO
                        }
                    })
                    .collect()
            })
            .collect();
    let cw = sh.words() - J_IO;
    let mut ag = vec![F::ZERO; cw << nb];
    let (eg, cf) = (egl(sh, &co), co.gcoef(ln));
    for k in 0..4 {
        for n in 0..ci.m[k].ptr.len() {
            let u = cf[4 * (n % ln) + k] * eg[n / ln];
            for e in ci.m[k].row(n) {
                ag[cix(cw, e.0)] += cmul(&e.1, &u);
            }
        }
    }
    for i in 0..8 {
        ag[cix(cw, sh.one() + i as u32)] += co.th[i];
    }
    let mut zw = vec![F::ZERO; 64 * 64];
    let ys = [F::ONE, F::Y, F::Y2];
    for (n, e) in co.padw().iter().enumerate() {
        for i in 0..3 {
            zw[(PAD0 - 64 + n / 16) * 64 + 3 * (n % 16) + i] = cmul(&ys[i], e);
        }
    }
    for k in 0..3 {
        for i in 0..3 {
            for r in 0..64 {
                zw[(3 * k + i) * 64 + r] = cmul(&ys[i], &co.kap).mulk(wp[r][k]);
            }
        }
    }
    let gw = ag
        .par_chunks(cw)
        .with_min_len(64)
        .enumerate()
        .fold(
            || vec![Wide::zero(); 4096],
            |mut s, (b, a)| {
                for (i, e) in a.iter().enumerate() {
                    if !e.is_zero() {
                        let j = J_IO + i;
                        let o = (4 * b + (j & 3)) * m;
                        for q in 0..m {
                            s[(j >> 2) * 64 + q].acc(e.widek(msg[o + q]));
                        }
                    }
                }
                s
            },
        )
        .reduce_with(wsum)
        .unwrap();
    let mut gm: Vec<F> = (0..4096usize)
        .map(|i| {
            let (a, b) = (i / 64, i % 64);
            let mut s = gw[i];
            if b < m {
                for p in 0..64 {
                    s.acc(zw[p * 64 + a].widek(msg[(64 + p) * m + b]));
                }
                if a < sh.rows {
                    for t in 0..64 {
                        for l in 0..4 {
                            s.acc(ct[t][4 * a + l].wide(&uu[t][4 * b + l]));
                        }
                    }
                }
            }
            s.red()
        })
        .collect();
    let mut h: Vec<F> = (0..m).map(|i| gm[65 * i]).collect();
    for r in gm.chunks_mut(64) {
        ext(r);
    }
    for b in 0..64 {
        let mut c: Vec<F> = (0..64).map(|a| gm[64 * a + b]).collect();
        ext(&mut c);
        h.push(c[b]);
    }
    if cheat >= 2 {
        let e = h[..m].iter().fold(dot(&y, &co.ga), |s, x| s + *x);
        h[3] += e;
    }
    tx.send(&h);
    let lr = tx.co.lr.clone();
    let f: Vec<F> = msg[..m << m0]
        .par_chunks(m)
        .with_min_len(256)
        .map(|c| {
            let mut s = Wide::zero();
            for q in 0..m {
                s.acc(lr[q].widek(c[q]));
            }
            s.red()
        })
        .collect();
    let ph: Vec<LinMap> = (0..4)
        .map(|l| {
            psi(&(0..64).map(|t| (0..sh.rows).fold(F::ZERO, |s, r| s + lr[r] * ct[t][4 * r + l])).collect::<Vec<_>>())
        })
        .collect();
    let mut a: Vec<F> = (0..1usize << m0)
        .map(|p| {
            let (b, l) = (p >> 2, p & 3);
            let mut s = Wide::zero();
            for q in J_IO >> 2..sh.rows {
                s.acc(lr[q].wide(&ag[b * cw + 4 * q + l - J_IO]));
            }
            s.red() + lm3(&ph[l], &eb[b])
        })
        .collect();
    for p in 0..64 {
        a[64 + p] += dot(&zw[64 * p..64 * p + 64], &lr);
    }
    lap("rows");
    let (n1, d1) = (1usize << m1, 1usize << k1);
    let fw: Vec<u64> = (0..1usize << m0).flat_map(|i| f[((i % d1) << m1) + i / d1].0).chain([0; 8]).collect();
    let cm1 = commit(&fw, fmt(sh, 1), m1, sh.lv[1].d, sh.lv[1].t, seed);
    tx.tr.fresh(&mut tx.c, &cm1.root);
    tx.done();
    lap("commit1");
    let mut body = vec![];
    let mut open = |cm: &Commit, ff: Fmt, msg: &[u64], q: &[u64], g: &[F], a: &mut Vec<F>, mm: usize| {
        let op: Vec<(Vec<u64>, Vec<u64>)> = q
            .par_iter()
            .enumerate()
            .map(|(j, &x)| {
                let tn = tensor(x, mm);
                let mut o = vec![];
                if ff.salt {
                    o.extend(leaf_salt(seed, x));
                }
                o.extend(column(msg, ff.w, &tn));
                cm.path(j, (x & ((1 << cm.d) - 1)) as usize, &mut o);
                (tn, o)
            })
            .collect();
        for o in &op {
            body.extend(&o.1);
        }
        for (p, e) in a.iter_mut().enumerate() {
            let mut s = Wide::zero();
            for j in 0..q.len() {
                s.acc(g[j].widek(op[j].0[p]));
            }
            *e += s.red();
        }
    };
    let tr0 = dot(&a, &f);
    open(&cm0, f0(sh), &msg, &tx.co.q0, &tx.co.g0, &mut a, m0);
    let gat = |v: &[F], p: usize| (0..d1).map(|i| v[(i << m1) + p]).collect::<Vec<_>>();
    let mut s = vec![Wide::zero(); 2 * d1];
    for p in 0..n1 {
        prods(&mut gat(&a, p), &mut gat(&f, p), &mut s);
    }
    let mut h2 = red(&s);
    let mut e3 = F::ZERO;
    if cheat >= 3 {
        e3 = tr0 + (0..m).chain(64..128).zip(&h).fold(F::ZERO, |s, (i, x)| s + tx.co.lr2[i] * *x);
        h2[1] += e3;
    }
    tx.send(&h2);
    let mut f1: Vec<F> = (0..n1).map(|p| dot(&gat(&f, p), &tx.co.lf)).collect();
    let mut a1: Vec<F> = (0..n1).map(|p| dot(&gat(&a, p), &tx.co.lf)).collect();
    if cheat == 4 {
        let e = e3 * tx.co.lf2[1] * a1[7].inv();
        f1[7] += e;
    }
    tx.send(&f1);
    open(&cm1, fmt(sh, 1), &fw, &tx.co.q1, &tx.co.g1, &mut a1, m1);
    if cheat == 5 {
        let e = e3 * tx.co.lf2[1] * f1[7].inv();
        a1[7] += e;
    }
    body.extend(&tx.p);
    body.extend(a1.iter().flat_map(|x| x.0));
    lap("open");
    if log {
        eprintln!("of which grinding {:.1}", tx.tg * 1e3);
    }
    (tx.s, body)
}
