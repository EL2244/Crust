//! The seal's prover; its zerocheck and bit-sum kernels are also used by the leaf prover.
use crate::block::*;
use crate::circuit::*;
use crate::field::*;
use crate::hash::*;
use crate::pcs::*;
use crate::verify::*;
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::sync::OnceLock;
use std::time::Instant;
pub struct Ch {
    pub c: Cx,
    pub tr: Tr,
    pub p: Vec<u64>,
}
impl Ch {
    pub fn words(&mut self, w: &[u64]) {
        self.p.extend(w);
        self.tr.fresh(&mut self.c, w);
    }
    pub fn send(&mut self, e: &[F]) -> F {
        self.words(&e.iter().flat_map(|x| x.0).collect::<Vec<_>>());
        self.tr.chal().v
    }
}
pub struct Skip {
    ix: Vec<[u8; 16]>,
    pub gp: [u64; 8],
    pub lag: [u64; 64],
    inv: Vec<[u64; 64]>,
    fb: Vec<[F; 64]>,
}
pub fn skip() -> &'static Skip {
    static S: OnceLock<Skip> = OnceLock::new();
    S.get_or_init(|| {
        let pw = |g: u64| {
            let mut p = [1u64; 9];
            for i in 1..9 {
                p[i] = kmul(p[i - 1], g);
            }
            p
        };
        let gp = (2..256).map(|x| pw(omega(x))).find(|p| p[8] ^ p[4] ^ p[3] ^ p[1] ^ 1 == 0).unwrap();
        let co: std::collections::HashMap<u64, u8> = (0..256usize)
            .map(|v| ((0..8).fold(0, |s, p| if v >> p & 1 == 1 { s ^ gp[p] } else { s }), v as u8))
            .collect();
        let lag: [u64; 64] = std::array::from_fn(|i| kinv(omega(64 + i as u64)));
        let ix = (0..512)
            .map(|o| {
                std::array::from_fn(|g| {
                    (16 * g
                        + (0..4).fold(0, |s, u| s | ((co[&lag[(o / 8) ^ (4 * g + u)]] >> (o % 8) & 1) as usize) << u))
                        as u8
                })
            })
            .collect();
        let inv = (0..64)
            .map(|z| {
                let w = omega(64 + z);
                let mut q = [0u64; 64];
                q[63] = 1;
                for k in (1..64).rev() {
                    q[k - 1] = kmul(w, q[k]) ^ [1, 4, 16].contains(&k) as u64;
                }
                q
            })
            .collect();
        let fb = (0..192)
            .map(|i| {
                let mut e = F::ZERO;
                e.0[i / 64] = 1 << (i % 64);
                let mut o = [e; 64];
                for j in 1..64 {
                    o[j] = o[j - 1].sq();
                }
                o
            })
            .collect();
        Skip { ix, gp: gp[..8].try_into().unwrap(), lag, inv, fb }
    })
}
unsafe fn extend(t: &[V; 64], out: &mut [V]) {
    let mut tb = [_mm512_setzero_si512(); 256];
    for g in 0..16 {
        for v in 1..16usize {
            tb[16 * g + v] = _mm512_xor_si512(tb[16 * g + (v & (v - 1))], t[4 * g + v.trailing_zeros() as usize]);
        }
    }
    for (o, ix) in out.iter_mut().zip(&skip().ix) {
        let l = |i: usize| tb[ix[i] as usize];
        let x = |a, b, c| _mm512_ternarylogic_epi64(a, b, c, 0x96);
        *o = _mm512_xor_si512(
            x(x(l(0), l(1), l(2)), x(l(3), l(4), l(5)), x(l(6), l(7), l(8))),
            x(x(l(9), l(10), l(11)), x(l(12), l(13), l(14)), l(15)),
        );
    }
}
#[inline(always)]
unsafe fn lanes(v: V, e: &[F; 8], acc: &mut Wide) {
    let w: [u64; 8] = std::mem::transmute(v);
    let mut s = *acc;
    for l in 0..8 {
        s.acc(e[l].widek(w[l]));
    }
    *acc = s;
}
pub fn wsum(mut a: Vec<Wide>, b: Vec<Wide>) -> Vec<Wide> {
    for (x, y) in a.iter_mut().zip(b) {
        x.acc(y);
    }
    a
}
fn fsum(mut a: Vec<F>, b: Vec<F>) -> Vec<F> {
    for (x, y) in a.iter_mut().zip(b) {
        *x += y;
    }
    a
}
pub fn fold1(v: &[F], x: F) -> Vec<F> {
    v.par_chunks(2)
        .with_min_len(2048)
        .map(|p| if p.len() == 2 { p[0] + x * (p[0] + p[1]) } else { p[0] + x * p[0] })
        .collect()
}
/// (sum a0 b0, sum da db) over pairs
pub fn sc_msg(a: &[F], b: &[F]) -> [F; 2] {
    let r = a
        .par_chunks(4096)
        .zip(b.par_chunks(4096))
        .map(|(a, b)| {
            let (mut s, mut t) = (Wide::zero(), Wide::zero());
            for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
                s.acc(p[0].wide(&q[0]));
                t.acc((p[0] + p[1]).wide(&(q[0] + q[1])));
            }
            vec![s, t]
        })
        .reduce(|| vec![Wide::zero(); 2], wsum);
    [r[0].red(), r[1].red()]
}
pub type T3 = [F; 3];
#[inline(always)]
fn pair(p: &[T3]) -> (F, F) {
    let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] };
    (p[0][0] * p[0][1] + p[0][2], (p[0][0] + q[0]) * (p[0][1] + q[1]))
}
fn fold3(v: &[T3], x: F) -> Vec<T3> {
    v.par_chunks(2)
        .with_min_len(1024)
        .map(|p| {
            let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] };
            std::array::from_fn(|i| p[0][i] + x * (p[0][i] + q[i]))
        })
        .collect()
}
/// sum_blk wt[blk] * bit(blk, j, i), index i*256+j
pub fn bit_sum(w: &[u64], st: usize, wt: &[F], n: usize) -> Vec<F> {
    (0..(n + 63) / 64)
        .into_par_iter()
        .fold(
            || vec![F::ZERO; 1 << 14],
            |mut o, g| unsafe {
                let lm = LinMap::new(&wt[64 * g..64 * g + 64]);
                for j in (0..st).step_by(8) {
                    let mut t: [V; 64] =
                        std::array::from_fn(|u| _mm512_loadu_si512(w.as_ptr().add((64 * g + u) * st + j) as *const _));
                    transpose64(&mut t);
                    for i in 0..64 {
                        let x: [u64; 8] = std::mem::transmute(t[i]);
                        for l in 0..8 {
                            o[i * 256 + j + l] += lm.word(0, x[l]);
                        }
                    }
                }
                o
            },
        )
        .reduce_with(fsum)
        .unwrap()
}

pub fn prove(
    ci: &Circuit,
    key: &Dg,
    mut wit: Witness,
    log: bool,
    pubf: &mut dyn FnMut(Dg) -> (Vec<(u32, F)>, F),
) -> Option<Vec<u64>> {
    let sh = &ci.sh;
    let (nb, ng, ln, k0, lo, st) = (sh.nb, sh.ng(), sh.lanes, sh.k0(), sh.lo(), sh.stride());
    let seed = &[0; 4]; // unsalted trees ignore the seed
    let mut t0 = Instant::now();
    let mut lap = |s: &str| {
        if log {
            eprint!("{} {:.1} | ", s, t0.elapsed().as_secs_f64() * 1e3);
        }
        t0 = Instant::now();
    };
    let sk = skip();
    let n8 = (wit.used + 7) / 8;
    let m0 = sh.m(0);
    let mut ab = vec![0u64; n8 * 2 * RW * 8];
    wit.w.par_chunks_mut(8 * st).zip(ab.par_chunks_mut(2 * RW * 8)).for_each(|(w, o)| {
        let (mut a, mut b) = ([0; RW], [0; RW]);
        for l in 0..8 {
            trace(&mut w[l * st..(l + 1) * st], &mut a, &mut b);
            for j in 0..RW {
                o[8 * j + l] = a[j];
                o[8 * (RW + j) + l] = b[j];
            }
        }
    });
    let f0 = fmt(sh, 0);
    let mut msg = vec![0u64; (f0.w << m0) + 8];
    msg[..f0.w << m0].par_chunks_mut(f0.w).with_min_len(256).enumerate().for_each(|(p, o)| {
        let s = (p >> lo) * st + (p & ((1 << lo) - 1));
        for r in 0..sh.rows {
            o[r] = wit.w[s + (r << lo)];
        }
    });
    lap("trace");
    let mut cm = commit(&msg, f0, m0, sh.lv[0].d, sh.lv[0].t, seed);
    lap("commit0");
    let c = Cx::native();
    let mut ch = Ch { tr: Tr::new(c.cd(key), T_ACC), c, p: vec![] };
    ch.tr.fresh(&mut ch.c, &wit.x);
    ch.words(&cm.root);
    let sd = ch.tr.more(&mut ch.c);
    let (pw, pv) = pubf(std::array::from_fn(|i| sd[i].v()));
    ch.words(&pv.0);
    let mut r: Vec<F> = (0..6).map(|b| F::k(fixed_r(b))).collect();
    let mut p = ch.tr.chal().v;
    for _ in 0..ng {
        r.push(p);
        p = p.sq();
    }
    let mut mu = vec![F::ONE, p];
    for l in 1..ln {
        mu.push(mu[l] * p);
    }
    let mut eh = eq_table(&r[6..], F::ONE);
    // univariate skip
    let kap = |b: usize| (b..6).fold(1, |s, i| kmul(s, 1 ^ fixed_r(i)));
    let av = skip_acc(&ab, &eh, 0);
    let rv: Vec<F> = (0..64)
        .map(|z| {
            let mut s = Wide::zero();
            for p in 0..8 {
                s.acc(av[8 * z + p].widek(sk.gp[p]));
            }
            for i in 0..64 {
                s.acc(av[512 + i].widek(sk.lag[z ^ i]));
            }
            s.red().mulk(kap(0))
        })
        .collect();
    let rc: Vec<F> = (0..63)
        .map(|k| {
            let mut s = Wide::zero();
            for z in 0..64 {
                s.acc(rv[z].widek(sk.inv[z][k]));
            }
            s.red()
        })
        .collect();
    let z = ch.send(&rc);
    let s6 = z + z.frob(2) + z.frob(4) + z.frob(6);
    let mut claim = F::ZERO;
    let mut p = s6;
    for k in 0..63 {
        claim += p * rc[k];
        p = p * z;
    }
    lap("skip");
    let lz = lagrange(z);
    let lm = LinMap::new(&lz);
    let mut v: Vec<T3> = (0..n8 * 8 * RW)
        .into_par_iter()
        .with_min_len(8 * RW)
        .map(|i| {
            let (b, j) = (i / RW, i % RW);
            let o = (b / 8) * 2 * RW * 8 + 8 * j + b % 8;
            let (a, b) = (ab[o], ab[o + 8 * RW]);
            [lm.word(0, a), lm.word(0, b), lm.word(0, a & b)]
        })
        .collect();
    drop(ab);
    lap("fold");
    let mut xz = vec![];
    let mut cols: Vec<Vec<T3>> = vec![];
    for b in 0..nb + 8 {
        let hh;
        if b < 6 {
            let n = 64 >> b;
            let s = v
                .par_chunks(n)
                .with_min_len(64)
                .enumerate()
                .fold(
                    || vec![Wide::zero(); 2],
                    |mut s, (gi, c)| {
                        let (mut s0, mut s2) = (Wide::zero(), Wide::zero());
                        for (i, p) in c.chunks(2).enumerate() {
                            let (u, w) = pair(p);
                            let k = 1u64 << (i << (b + 1));
                            s0.acc(u.widek(k));
                            s2.acc(w.widek(k));
                        }
                        let e = eh[gi % 3 + 4 * (gi / 3)];
                        s[0].acc(s0.red().wide(&e));
                        s[1].acc(s2.red().wide(&e));
                        s
                    },
                )
                .reduce(|| vec![Wide::zero(); 2], wsum);
            hh = [s[0].red().mulk(kap(b + 1)), s[1].red().mulk(kap(b + 1))];
        } else {
            if b == 6 {
                cols.push(v.chunks(3).flat_map(|c| [c[0], c[1], c[2], [F::ZERO; 3]]).collect());
                for l in 0..ln {
                    let mut u: Vec<T3> = wit.ab.iter().skip(l).step_by(ln).map(|&(a, b)| [a, b, a * b]).collect();
                    if u.is_empty() {
                        u.push([F::ZERO; 3]);
                    }
                    cols.push(u);
                }
            }
            eh = eh.chunks(2).map(|p| p[0] + p[1]).collect();
            let mut h = [F::ZERO; 2];
            for (c, m) in cols.iter().zip(&mu) {
                let s = c
                    .par_chunks(2)
                    .with_min_len(1024)
                    .zip(&eh)
                    .fold(
                        || vec![Wide::zero(); 2],
                        |mut s, (p, e)| {
                            let (u, w) = pair(p);
                            s[0].acc(u.wide(e));
                            s[1].acc(w.wide(e));
                            s
                        },
                    )
                    .reduce(|| vec![Wide::zero(); 2], wsum);
                h[0] += *m * s[0].red();
                h[1] += *m * s[1].red();
            }
            hh = h;
        }
        if r[b].is_zero() {
            return None;
        }
        let h1 = (claim + hh[0]) * r[b].inv() + hh[1];
        let x = ch.send(&[h1, hh[1]]);
        claim = hh[0] + x * (h1 + x * hh[1]);
        xz.push(x);
        if b < 6 {
            v = fold3(&v, x);
        } else {
            for c in cols.iter_mut() {
                *c = fold3(c, x);
            }
        }
    }
    lap("zero");
    let ev: Vec<F> = cols.iter().flat_map(|c| [c[0][0], c[0][1]]).collect();
    let al = ch.send(&ev);
    let mut ap = vec![F::ONE];
    for i in 0..4 + 3 * ln {
        ap.push(ap[i] * al);
    }
    let coef: Vec<F> = (1..=ln).flat_map(|q| [ap[3 * q], ap[3 * q + 1], mu[q], ap[3 * q + 2]]).collect();
    // lincheck
    let mut mm = left_mul([ap[1], ap[2], F::ONE], &lz, &eq_table(&xz[..8], F::ONE));
    let eb = eq_table(&xz[8..], F::ONE);
    let mut zz = bit_sum(&wit.w, st, &eb, wit.used);
    let mut zlo = vec![];
    let mut rl = vec![];
    for b in 0..14 {
        if b == lo {
            zlo = zz.clone();
        }
        let r = ch.send(&sc_msg(&mm, &zz));
        mm = fold1(&mm, r);
        zz = fold1(&zz, r);
        rl.push(r);
    }
    let er = eq_table(&rl[lo..8], F::ONE);
    let nr = 1 << k0;
    let s0 = ch.send(&zlo.chunks(nr).map(|c| dot(c, &er)).collect::<Vec<_>>());
    let s1 = Fv::pack(&ch.tr.more(&mut ch.c)).v;
    lap("lin");
    // row rounds on the Gram matrix
    let cw = sh.words() - J_IO;
    let mut ag = vec![F::ZERO; cw << nb];
    let sc = rl.iter().fold(F::ONE, |s, x| s * *x);
    let eg = eq_table(&xz[6..], sc);
    for k in 0..4 {
        for n in 0..ci.m[k].ptr.len() {
            let u = coef[4 * (n % ln) + k] * eg[n / ln];
            for e in ci.m[k].row(n) {
                ag[cix(cw, e.0)] += cmul(&e.1, &u);
            }
        }
    }
    for (i, e) in eq_table(&xz[..3], sc * ap[3 + 3 * ln]).iter().enumerate() {
        ag[cix(cw, sh.one() + i as u32)] += *e;
    }
    let ps = sc * ap[4 + 3 * ln];
    for e in &pw {
        ag[cix(cw, e.0)] += e.1 * ps;
    }
    let gw = ag
        .par_chunks(cw)
        .with_min_len(64)
        .enumerate()
        .fold(
            || vec![Wide::zero(); nr * nr],
            |mut s, (b, a)| {
                for (i, e) in a.iter().enumerate() {
                    if !e.is_zero() {
                        let j = J_IO + i;
                        let o = ((b << lo) + (j & ((1 << lo) - 1))) * f0.w;
                        for q in 0..sh.rows {
                            s[(j >> lo) * nr + q].acc(e.widek(msg[o + q]));
                        }
                    }
                }
                s
            },
        )
        .reduce_with(wsum)
        .unwrap();
    let ee: Vec<Vec<F>> = (0..nr)
        .map(|q| {
            let (mut a, mut b) = (s0 * er[q], s1 * er[q]);
            (0..64)
                .map(|j| {
                    let o = if j < 32 { a } else { b };
                    a = a.sq();
                    b = b.sq();
                    o
                })
                .collect()
        })
        .collect();
    let uu: Vec<Vec<F>> = (0..sh.rows)
        .into_par_iter()
        .map(|q| {
            (0..64)
                .map(|j| {
                    let mut s = Wide::zero();
                    for i in 0..64 {
                        s.acc(zlo[i * nr + q].widek(moore()[j][i]));
                    }
                    s.red().frob(j)
                })
                .collect()
        })
        .collect();
    let mut gm: Vec<F> = (0..nr * nr)
        .map(|i| gw[i].red() + if i % nr < sh.rows { dot(&ee[i / nr], &uu[i % nr]) } else { F::ZERO })
        .collect();
    let mut rr = vec![];
    for b in 0..k0 {
        let n = nr >> b;
        let mut h = [F::ZERO; 2];
        for p in (0..n).step_by(2) {
            h[0] += gm[p * n + p];
            h[1] += gm[p * n + p] + gm[p * n + p + 1] + gm[(p + 1) * n + p] + gm[(p + 1) * n + p + 1];
        }
        let r = ch.send(&h);
        let u = fold1(&gm, r);
        let m = n / 2;
        gm = (0..m * m)
            .map(|i| {
                let (a, c) = (u[2 * (i / m) * m + i % m], u[(2 * (i / m) + 1) * m + i % m]);
                a + r * (a + c)
            })
            .collect();
        rr.push(r);
    }
    let comb = eq_table(&rr, F::ONE);
    let mut f: Vec<F> = msg[..f0.w << m0]
        .par_chunks(f0.w)
        .with_min_len(256)
        .map(|c| {
            let mut s = Wide::zero();
            for q in 0..sh.rows {
                s.acc(comb[q].widek(c[q]));
            }
            s.red()
        })
        .collect();
    let kj: Vec<F> = (0..64).map(|j| (0..nr).fold(F::ZERO, |s, q| s + comb[q] * ee[q][j])).collect();
    let phi = LinMap::new(&sk.fb.iter().map(|e| dot(e, &kj)).collect::<Vec<_>>());
    let el = eq_table(&rl[..lo], F::ONE);
    let mut a: Vec<F> = (0..1usize << m0)
        .into_par_iter()
        .with_min_len(256)
        .map(|p| {
            let (b, l) = (p >> lo, p & ((1 << lo) - 1));
            let u = el[l] * eb[b];
            let mut s = Wide::zero();
            for q in J_IO >> lo..sh.rows {
                let j = (q << lo) + l;
                if j >= J_IO {
                    s.acc(comb[q].wide(&ag[b * cw + j - J_IO]));
                }
            }
            s.red() + phi.word(0, u.0[0]) + phi.word(1, u.0[1]) + phi.word(2, u.0[2])
        })
        .collect();
    drop(ag);
    drop(wit);
    lap("rows");
    let nl = sh.lv.len();
    for l in 0..nl {
        let lv = sh.lv[l];
        let m = sh.m(l);
        let fw: Vec<u64> = f.iter().flat_map(|x| x.0).chain([0; 8]).collect();
        let mut next = None;
        let mut tz = vec![];
        let w = if l + 1 < nl {
            let n = sh.lv[l + 1];
            let c = commit(&fw, fmt(sh, l + 1), sh.m(l + 1), n.d, n.t, seed);
            ch.words(&c.root);
            next = Some(c);
            let mut s = ch.tr.chal().v;
            tz = vec![F::ONE; 1 << m];
            for b in 0..m {
                for i in 0..1 << b {
                    tz[i + (1 << b)] = tz[i] * s;
                }
                s = s * s + s;
            }
            dot(&f, &tz).0.to_vec()
        } else {
            fw[..3 << m].to_vec()
        };
        lap("commit");
        let cut = w.len() - w.len() % 8;
        ch.words(&w[..cut]);
        let mut blk = [0u64; 8];
        blk[..w.len() - cut].copy_from_slice(&w[cut..]);
        blk[7] = grind(ch.tr.next_tweak(), &std::array::from_fn(|i| ch.tr.st[i].v()), &blk, lv.g).unwrap();
        ch.p.extend(&w[cut..]);
        ch.p.push(blk[7]);
        ch.tr.fresh(&mut ch.c, &blk);
        lap("grind");
        let (bits, gam) = query_bits(&mut ch.c, &mut ch.tr, &lv);
        let ff = fmt(sh, l);
        let op: Vec<(Vec<u64>, Vec<u64>)> = (0..lv.t)
            .into_par_iter()
            .map(|j| {
                let xl = (0..lv.d).fold(0, |s, i| s | bits[j * lv.d + i].v() << i);
                let x = (j as u64) << lv.d | xl;
                let tn = tensor(x, m);
                let mut o = column(&msg, ff.w, &tn);
                cm.path(j, xl as usize, &mut o);
                (tn, o)
            })
            .collect();
        for o in &op {
            ch.p.extend(&o.1);
        }
        let mut gp = vec![gam.v];
        for i in 0..lv.t {
            gp.push(gp[i] * gam.v);
        }
        let o = (l + 1 < nl) as usize;
        a.par_chunks_mut(256).enumerate().for_each(|(i, c)| {
            for (p, e) in c.iter_mut().enumerate() {
                let p = 256 * i + p;
                let mut s = if o == 1 { gp[0].wide(&tz[p]) } else { Wide::zero() };
                for j in 0..lv.t {
                    s.acc(gp[j + o].widek(op[j].0[p]));
                }
                *e += s.red();
            }
        });
        for _ in 0..if o == 1 { sh.lv[l + 1].k } else { m } {
            let r = ch.send(&sc_msg(&a, &f));
            if r.is_zero() {
                return None;
            }
            a = fold1(&a, r);
            f = fold1(&f, r);
        }
        if let Some(c) = next {
            cm = c;
            msg = fw;
        }
        lap("open");
    }
    if log {
        eprintln!();
    }
    Some(ch.p)
}
pub fn skip_acc(ab: &[u64], eh: &[F], zb: usize) -> Vec<F> {
    let acc = ab
        .par_chunks(2 * RW * 8)
        .enumerate()
        .fold(
            || (vec![Wide::zero(); 576], vec![unsafe { _mm512_setzero_si512() }; 1024]),
            |(mut acc, mut ex), (gi, o)| unsafe {
                if 8 * gi + 7 >= zb {
                    for q in 0..3 {
                        let e: [F; 8] = std::array::from_fn(|l| eh[q + 4 * (8 * gi + l)]);
                        let ld = |s: usize| {
                            let mut t: [V; 64] = std::array::from_fn(|j| {
                                _mm512_loadu_si512(o.as_ptr().add(8 * (s + 64 * q + j)) as *const _)
                            });
                            transpose64(&mut t);
                            t
                        };
                        let (ta, tb) = (ld(0), ld(RW));
                        for i in 0..64 {
                            lanes(_mm512_and_si512(ta[i], tb[i]), &e, &mut acc[512 + i]);
                        }
                        let (ea, eb) = ex.split_at_mut(512);
                        extend(&ta, ea);
                        extend(&tb, eb);
                        for z in 0..64 {
                            let mut pl = [_mm512_setzero_si512(); 15];
                            for i in 0..8 {
                                for j in 0..8 {
                                    pl[i + j] =
                                        _mm512_ternarylogic_epi64(pl[i + j], ea[8 * z + i], eb[8 * z + j], 0x78);
                                }
                            }
                            for k in (8..15).rev() {
                                for d in [4, 5, 7, 8] {
                                    pl[k - d] = _mm512_xor_si512(pl[k - d], pl[k]);
                                }
                            }
                            for i in 0..8 {
                                lanes(pl[i], &e, &mut acc[8 * z + i]);
                            }
                        }
                    }
                }
                (acc, ex)
            },
        )
        .map(|x| x.0)
        .reduce_with(wsum)
        .unwrap();
    acc.iter().map(|w| w.red()).collect()
}
