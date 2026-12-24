// The IOP verifier of Section J of the page, written from its formulas with no shortcuts, against the prototype.
// 1. On a proof by the prototype: the four equations hold, and the hint in the body is the final weight vector.
// 2. The weights that the prototype's Check puts on the messages are those of the formulas.
// 3. On a uniformly random matrix W, which is no witness: the ring-switch identity of the soundness proof holds.
use native_seal::{block::*, circuit::*, field::*, leaf::*, leaf_prove::*, seal::*, verify::*};
fn sum(i: impl Iterator<Item = F>) -> F {
    i.fold(F::ZERO, |a, b| a + b)
}
fn pow(x: F, n: usize) -> F {
    (0..n).fold(F::ONE, |a, _| a * x)
}
/// Lagrange basis of the nodes w_0, ..., w_{n-1} at x
fn lagr(x: F, n: usize) -> Vec<F> {
    let w: Vec<u64> = (0..n as u64).map(omega).collect();
    (0..n)
        .map(|i| {
            let (mut a, mut d) = (F::ONE, 1);
            for j in 0..n {
                if j != i {
                    a = a * (x + F::k(w[j]));
                    d = kmul(d, w[i] ^ w[j]);
                }
            }
            a.mulk(kinv(d))
        })
        .collect()
}
fn eq(r: &[F], x: usize) -> F {
    r.iter().enumerate().fold(F::ONE, |a, (b, v)| a * if x >> b & 1 == 1 { *v } else { *v + F::ONE })
}
/// x^(2^-t) for t < 64
fn roots(x: F) -> Vec<F> {
    let mut o = vec![x.frob(192 - 63); 64];
    for t in (0..63).rev() {
        o[t] = o[t + 1].sq();
    }
    o
}
fn fr(y: &[F]) -> F {
    sum((0..64).map(|t| y[t].frob(t)))
}
fn ten(x: u64, m: usize) -> Vec<u64> {
    let mut s = vec![omega(x)];
    for b in 1..m {
        s.push(kmul(s[b - 1], s[b - 1]) ^ s[b - 1]);
    }
    (0..1usize << m).map(|p| (0..m).fold(1, |a, b| if p >> b & 1 == 1 { kmul(a, s[b]) } else { a })).collect()
}
fn els(w: &[u64]) -> Vec<F> {
    w.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 3 {
        eprintln!("usage: spec_check SHAPE GRIND");
        std::process::exit(2)
    }
    let (sh, pa) = (shape(&a[1]), par(&a[2]));
    let n = (1 << sh.nb) - sh.zb() - 1;
    let mut c = Cx::new(Mode::Setup, &sh);
    demo(&mut c, n, 1);
    let ci = c.finish().1.unwrap();
    let mut c = Cx::new(Mode::Witness, &sh);
    demo(&mut c, n, 7);
    let wit = c.finish().0;
    let x = wit.x;
    let (st_, body) = prove_leaf(&ci, &pa, wit, &[1, 2, 3, 4], 0, false);
    let (nb, ln, rw, m) = (sh.nb, sh.lanes, sh.rows, sh.rows + 3);
    let (l0, l1) = (sh.lv[0], sh.lv[1]);
    let (m0, m1, k1, n3) = (nb + 2, sh.m(1), l1.k, nb - 4);
    let ys = [F::ONE, F::Y, F::Y2];
    // the challenges, in the order of the page
    let mut g = start(&ci.vk, &pa, &xdig(&x), &st_.salt);
    let mut ch: Vec<Vec<F>> = vec![];
    let mut qs = vec![];
    for (i, k) in [1, 1, 1, 2, 4, 3, 1, 1, 1, 1].iter().enumerate() {
        assert!(g.query(&st_.d[i], st_.n[i], pa.g[i]));
        ch.push((0..*k).map(|_| g.f()).collect());
        if i == 7 {
            qs.push(g.pos(l0.t, l0.d));
        }
        if i == 9 {
            qs.push(g.pos(l1.t, l1.d));
        }
    }
    let (rho, z1, z2, zq, z3) = (ch[0][0], ch[1][0], ch[2][0], ch[3][0], ch[3][1]);
    let (z4, be, tau, ups) = (ch[4][0], ch[4][1], ch[4][2], ch[4][3]);
    let (sg, pi, kap) = (ch[5][0], ch[5][1], ch[5][2]);
    let (vr, g0, vr1, g1) = (ch[6][0], ch[7][0], ch[8][0], ch[9][0]);
    let r: Vec<F> = (0..nb + 2).map(|b| rho.frob(b)).collect();
    let mu: Vec<F> = (0..=ln).map(|l| pow(rho.frob(nb + 2), l)).collect();
    // the messages and the opened symbols (check verifies the Merkle paths and the digests' chain)
    let mut cx = Cx::native();
    let ex: Vec<u64> = check(&mut cx, &sh, &qs[0], &qs[1], &body).iter().map(|k| k.v()).collect();
    assert!(cx.ok);
    let ls = [64, 128, 160, 2 << n3];
    let np: usize = ls.iter().sum();
    let ny = 192 + 2 * ln;
    let mut o = 0;
    let mut take = |k: usize| {
        o += k;
        ex[o - k..o].to_vec()
    };
    let sent = els(&take(3 * np));
    take(3 * (ln + 1));
    let y = els(&take(3 * ny));
    let h = els(&take(3 * (m + 64)));
    let h2 = els(&take(6 << k1));
    let u0 = take(l0.t * m);
    let u1 = els(&take((3 * l1.t) << k1));
    let nf = 3 << m1;
    let (f2, hint) = (els(&body[body.len() - 2 * nf..body.len() - nf]), els(&body[body.len() - nf..]));
    // weights w on the padded messages: <w, messages> = beta^3 d1 + beta^2 d2 + beta d3 + h4(z4)
    let mut w = vec![];
    w.extend(lagr(z1, 128)[64..].iter().map(|e| *e * pow(be, 3)));
    w.extend(
        lagr(z2, 128)
            .iter()
            .enumerate()
            .map(|(j, e)| *e * pow(be, 2) + if j < 64 { pow(be, 3).mulk(1 << j) } else { F::ZERO }),
    );
    let (q5, b5) = (lagr(zq, 5), lagr(z3, 32));
    for q in 0..5 {
        for b in 0..32 {
            w.push(q5[q] * b5[b] * be + if q < 3 && b < 16 { pow(be, 2) * eq(&r[..6], q + 4 * b) } else { F::ZERO });
        }
    }
    w.extend(
        lagr(z4, 2 << n3).iter().enumerate().map(|(b, e)| *e + if b < 1 << n3 { be * eq(&r[6..], b) } else { F::ZERO }),
    );
    let (li, lj, lq, llo, lhi) = (lagr(z1, 64), lagr(z2, 64), lagr(zq, 3), lagr(z3, 16), lagr(z4, 1 << n3));
    let eb: Vec<F> = (0..1usize << nb).map(|b| if b < 32 { F::ZERO } else { lhi[b >> 4] * llo[b & 15] }).collect();
    let th: Vec<F> = (1..9 + ln).map(|i| pow(tau, i)).collect();
    let gam: Vec<F> = (0..ny)
        .map(|i| if i < 192 { pow(sg, i % 64) * pow(pi, [1, 2, 0][i / 64]) } else { pow(pi, i - 189) })
        .collect();
    let mut mk: Vec<F> = [roots(lhi[0]), roots(lhi[1]), roots(ups)].concat();
    for _ in 0..ln {
        mk.extend([lhi[0], lhi[1]]);
    }
    // D_k[u, j], and d_{k,t,j} = sum_u D_k[u, j]^(2^-t) b*_u
    let (mt, bs) = (mats(), st().bs);
    for u in 0..64 {
        for v in 0..64 {
            let mut e = kmul(bs[u], 1 << v);
            let mut s = 0;
            for _ in 0..64 {
                s ^= e;
                e = kmul(e, e);
            }
            assert_eq!(s, (u == v) as u64);
        }
    }
    let dk: Vec<Vec<F>> = (0..3)
        .map(|k| {
            let mut d = vec![F::ZERO; 1 << 14];
            for i in 0..64 {
                for j in 0..192 {
                    let p = &mt.ptr[k];
                    for &c in &mt.col[k][p[ix(j, i)] as usize..p[ix(j, i) + 1] as usize] {
                        assert!((c as usize & 255) < 4 * rw);
                        d[c as usize] += li[i] * lj[j % 64] * lq[j / 64];
                    }
                }
            }
            d
        })
        .collect();
    let mut dt = vec![F::ZERO; 192 * 256];
    for k in 0..3 {
        for u in 0..64 {
            for j in 0..4 * rw {
                let e = dk[k][ix(j, u)];
                if !e.is_zero() {
                    for (t, v) in roots(e).iter().enumerate() {
                        dt[(64 * k + t) * 256 + j] += v.mulk(bs[u]);
                    }
                }
            }
        }
    }
    let er: Vec<Vec<F>> = eb.iter().map(|e| roots(*e)).collect();
    let at = |r: usize, p: usize| r << m0 | p;
    let word = |b: usize, j: usize| at(j >> 2, 4 * b + (j & 3));
    let pad = |n: usize, i: usize| at(3 * (n % 16) + i, 73 + n / 16);
    // the linear form of y_i, times s, added to the weight matrix
    let glue = |a: &mut [F], k: usize, l: usize, s: F| {
        for n in (l..ci.m[k].ptr.len()).step_by(ln) {
            let gi = 96 + n / ln;
            let u = s * eb[gi / 3] * lq[gi % 3];
            for e in ci.m[k].row(n) {
                assert!(e.0 >> 8 >= 32);
                a[word(e.0 as usize >> 8, e.0 as usize & 255)] += e.1 * u;
            }
        }
    };
    let form = |a: &mut [F], i: usize, s: F| {
        if i < 192 {
            for j in 0..4 * rw {
                let d = dt[i * 256 + j] * s;
                if !d.is_zero() {
                    for b in 32..1 << nb {
                        a[word(b, j)] += d * er[b][i % 64];
                    }
                }
            }
        } else {
            glue(a, (i - 192) % 2, (i - 192) / 2, s);
        }
        if i == 128 {
            for n in 0..np {
                for c in 0..3 {
                    a[pad(n, c)] += s * w[n] * ys[c];
                }
            }
            for v in 0..8 {
                a[word(32, J_M + v)] += s * th[v];
            }
            for l in 0..ln {
                glue(a, 2, l, s * mu[l + 1]);
                glue(a, 3, l, s * th[8 + l]);
            }
        }
        for c in 0..3 {
            a[pad(np + i, c)] += s * mk[i] * ys[c];
        }
    };
    let mut am = vec![F::ZERO; 64 << m0];
    for i in 0..ny {
        form(&mut am, i, gam[i]);
    }
    let sx = [0, m - 3, 63];
    for k in 0..3 {
        for c in 0..3 {
            for r in 0..64 {
                am[at(r, 64 + 3 * k + c)] += kap * ys[c] * pow(F::k(omega(r as u64)), sx[k]);
            }
        }
    }
    // 1. the four equations and the hint
    let e0 = dot(&w, &sent)
        + fr(&y) * fr(&y[64..])
        + fr(&y[128..])
        + sum((1..=ln).map(|l| mu[l] * y[190 + 2 * l] * y[191 + 2 * l]))
        + sum((0..8).map(|i| th[i].mulk(x[i])));
    let e1 = dot(&gam, &y) + sum(h[..m].iter().copied());
    let (lr, lr7) = (lagr(vr, 64), lagr(vr, 128));
    let hv = sum((0..m).chain(64..128).zip(&h).map(|(i, v)| lr7[i] * *v));
    let e2 = hv
        + sum((0..l0.t).map(|j| pow(g0, j + 1) * sum((0..m).map(|r| lr[r].mulk(u0[j * m + r])))))
        + sum(h2[..1 << k1].iter().copied());
    let mut a1: Vec<F> = (0..1 << m0).map(|p| sum((0..64).map(|r| lr[r] * am[at(r, p)]))).collect();
    for (j, q) in qs[0].iter().enumerate() {
        assert_eq!(*q >> l0.d, j as u64);
        let s = pow(g0, j + 1);
        for (e, t) in a1.iter_mut().zip(ten(*q, m0)) {
            *e += s.mulk(t);
        }
    }
    let lf = lagr(vr1, 1 << k1);
    let mut a2: Vec<F> = (0..1 << m1).map(|p| sum((0..1 << k1).map(|i| lf[i] * a1[i << m1 | p]))).collect();
    for (j, q) in qs[1].iter().enumerate() {
        assert_eq!(*q >> l1.d, j as u64);
        let s = pow(g1, j + 1);
        for (e, t) in a2.iter_mut().zip(ten(*q, m1)) {
            *e += s.mulk(t);
        }
    }
    let e3 = dot(&lagr(vr1, 2 << k1), &h2)
        + sum((0..l1.t).map(|j| pow(g1, j + 1) * dot(&lf, &u1[j << k1..(j + 1) << k1])))
        + dot(&a2, &f2);
    println!("equations hold {:?}, hint is the final weight {}", [e0, e1, e2, e3].map(|e| e.is_zero()), a2 == hint);
    // 2. the prototype's weights
    let rec = derive(&ci, &pa, &x, &st_).unwrap();
    let co = &rec.co;
    println!(
        "same weights {}",
        co.bw == w
            && co.mu == mu
            && co.ga == gam
            && co.th == th
            && co.mk == mk
            && co.lr == lr
            && co.lr2 == lr7
            && co.lf == lf
            && co.q0 == qs[0]
            && co.q1 == qs[1]
            && rec.y == sum((0..8).map(|i| th[i].mulk(x[i])))
    );
    // 3. a random matrix
    let mut gw = native_seal::oracle::G::new(&[77]);
    let wm: Vec<u64> = (0..64usize << m0).map(|i| if i >> m0 < m { gw.w() } else { 0 }).collect();
    let ip = |a: &[F]| sum(a.iter().zip(&wm).map(|(a, b)| a.mulk(*b)));
    let yt: Vec<F> = (0..ny)
        .map(|i| {
            let mut a = vec![F::ZERO; 64 << m0];
            form(&mut a, i, F::ONE);
            ip(&a)
        })
        .collect();
    let pv = |n: usize| F([wm[pad(n, 0)], wm[pad(n, 1)], wm[pad(n, 2)]]);
    let pads: Vec<F> = (0..np + ny).map(pv).collect();
    let val: Vec<F> = (0..3)
        .map(|k| {
            sum((32..1usize << nb).map(|b| {
                eb[b]
                    * sum((0..64).map(|i| {
                        li[i]
                            * sum((0..192)
                                .filter(|&j| {
                                    let p = &mt.ptr[k];
                                    mt.col[k][p[ix(j, i)] as usize..p[ix(j, i) + 1] as usize]
                                        .iter()
                                        .fold(0, |s, &c| s ^ wm[word(b, c as usize & 255)] >> (c >> 8) & 1)
                                        == 1
                                })
                                .map(|j| lj[j % 64] * lq[j / 64]))
                    }))
            }))
        })
        .collect();
    let gl = |k: usize, l: usize| {
        let mut a = vec![F::ZERO; 64 << m0];
        glue(&mut a, k, l, F::ONE);
        ip(&a)
    };
    let rest = ups * fr(&pads[np + 128..])
        + dot(&w, &pads)
        + sum((0..8).map(|i| th[i].mulk(wm[word(32, J_M + i)])))
        + sum((0..ln).map(|l| mu[l + 1] * gl(2, l) + th[8 + l] * gl(3, l)));
    let psi =
        sum((0..9)
            .map(|c| ys[c % 3] * sum((0..m).map(|r| pow(F::k(omega(r as u64)), sx[c / 3]).mulk(wm[at(r, 64 + c)])))));
    println!(
        "ring switch on a random matrix {:?}",
        [
            fr(&yt) == val[0] + lhi[0] * fr(&pads[np..]),
            fr(&yt[64..]) == val[1] + lhi[1] * fr(&pads[np + 64..]),
            fr(&yt[128..]) == val[2] + rest,
            ip(&am) == dot(&gam, &yt) + kap * psi
        ]
    );
}
