// Laconic encryption on the monomial tree, set for 2^27 indices. With the argument "time" it prints single-core times
// in place of the checks.
// Prototype: f64 norm tests, rounded-normal sampler, raw bits (uncoded, unpacked).
mod ring;
use ring::*;
use std::time::Instant;
const N: usize = 9;
const BE: u64 = 927000;
const SS: f64 = 7.2;
const SK: f64 = 3.19;
const SD: f64 = 4.35e10;
const D0: u64 = 660999999;
const DJ: u64 = 135;
const DD: u64 = 15599999999;
const UO: f64 = 3.7977;
const US: f64 = 2.1775;
type V = Vec<P>;
type C = (f64, f64);
fn nt(r: &Rq, mut v: V) -> V {
    for x in v.iter_mut() {
        r.ntt(x)
    }
    v
}
fn it(r: &Rq, mut v: V) -> V {
    for x in v.iter_mut() {
        r.intt(x)
    }
    v
}
fn mv(r: &Rq, a: &[V], x: &[P]) -> V {
    a.iter().map(|w| r.dot(w, x)).collect()
}
fn tr(a: &[V]) -> Vec<V> {
    (0..a[0].len()).map(|j| a.iter().map(|x| x[j]).collect()).collect()
}
fn below(x: &mut Xof, m: u64) -> u64 {
    let k = m.next_power_of_two() - 1;
    loop {
        let v = x.u64() & k;
        if v < m {
            return v;
        }
    }
}
fn fft(a: &mut [C], tb: &[C]) {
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
fn norms(h: &[Vec<[i64; D]>], tb: &[C]) -> (f64, f64) {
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
fn interp(r: &Rq, kids: &[(usize, V)], y0: &V) -> Vec<V> {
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
fn ser(k: &[(usize, V)]) -> Vec<u8> {
    let mut o = vec![];
    for (a, y) in k {
        o.extend((*a as u16).to_le_bytes());
        for x in y.iter().flatten() {
            o.extend(&x.to_le_bytes()[..6])
        }
    }
    o
}
struct Nd {
    y: V,
    v: V,
    lam: V,
    salt: u16,
    n: [f64; 4],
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
fn node(r: &Rq, bm: &[V], l: u8, kids: &[(usize, V)], u: usize, prog: Option<V>, tb: &[C]) -> Nd {
    let b = (r.q + BE - 1) / BE;
    let s = ser(kids);
    let y0 = prog.unwrap_or_else(|| Xof::new("dummy", &[&[l], &s]).unif(r, N));
    let a = interp(r, kids, &y0);
    let pv = (N * D * 511) as f64 * ((BE * BE + 1) as f64) / 4.0;
    let pl = (N * D * 511) as f64 * ((b * b) as f64) / 4.0;
    for salt in 0u16..512 {
        let mut x = Xof::new("coin", &[&[l], &s, &salt.to_le_bytes()]);
        let mut w = a[a.len() - 1].clone();
        let (mut hi, mut lo) = (vec![], vec![]);
        for i in (0..a.len() - 1).rev() {
            let wc = it(r, w);
            let (mut h, mut o) = (vec![[0i64; D]; N], vec![[0i64; D]; N]);
            let mut hp = vec![[0u64; D]; N];
            for c in 0..N {
                for j in 0..D {
                    let v = wc[c][j] as i64 - if below(&mut x, r.q) < wc[c][j] { r.q as i64 } else { 0 };
                    let f = v.rem_euclid(b as i64);
                    let t = v.div_euclid(b as i64) + ((below(&mut x, b) as i64) < f) as i64;
                    h[c][j] = t;
                    o[c][j] = v - t * b as i64;
                    hp[c][j] = r.lift(t)
                }
            }
            w = mv(r, bm, &nt(r, hp));
            for c in 0..N {
                r.padd(&mut w[c], &a[i][c])
            }
            hi.push(h);
            lo.push(o)
        }
        hi.reverse();
        lo.reverse();
        let (p, q) = (norms(&hi, tb), norms(&lo, tb));
        let n = [p.0 / pv, p.1 / pv, q.0 / pl, q.1 / pl];
        if n[0] <= UO && n[2] <= UO && n[1] <= US && n[3] <= US {
            return Nd { y: w, v: horner(r, &hi, u, 0), lam: horner(r, &lo, u, 1), salt, n };
        }
    }
    panic!()
}
fn blk(r: &Rq, bc: &[V], s: &V, u: usize) -> V {
    let b = (r.q + BE - 1) / BE;
    let mut c = mv(r, bc, s);
    for k in 0..D {
        let m = r.mul(b, r.pw[u * r.ex[k] % 512]);
        for i in 0..N {
            c[i][k] = r.sub(c[i][k], r.mul(m, s[i][k]))
        }
    }
    c
}
// dithered rounding to cells of odd length; replaces v by the reconstruction
fn rnd(r: &Rq, v: &mut V, dl: u64, x: &mut Xof) {
    let mut n = (r.q + dl - 1) / dl;
    n += 1 - n % 2;
    let ex = n * dl - r.q;
    let c2 = ex.min(dl - 1);
    let (l1, l2) = (dl - (ex - c2), dl - c2);
    let b1 = (n - 2) * dl;
    for p in v.iter_mut() {
        for c in p.iter_mut() {
            let d = below(x, r.q);
            let y = r.add(*c, d);
            let m = if y < b1 {
                y / dl * dl + dl / 2
            } else if y < b1 + l1 {
                b1 + l1 / 2
            } else {
                b1 + l1 + l2 / 2
            };
            *c = r.sub(m, d)
        }
    }
}
fn main() {
    let r = &Rq::new(40.7);
    let time = std::env::args().nth(1).as_deref() == Some("time");
    let tb: Vec<C> = (0..512)
        .map(|i| {
            let (s, c) = (std::f64::consts::PI * i as f64 / 256.0).sin_cos();
            (c, s)
        })
        .collect();
    let mut x = Xof::new("t", &[]);
    let mat = |x: &mut Xof| -> Vec<V> { (0..N).map(|_| x.unif(r, N)).collect() };
    let a0 = mat(&mut x);
    let bs: Vec<Vec<V>> = (0..3).map(|_| mat(&mut x)).collect();
    let bc: Vec<Vec<V>> = bs.iter().map(|b| tr(b)).collect();
    let ac = tr(&a0);
    let r1 = nt(r, x.gauss(r, N, SK));
    let mut pk = mv(r, &a0, &r1);
    let r0 = nt(r, x.gauss(r, N, SK));
    for c in 0..N {
        r.padd(&mut pk[c], &r0[c])
    }
    // d children per node; the siblings of the path are random (mode 0), equal to the child on the path (mode 1) or
    // zero (mode 2)
    // the last ciphertext of each run goes to the next index and is decrypted with the key and witness of u; with 512
    // equal children that index holds the same key
    for (d, mode) in [(512, 0), (511, 0), (256, 0), (64, 0), (1, 0), (512, 1), (511, 1), (511, 2)] {
        let u = [(x.u64() % 512) as usize, (x.u64() % 512) as usize, (x.u64() % 512) as usize];
        let mut y = pk.clone();
        let mut vs = vec![];
        let t0 = Instant::now();
        let mut mx = [0f64; 4];
        let mut sl = 0;
        for l in (0..3).rev() {
            let mut k: Vec<(usize, V)> = (0..d)
                .map(|i| {
                    (
                        (u[l] + i) % 512,
                        if i == 0 {
                            y.clone()
                        } else if mode == 0 {
                            x.unif(r, N)
                        } else if mode == 1 {
                            y.clone()
                        } else {
                            vec![[0; D]; N]
                        },
                    )
                })
                .collect();
            k.sort_by_key(|a| a.0);
            let nd = node(r, &bs[l], l as u8, &k, u[l], None, &tb);
            let mut z = blk(r, &bs[l], &nd.v, u[l]);
            for c in 0..N {
                r.padd(&mut z[c], &y[c]);
                r.psub(&mut z[c], &nd.lam[c])
            }
            assert!(z == nd.y);
            for i in 0..4 {
                mx[i] = mx[i].max(nd.n[i])
            }
            sl += nd.salt;
            y = nd.y;
            vs.insert(0, nd.v)
        }
        let tu = t0.elapsed();
        let (mut te, mut td) = (0.0, 0.0);
        let (mut er, mut va, mut ng) = (0, 0.0, 0);
        let ne = 400;
        for i in 0..=ne {
            let mut uu = u;
            if i == ne {
                uu[2] = (u[2] + 1) % 512
            }
            let m: Vec<u64> = (0..D).map(|_| x.u64() & 1).collect();
            let t0 = Instant::now();
            let s = nt(r, x.gauss(r, N, SS));
            let fin = |c: V, w: f64, dl: u64, x: &mut Xof| {
                let mut c = it(r, c);
                let e = x.gauss(r, c.len(), w);
                for j in 0..c.len() {
                    r.padd(&mut c[j], &e[j])
                }
                rnd(r, &mut c, dl, x);
                c
            };
            let c0 = fin(mv(r, &ac, &s), SS, D0, &mut x);
            let cj: Vec<V> = (0..3).map(|l| fin(blk(r, &bc[l], &s, uu[l]), SS, DJ, &mut x)).collect();
            let mut mm = [0; D];
            for j in 0..D {
                mm[j] = m[j] * (r.q / 2)
            }
            r.ntt(&mut mm);
            let mut dd = r.dot(&s, &y);
            r.padd(&mut dd, &mm);
            let dd = fin(vec![dd], SD, DD, &mut x);
            te += t0.elapsed().as_secs_f64();
            let t0 = Instant::now();
            let mut a = r.dot(&nt(r, c0), &r1);
            for (l, c) in cj.into_iter().enumerate() {
                r.padd(&mut a, &r.dot(&nt(r, c), &vs[l]))
            }
            r.intt(&mut a);
            let mut o = dd[0];
            r.psub(&mut o, &a);
            td += t0.elapsed().as_secs_f64();
            for j in 0..D {
                let e = r.cen(r.sub(o[j], m[j] * (r.q / 2))) as f64 / r.q as f64;
                let w = (e.abs() >= 0.25) as usize;
                if i == ne {
                    ng += w
                } else {
                    er += w;
                    va += e * e
                }
            }
        }
        if time {
            println!(
                "children {} mode {}: path of three nodes {:.2} s, encrypt {:.2} ms, decrypt {:.2} ms",
                d,
                mode,
                tu.as_secs_f64(),
                te * 1e3 / 401.0,
                td * 1e3 / 401.0
            );
            continue;
        }
        println!(
            "children {} mode {}: retries {}, norms/proxy {:.2?} (bounds {} {}), raw bit errors {} of {}, q/4 = {:.2} std, other index {} of 256 wrong",
            d,
            mode,
            sl,
            mx,
            UO,
            US,
            er,
            ne * D,
            0.25 / (va / (ne * D) as f64).sqrt(),
            ng
        )
    }
    if time {
        return;
    }
    // planted dummy: the value at an empty point is the planted vector
    for d in [0usize, 1, 7, 511] {
        let u = 5;
        let k: Vec<(usize, V)> = {
            let mut k: Vec<(usize, V)> = (1..=d).map(|i| ((u + i) % 512, x.unif(r, N))).collect();
            k.sort_by_key(|a| a.0);
            k
        };
        let om = x.unif(r, N);
        let ev = |a: &Vec<V>| -> V {
            let mut o = vec![[0; D]; N];
            for s in 0..D {
                let m = r.pw[u * r.ex[s] % 512];
                for c in 0..N {
                    let mut t = 0;
                    for z in a.iter().rev() {
                        t = r.add(r.mul(t, m), z[c][s])
                    }
                    o[c][s] = t
                }
            }
            o
        };
        let f0 = ev(&interp(r, &k, &vec![[0; D]; N]));
        let mut y0 = om.clone();
        for s in 0..D {
            let mut l0 = 1;
            for a in &k {
                let p = r.pw[a.0 * r.ex[s] % 512];
                l0 = r.mul(l0, r.mul(r.sub(p, r.pw[u * r.ex[s] % 512]), r.inv(p)))
            }
            let iv = r.inv(l0);
            for c in 0..N {
                y0[c][s] = r.mul(r.sub(om[c][s], f0[c][s]), iv)
            }
        }
        let nd = node(r, &bs[0], 0, &k, u, Some(y0), &tb);
        let mut z = blk(r, &bs[0], &nd.v, u);
        for c in 0..N {
            r.padd(&mut z[c], &om[c]);
            r.psub(&mut z[c], &nd.lam[c])
        }
        assert!(z == nd.y);
        println!("planted value, {} children: identity holds", d)
    }
}
