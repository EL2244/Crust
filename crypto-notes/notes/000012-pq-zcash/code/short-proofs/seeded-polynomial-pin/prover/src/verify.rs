//! The verifier, written once against the circuit builder in `cx`.
use crate::cx::*;
use crate::field::*;
pub fn tw(tag: u32, a: usize, b: usize) -> u32 {
    tag << 28 | (a as u32) << 16 | b as u32
}
#[inline(always)]
pub fn zr(n: usize) -> u32 {
    if n < 9 { 1 << n } else { 3 << (n - 9) }
}
pub fn lg(n: usize) -> u32 {
    n.next_power_of_two().trailing_zeros()
}
/// T[q][k]: word q of (tau^(b+1) s) = sum_k T[q][k] s_k
pub fn tmat(key: &[u64], nk: usize) -> Vec<[u64; 10]> {
    let mx = |p: &[u64]| -> Vec<[u64; 10]> {
        (0..9)
            .map(|i| {
                std::array::from_fn(|k| {
                    if k < 9 { (0..9).fold(0, |m, a| if zr(a + k) >> i & 1 == 1 { m ^ p[a] } else { m }) } else { 0 }
                })
            })
            .collect()
    };
    let mut p = key.to_vec();
    let mut o = vec![];
    while o.len() < nk {
        let m = mx(&p);
        p = m.iter().map(|r| (0..9).fold(0, |s, k| s ^ kmul(r[k], key[k]))).collect();
        o.extend(m);
    }
    o
}
pub struct Obj {
    pub c: u32,
    pub x: [u32; 8],
    pub pf: Vec<u32>,
}
pub struct Claims {
    pub pt: [Vec<Lf>; 2],
    pub vk: [Lf; 2],
    pub x: [Lf; 2],
}
struct Tr<'a> {
    p: &'a [u32],
    i: usize,
    next: usize,
    step: usize,
}
impl<'a> Tr<'a> {
    fn take(&mut self, n: usize) -> &'a [u32] {
        self.i += n;
        &self.p[self.i - n..self.i]
    }
    /// absorb n words; returns their positions and the position of the new chaining value
    fn ab(&mut self, c: &mut Cx, n: usize, g: u32, hi: u32, last: bool) -> (Vec<usize>, usize) {
        let d = self.take(n);
        let nn = self.take(1)[0];
        let mut ix = vec![];
        let nc = (n + 15) / 16;
        for (i, ch) in d.chunks(16).enumerate() {
            let o = self.next;
            c.w[o + 8..][..ch.len()].copy_from_slice(ch);
            ix.extend(o + 8..o + 8 + ch.len());
            c.zeros(o + 8 + ch.len(), o + 24);
            let e = i + 1 == nc;
            if e {
                c.w[o + 24] = nn;
                c.tweak(o, tw(1, 0, self.step), None);
            } else {
                c.tweak(o, tw(1, 0, self.step), Some(&Lf::z()));
            }
            self.step += 1;
            self.next = if e && last { c.alloc(8) } else { c.inst() };
            c.run(o, self.next as u32, if e { hi } else { NO }, true);
        }
        if g > 0 {
            let z = c.bits(self.next + 7, 32 - g as usize, g as usize, |i| F::k(1 << i));
            c.zero(&z);
        }
        (ix, self.next)
    }
    fn el(&mut self, c: &mut Cx, n: usize, g: u32) -> (Vec<Lf>, Lf) {
        let (ix, cv) = self.ab(c, 4 * n, g, NO, false);
        ((0..n).map(|i| c.f(ix[4 * i])).collect(), c.f(cv))
    }
}
fn mround(c: &mut Cx, cl: &Lf, m: &[Lf], s: &Lf) -> Lf {
    let s2 = c.frob(s, 1);
    if m.len() == 2 {
        return c.dotc(&[(cl, s), (&m[1], &s2)], &m[0], 4);
    }
    let u = c.dotc(&[(&m[2], s)], cl, 4);
    let s4 = c.frob(s, 2);
    c.dotc(&[(&m[1], s), (&u, &s2), (&m[3], &s4)], &m[0], 4)
}
fn prod(c: &mut Cx, v: &[Lf]) -> Lf {
    let mut p = v[0].clone();
    for x in &v[1..] {
        p = c.mul(&p, x);
    }
    p
}
fn ip(c: &mut Cx, a: &[Lf], b: &[Lf], l: &Lf) -> Lf {
    let p: Vec<_> = a.iter().zip(b).collect();
    c.dotc(&p, l, 4)
}
pub fn plen(s: &Shape) -> usize {
    let r = |v: Vec<usize>| v.iter().map(|r| 8 * r - 7).sum::<usize>();
    26 + 2 * s.kk()
        + 1
        + 4 * (s.nc() + 1)
        + 1
        + 68 * (s.nir() + 8)
        + r(s.ry())
        + 35
        + r(s.rw())
        + 13
        + 51
        + 4 * (s.h + 4)
        + 1
        + s.k2()
        + 1
        + s.t * (2 * (9 + s.nk()) + 16 * s.depth())
}
pub fn geps(s: &Shape) -> u32 {
    lg(4 * s.dm())
}
pub fn gzeta(s: &Shape) -> u32 {
    lg(2 * s.rho + s.kk() / s.mu + 4)
}
/// digits (low first), point index, and false if the bits are rejected
pub fn posn(s: &Shape, cv: &[u32], j: usize) -> (Vec<usize>, u64, bool) {
    let g =
        |o: usize, n: usize| (0..n).fold(0usize, |m, i| m | ((cv[(o + i) / 32] >> ((o + i) % 32) & 1) as usize) << i);
    let mut o = j * s.qbits();
    let ix = (j << s.qbits() | g(o, s.qbits())) as u64;
    let p = tb().gam[..243].iter().position(|x| *x as usize == g(o, 8));
    let mut ok = p.is_some();
    let mut d: Vec<usize> = (0..5).map(|l| p.unwrap_or(0) / 3usize.pow(l) % 3).collect();
    o += 8;
    for u in &s.up {
        let (b, l, n) = grp(*u);
        let v = g(o, b);
        ok &= v < n;
        d.push(v % 3);
        if l == 2 {
            d.push(v / 3);
        }
        o += b;
    }
    (d, ix, ok)
}
pub fn verify(c: &mut Cx, s: &Shape, vk: &[u32; 8], ob: &Obj) -> Claims {
    let t = tb();
    assert_eq!(ob.pf.len(), plen(s));
    let (w, mu, nk, nir) = (s.w, s.mu, s.nk(), s.nir());
    c.part("header");
    let nh = 16 + 8 * s.t + 19;
    let hc: Vec<usize> = (0..1 + (nh - 24 + 15) / 16).map(|_| c.inst()).collect();
    let hp = |i: usize| if i < 24 { hc[0] + i } else { hc[1 + (i - 24) / 16] + 8 + (i - 24) % 16 };
    let mut tr = Tr { p: &ob.pf, i: 0, next: c.inst(), step: 0 };
    let cv0 = tr.next;
    let d = tr.take(8);
    c.w[cv0..cv0 + 8].copy_from_slice(d);
    let key = tr.take(18);
    for (i, x) in vk.iter().chain(&ob.x).enumerate() {
        c.w[hp(i)] = *x;
    }
    for (i, x) in key.iter().chain([&ob.c]).enumerate() {
        c.w[hp(16 + 8 * s.t + i)] = *x;
    }
    c.zeros(hp(nh - 1) + 1, hc[hc.len() - 1] + 24);
    let cb = c.bit(hp(nh - 1), 0);
    let cr = c.raw(hp(nh - 1), 1);
    c.eq(&cb, &cr);
    let px: Vec<Lf> = (0..4).map(|i| c.f(hp(4 * i))).collect();
    let one = c.cst(F::I);
    c.part("seeds");
    let mut sd = vec![];
    for n in 0..(s.rho + 3) / 4 {
        let o = c.inst();
        c.w.copy_within(cv0..cv0 + 8, o);
        for i in [0, 4] {
            let (a, b) = (c.f(o + i), c.f(cv0 + i));
            c.eq(&a, &b);
        }
        c.zeros(o + 8, o + 24);
        c.tweak(o, tw(5, 0, n), Some(&Lf::z()));
        let e = c.alloc(16);
        c.run(o, e as u32, e as u32 + 8, true);
        for i in 0..8 {
            sd.push(c.k(e + 2 * i));
        }
    }
    c.part("g");
    let (ix, cv) = tr.ab(c, 2 * s.kk(), geps(s), NO, false);
    let g: Vec<Lf> = (0..s.kk()).map(|i| c.k(ix[2 * i])).collect();
    let ep = c.f(cv);
    let mut pt = vec![cb];
    for i in 0..5 {
        pt.push(c.frob(&ep, 2 * i));
    }
    c.part("acc");
    let e = c.alloc(8);
    let (ix, cv) = tr.ab(c, 4 * (s.nc() + 1), 16, e as u32, false);
    let acc: Vec<Lf> = (0..=s.nc()).map(|i| c.f(ix[4 * i])).collect();
    let (t1, t2) = (c.f(cv), c.f(e));
    let mut tau: Vec<Lf> = (0..nir).map(|i| c.frob(&t1, 2 * i)).collect();
    pt.extend(tau.clone());
    for i in 0..8 {
        pt.push(c.frob(&t2, 2 * i));
    }
    let mut cl = c.fold([vec![one.clone()], px.clone(), acc.clone()].concat(), &tau, &R3, 2);
    c.part("layers");
    let mut tw5: Vec<Vec<Lf>> = vec![];
    let mut ss = vec![];
    for p in 0..4 {
        for i in 0..nir {
            let (q, r) = tr.el(c, 4, 2);
            let (r2, r4, u2) = (c.frob(&r, 1), c.frob(&r, 2), c.frob(&tau[i], 1));
            let u = c.dotc(&[(&q[2], &r)], &q[1], 4);
            cl = c.dotc(&[(&q[0], &r), (&u, &r2), (&q[0].a(&q[1]).a(&q[2]), &tau[i]), (&q[3], &r4.a(&u2))], &cl, 4);
            pt.push(r.clone());
            tau[i] = r;
        }
        let mut sv = vec![];
        for _ in 0..7 {
            let (m, r) = tr.el(c, 4, 2);
            cl = mround(c, &cl, &m, &r);
            sv.push(r);
        }
        pt.extend(sv.clone());
        if p > 0 {
            ss.push(prod(c, &sv));
        }
        let (m, al) = tr.el(c, 4, 2);
        let a = c.pows(&al, 5, 4);
        pt.push(al);
        tw5.push((0..4).map(|i| a[i + 1].a(&m[i ^ 1])).collect());
        let f = &tw5[p];
        cl = c.dotc(&[(&m[0], &f[0]), (&m[1], &a[2]), (&m[2], &f[2]), (&m[3], &a[4])], &cl, 4);
    }
    c.part("lincheck");
    let ry = s.ry();
    let mut y = vec![];
    for &q in &ry {
        let (m, r) = tr.el(c, 2 * q - 2, 2);
        cl = mround(c, &cl, &m, &r);
        y.push(r);
    }
    pt.extend(y.clone());
    let mut v80 = vec![Lf::z(); 80];
    let mut kp = one.clone();
    for p in (0..4).rev() {
        let k2 = c.frob(&kp, 1);
        for i in 0..5 {
            let x = if i == 4 {
                k2.clone()
            } else if p == 3 {
                tw5[p][i].clone()
            } else {
                c.mul(&tw5[p][i], &k2)
            };
            for a in 0..4 {
                v80[20 * p + 4 * i + a] = x.s(F::n(1 << (32 * a)));
            }
        }
        if p == 3 {
            kp = ss[2].clone();
        } else if p > 0 {
            kp = c.mul(&kp, &ss[p - 1]);
        }
    }
    let eb = c.mono(&y[..4], &ry, 36);
    let traw = (0..32).fold(Lf::z(), |m, v| m.a(&eb[35 - v].s(F::k(1 << v))));
    let ht = c.fold(v80, &y[4..], &ry[4..], 1);
    c.part("ring");
    let (e1, r1) = tr.el(c, 4, 2);
    let v = (0..4).fold(Lf::z(), |m, q| m.a(&c.frob(&e1[q], 8 * q)));
    let p1 = c.pows(&r1, 4, 4);
    let v1 = ip(c, &e1[1..], &p1[1..], &e1[0]);
    let (e2, r2) = tr.el(c, 3, 2);
    let p2 = c.pows(&r2, 4, 4);
    let l = (0..3).fold(v1, |m, q| m.a(&c.frob(&e2[q], 2 * q + 2)));
    let v2 = ip(c, &e2, &p2[1..], &l);
    let (e3, r3) = tr.el(c, 1, 2);
    let kap = c.frob(&r3, 1);
    pt.push(kap.clone());
    c.part("rows+gadget");
    let rw = s.rw();
    let nr = rw.len();
    let zm: Vec<_> = rw.iter().map(|q| tr.el(c, 2 * q - 2, 2)).collect();
    let (ee, b) = tr.el(c, 3, 2);
    let um: Vec<_> = (0..3).map(|_| tr.el(c, 4, 2)).collect();
    let (hh, ze) = tr.el(c, s.h + 4, gzeta(s));
    let (z, u): (Vec<Lf>, Vec<Lf>) =
        (zm.iter().map(|x| x.1.clone()).collect(), um.iter().map(|x| x.1.clone()).collect());
    pt.extend(z.clone());
    pt.push(b.clone());
    pt.extend(u.clone());
    pt.push(ze.clone());
    assert_eq!(pt.len(), s.nc());
    let hn = &hh[s.h + 1..];
    let om = c.dotc(&[(&ht, &traw)], &hn[0], 4);
    let x = c.dotc(&[(&om, &v)], &cl, 4);
    let l = c.frob(&e3[0], 1).a(&v2);
    cl = c.dotc(&[(&e3[0], &r3), (&x, &kap)], &l, 4);
    for (m, r) in &zm {
        cl = mround(c, &cl, m, r);
    }
    let b2 = c.frob(&b, 1);
    let x = c.dotc(&[(&ee[2], &b)], &ee[1], 4);
    cl = c.dotc(&[(&cl, &b), (&x, &b2)], &ee[0], 4);
    for (m, r) in &um {
        cl = mround(c, &cl, m, r);
    }
    let n1: usize = rw[3..].iter().product();
    let zt = [c.mono(&z[..3], &rw, 27), c.mono(&z[3..], &rw[3..], n1), c.mono(&u, &R3, 27)];
    let yt = [c.mono(&y[4..7], &rw, 27), c.mono(&y[7..4 + nr], &rw[3..], n1), c.mono(&y[4 + nr..7 + nr], &R3, 27)];
    let eh = c.mono(&y[7 + nr..], &ry[7 + nr..], s.h);
    let mut bt = vec![];
    for q in 0..32 {
        let n = 128 - q;
        let mut f = vec![(0..32).fold(Lf::z(), |m, v| m.a(&c.frob(&eb[v], n).s(F::k(t.dual[v]))))];
        for i in 0..3 {
            let k = yt[i].len();
            let a: Vec<Lf> = yt[i].iter().rev().map(|x| c.frob(x, n)).collect();
            let l = a[0].a(&zt[i][k - 1]);
            f.push(ip(c, &a[1..k - 1], &zt[i][1..], &l));
        }
        let a: Vec<Lf> = eh[1..].iter().map(|x| c.frob(x, n)).collect();
        f.push(ip(c, &a, &hh[2..], &hh[1]));
        bt.push(prod(c, &f));
    }
    for (h, p) in [(8, &p1), (2, &p2)] {
        bt = (0..h)
            .map(|q| {
                let a: Vec<Lf> = (1..4).map(|i| c.frob(&p[i], 128 - q)).collect();
                let o: Vec<Lf> = (1..4).map(|i| bt[q + i * h].clone()).collect();
                ip(c, &a, &o, &bt[q])
            })
            .collect();
    }
    let x = c.dotc(&[(&bt[1], &r3)], &bt[0], 4);
    c.tag = "final claim";
    c.gate(&[(&x, &b), (&hn[1], &hh[0]), (&hn[2], &hh[1])], &cl, true);
    c.part("g2");
    let zp = c.pows(&ze, s.h + 4, 4);
    let val = ip(c, &hn[1..], &zp[1..], &hn[0]);
    pt.push(val);
    let d = c.frob(&ze, 64).a(&ze);
    let i = c.cell(d.v.inv(), 4);
    c.tag = "zeta in K";
    c.gate(&[(&d, &i)], &one, true);
    let (ix, cv) = tr.ab(c, s.k2(), s.z, NO, true);
    let g2: Vec<Lf> = ix.iter().map(|o| c.b(*o)).collect();
    let df: Vec<Lf> = (0..s.h + 4)
        .map(|a| if a <= s.h { g2[a * mu + mu - 1].a(&hh[a]) } else { g2[a * mu + mu - 1].clone() })
        .collect();
    let p: Vec<_> = df[1..].iter().zip(&zp[1..]).collect();
    c.tag = "zeta check";
    c.gate(&p, &df[0], true);
    c.part("tables");
    let mut ln = Lane::default();
    let kv: Vec<u64> = key.chunks(2).map(|x| x[0] as u64 | (x[1] as u64) << 32).collect();
    let tm = tmat(&kv, nk);
    let mut tp: Vec<Vec<Lf>> = vec![vec![], (0..9).map(|i| c.k(hp(16 + 8 * s.t + 2 * i))).collect()];
    for n in 2..=(nk + 8) / 9 {
        let x = (0..9)
            .map(|i| {
                if n % 2 == 0 {
                    (0..9)
                        .fold(Lf::z(), |m, a| if zr(2 * a) >> i & 1 == 1 { m.a(&c.frob(&tp[n / 2][a], 1)) } else { m })
                } else {
                    let a: Vec<Lf> = (0..9)
                        .map(|k| (0..9).fold(Lf::z(), |m, a| if zr(a + k) >> i & 1 == 1 { m.a(&tp[1][a]) } else { m }))
                        .collect();
                    let p: Vec<_> = a.iter().zip(&tp[n - 1]).collect();
                    c.dotc(&p, &Lf::z(), 2)
                }
            })
            .collect();
        tp.push(x);
    }
    macro_rules! two {
        ($d:expr,$v:expr) => {
            for x in $v {
                let y = c.frob(x, 32);
                $d[0].push(c.form(x));
                $d[1].push(c.form(&y));
            }
        };
    }
    two!(ln.tb, tp.iter().flatten());
    let na = (w + 23) / 16;
    let mut ap = vec![];
    for j in 0..s.rho {
        let a = c.pows(&sd[2 * j + 1], na.max(16), 2);
        let a1: Vec<Lf> = a[..na].iter().map(|x| c.frob(x, 4)).collect();
        ln.y.push(c.form(&sd[2 * j]));
        ln.a0.extend(c.forms(&a[..16]));
        ln.a1.extend(c.forms(&a1));
        ap.push((0..w + 8).map(|i| kmul(a[i % 16].v.lo(), a1[i / 16].v.lo())).collect::<Vec<_>>());
    }
    ln.g = c.forms(&g);
    ln.g2 = c.forms(&g2);
    ln.r0 = c.forms(&zt[0]);
    ln.r1 = c.forms(&zt[1]);
    let rb: Vec<Lf> = (0..8).map(|a| [&b, &b2][a / 4].s(t.th[a % 4])).collect();
    ln.rb = c.forms(&rb);
    let rh: Vec<F> = (0..w).map(|i| zt[0][i % 27].v * zt[1][i / 27].v).chain(rb.iter().map(|x| x.v)).collect();
    let zi = zdec(ze.v);
    let cvw = c.w[cv..cv + 8].to_vec();
    let qb = s.qbits();
    let dp = s.depth();
    let nx = (s.kk().max(s.k2()) + 26) / 27;
    c.part("openings");
    for j in 0..s.t {
        let (dg, _, _) = posn(s, &cvw, j);
        let o = c.alloc(1);
        c.w[o] = dg.iter().rev().fold(0, |m, d| m << 2 | *d as u32);
        let e: Vec<[Lf; 2]> = (0..dp).map(|l| [c.bit(o, 2 * l), c.bit(o, 2 * l + 1)]).collect();
        c.tag = "digits";
        let ee: Vec<Lf> = (0..dp).map(|l| e[l][0].s(F::k(1 << l))).collect();
        let p: Vec<_> = (0..dp).map(|l| (&ee[l], &e[l][1])).collect();
        c.gate(&p, &Lf::z(), true);
        let gm = |n: usize| F::k(enc(t.gam[n] as u64) ^ 1);
        let fa: Vec<Lf> = (0..5)
            .map(|l| {
                let n = 3usize.pow(l as u32);
                one.a(&e[l][0].s(gm(n))).a(&e[l][1].s(gm(2 * n)))
            })
            .collect();
        let mut p = fa[0].clone();
        for l in 1..4 {
            p = c.dotc(&[(&p, &fa[l])], &Lf::z(), 1);
        }
        let by = c.bits(cv, j * qb, 8, |i| F::k(t.c[i]));
        c.gate(&[(&p, &fa[4])], &by, true);
        let (mut bo, mut l) = (j * qb + 8, 5);
        let k = F::k;
        for u in &s.up {
            let (nb, nl, _) = grp(*u);
            let v = c.bits(cv, bo, nb, |i| k(1 << i)).a(&e[l][0]).a(&e[l][1].s(k(2)));
            if nl == 1 {
                c.zero(&v);
            } else {
                let f = &e[l + 1];
                c.gate(
                    &[(&e[l][0], &f[0].s(k(6))), (&e[l][1], &f[0].s(k(4)).a(&f[1].s(k(12))))],
                    &v.a(&f[0].s(k(3))).a(&f[1].s(k(6))),
                    true,
                );
            }
            bo += nb;
            l += nl;
        }
        let x = c.bits(cv, j * qb, qb, |i| k(t.c[i])).a(&c.cst(k(enc((j << qb) as u64))));
        c.tag = "tree";
        let lf = tr.take(2 * (9 + nk));
        let mut o0 = c.inst();
        let mut pos = vec![];
        let mut i = 0;
        let mut st = 0;
        let tk = c.bits(o, 0, 2 * dp, |i| k(1 << i));
        while i < lf.len() {
            let a = if st == 0 { 0 } else { 8 };
            let n = (lf.len() - i).min(24 - a);
            c.w[o0 + a..][..n].copy_from_slice(&lf[i..i + n]);
            pos.extend(o0 + a..o0 + a + n);
            c.zeros(o0 + a + n, o0 + 24);
            i += n;
            c.tweak(o0, tw(2, st, j), Some(&tk));
            st += 1;
            let nx = if i < lf.len() { c.inst() } else { c.alloc(8) };
            c.run(o0, nx as u32, NO, true);
            o0 = nx;
        }
        for l in 0..dp {
            let n = c.inst();
            let sb = tr.take(16);
            let mut q = 0;
            for a in 0..3 {
                if a == dg[l] {
                    c.w.copy_within(o0..o0 + 8, n + 8 * a);
                } else {
                    c.w[n + 8 * a..][..8].copy_from_slice(&sb[q..q + 8]);
                    q += 8;
                }
            }
            for h in [0, 4] {
                let (d, a0, a1, a2) = (c.f(o0 + h), c.f(n + h), c.f(n + 8 + h), c.f(n + 16 + h));
                c.gate(&[(&e[l][0], &a0.a(&a1)), (&e[l][1], &a0.a(&a2))], &d.a(&a0), true);
            }
            let tk = c.bits(o, 2 * l + 2, 2 * (dp - l - 1), |i| k(1 << i));
            c.tweak(n, tw(3, l, j), Some(&tk));
            o0 = if l + 1 < dp { c.alloc(8) } else { hp(16 + 8 * j) };
            c.run(n, o0 as u32, NO, true);
        }
        let lw: Vec<Lf> = (0..9 + nk).map(|q| c.k(pos[2 * q])).collect();
        two!(ln.sl, &lw[..9]);
        two!(ln.y1, &lw[9..]);
        let uk: Vec<u64> =
            (0..nk).map(|q| (0..9).fold(lw[9 + q].v.lo(), |m, a| m ^ kmul(tm[q][a], lw[a].v.lo()))).collect();
        let uu: Vec<u64> = uk.iter().flat_map(|x| comps(*x)).collect();
        let x0 = c.pows(&x, 28, 1);
        let x1 = c.pows(&x0[27], nx, 1);
        ln.x0.extend(c.forms(&x0[..27]));
        ln.x1.extend(c.forms(&x1));
        let xv = x.v.lo();
        let ev = |p: &mut dyn DoubleEndedIterator<Item = u64>| p.rev().fold(0, |m, a| kmul(m, xv) ^ a);
        c.tag = "pin";
        ln.gp.push(c.gate(&[], &Lf::z(), false));
        let pv = ev(&mut (0..s.rho).map(|j| kmul(sd[2 * j].v.lo(), kdot(&ap[j], &uu))));
        c.req(pv ^ uk[nk - 1] == ev(&mut g.iter().map(|a| a.v.lo())));
        let mut a = Wide::z();
        for i in 0..w + 8 {
            a.mack(rh[i], uu[i]);
        }
        let vs = c.cell(a.red(), 4);
        ln.gr.push(c.gate(&[], &vs, false));
        let xr: Vec<Lf> = x0[1..mu].iter().rev().cloned().collect();
        let uh = ip(c, &zt[2][1..mu - 1], &xr[1..], &xr[0].a(&zt[2][mu - 1]));
        let dw = zi.ap(&(vs.v * uh.v).u().to_le_bytes()).ws();
        let ca: Vec<Lf> = (0..4).map(|a| c.cell(k(enc(dw[a] as u64)), 1)).collect();
        c.tag = "g2 query";
        c.gate(&[(&vs, &uh), (&ca[1], &zp[1]), (&ca[2], &zp[2]), (&ca[3], &zp[3])], &ca[0], true);
        let xm = c.pows(&x0[mu], 4, 1);
        ln.gg.push(c.gate(&[(&ca[1], &xm[1]), (&ca[2], &xm[2]), (&ca[3], &xm[3])], &ca[0], false));
        c.req((0..4).fold(F::O, |m, a| m + ca[a].v * xm[a].v).lo() == ev(&mut g2.iter().map(|a| a.v.lo())));
        c.n.lane += 9 * nk + s.rho * (w + 10) + s.kk() + s.k2() + 2 * (w + 8);
        ln.u.extend(uu);
    }
    c.part("root");
    for i in 0..hc.len() {
        c.tweak(hc[i], tw(4, 0, i), Some(&Lf::z()));
        let l = i + 1 == hc.len();
        c.run(hc[i], if l { cv0 } else { hc[i + 1] } as u32, NO, !l);
    }
    c.part("end");
    ln.sh = Some(s.clone());
    c.lanes.push(ln);
    Claims { pt: [pt, acc], vk: [px[0].clone(), px[1].clone()], x: [px[2].clone(), px[3].clone()] }
}
pub fn kdot(a: &[u64], b: &[u64]) -> u64 {
    let mut s = F::O;
    for (x, y) in a.iter().zip(b) {
        s += F(kwide(*x, *y));
    }
    kred(s.0)
}
/// F -> 4 coordinate words in the basis c_v zeta^a
pub fn zdec(z: F) -> Lin {
    let r: Vec<u128> = (0..128).map(|i| z.pow(i / 32).mulk(tb().c[i % 32]).u()).collect();
    Lin::new(&inv2(&r).unwrap_or(vec![0; 128]).iter().map(|x| F::n(*x)).collect::<Vec<_>>())
}
