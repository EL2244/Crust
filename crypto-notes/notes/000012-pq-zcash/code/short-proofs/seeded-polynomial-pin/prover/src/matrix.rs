//! the deferred polynomial M(point) and the weight machinery shared with the prover
use crate::b3::*;
use crate::cx::*;
use crate::field::*;
use crate::verify::zr;
pub struct Pk {
    pub s: Shape,
    pub ci: [Circ; 2],
    pub vk: [u32; 8],
    pub ell: usize,
}
pub struct Pass {
    pub r: Vec<F>,
    pub s: Vec<F>,
    pub k: F,
    pub w: [Vec<F>; 2],
    pub al: [F; 2],
}
impl Pass {
    pub fn new(r: &[F], s: &[F], a: F) -> Pass {
        let a2 = a.sq();
        let f = |kind, x: F| {
            let mut t = tens(s, &R3, kind, x, NS);
            t.extend_from_within(..);
            for e in &mut t[NS..] {
                *e = *e * a2;
            }
            t
        };
        Pass {
            r: r.to_vec(),
            s: s.to_vec(),
            k: s.iter().fold(F::I, |m, x| m * *x).sq(),
            w: [f(1, a), f(0, a2)],
            al: [a * a2, a2.sq()],
        }
    }
}
pub struct Top {
    pub et: Vec<F>,
    pub mon: Vec<F>,
    pub ec: Vec<F>,
    pub fac: [F; 2],
}
pub fn lag(nn: usize, ep: &[F]) -> Vec<F> {
    if nn == 3 {
        vec![F::I + ep[1], ep[1], ep[1] + ep[2]]
    } else {
        (0..4)
            .map(|i| {
                let a = F::k(enc(i));
                ep[3] + a * ep[2] + a.sq() * ep[1] + a.sq() * a + F::I
            })
            .chain([ep[4] + ep[1]])
            .collect()
    }
}
impl Top {
    pub fn new(pk: &Pk, pt: &[F]) -> Top {
        let n = pk.s.nir();
        let nq = 2 * pk.ell * pk.s.dm() + 5;
        let mut ep = vec![F::I];
        for x in &pt[1..6] {
            let h = ep.len();
            let mut p = *x;
            for _ in 0..3 {
                for j in 0..h {
                    if ep.len() < nq {
                        let v = ep[j] * p;
                        ep.push(v);
                    }
                }
                p = p * *x;
            }
        }
        let mut ec = vec![F::I];
        ec.extend(lag(2 * pk.ell.max(1) + 1, &ep));
        ec.resize(8, F::O);
        ec.extend(ep);
        Top {
            et: tens(&pt[6..6 + n], &R3, 2, F::I, 1 << 20),
            mon: tens(&pt[6 + n..14 + n], &R3, 0, F::I, G0 + 3280),
            ec,
            fac: [F::I + pt[0], pt[0]],
        }
    }
    pub fn gw(&self, ci: &Circ, f: F) -> Vec<F> {
        let n = self.et.len();
        let mut o = Vec::with_capacity(ci.ng as usize);
        let mut m = f;
        for g in 0..ci.ng as usize {
            if g % n == 0 {
                m = f * self.mon[g / n];
            }
            o.push(self.et[g % n] * m);
        }
        o
    }
    pub fn om0(&self) -> Vec<F> {
        let d = dag();
        let mut om = vec![F::O; d.n];
        for x in 0..NX {
            if d.n4[x] != NO {
                om[NB + 3 * NX + x] = self.mon[G0 + d.n4[x] as usize];
            }
        }
        om
    }
}
/// (one~, sel_lo~, sel_hi~) * K at the end of a pass, and eq table
pub fn sels(pk: &Pk, tp: &Top, p: usize, ps: &Pass) -> ([F; 3], Vec<F>) {
    let o = ps.r.iter().fold(ps.k, |m, r| m * (r.sq() + *r + F::I));
    if p == 1 || p == 2 {
        return ([o; 3], vec![]);
    }
    let e = tens(&ps.r, &R3, 2, F::I, pk.s.ni);
    let mut a = [o, F::O, F::O];
    if p == 0 {
        for c in 0..2 {
            if tp.fac[c] != F::O {
                let mut q = [F::O; 2];
                for (b, d) in pk.ci[c].dest.iter().enumerate() {
                    for h in 0..2 {
                        if d[h] != NO {
                            q[h] += e[b];
                        }
                    }
                }
                for h in 0..2 {
                    a[h + 1] += q[h] * tp.fac[c] * ps.k;
                }
            }
        }
    }
    (a, e)
}
pub fn step(om: &mut [F], tp: &Top, p: usize, ps: &Pass, k: &[F; 3]) {
    let d = dag();
    let l = 3 - p;
    if p == 0 {
        for (i, c) in d.chk.iter().enumerate() {
            let x = tp.mon[G0 + i] * k[0];
            om[c.0 as usize] += x;
            om[c.1 as usize] += x;
        }
        for (i, c) in d.out.iter().enumerate() {
            om[*c as usize] += tp.mon[G0 + 2768 + i] * k[1 + i / 256];
        }
    } else {
        for x in &mut om[..NB + NX * l] {
            *x = *x * k[0];
        }
    }
    for x in 0..NX {
        let v = om[NB + NX * l + x] * ps.w[0][x];
        om[d.a[l][x] as usize] += v;
        om[d.b[l][x] as usize] += ps.w[1][x];
    }
    d.pull(l, om);
}
pub struct Off {
    pub js: usize,
    pub g: usize,
    pub g2: usize,
    pub row: usize,
    pub p: usize,
    pub i: usize,
    pub nx: usize,
    pub na: usize,
    pub n1: usize,
}
/// offsets: long vector in units of 27, pass-2 slots absolute
pub fn offs(ci: &Circ) -> (Vec<Off>, usize) {
    let (mut o, mut q) = ((ci.ent.len() + 26) / 27, R0);
    let v = ci
        .lanes
        .iter()
        .map(|l| {
            let (rho, n1) = (l.y.len(), l.r1.len());
            let (nx, na) = (l.x1.len() / l.gp.len(), l.a1.len() / rho);
            let f = Off {
                js: o,
                g: o + rho,
                g2: o + rho + nx,
                row: o + rho + 2 * nx,
                p: q,
                i: q + (rho + 26) / 27 * 27,
                nx,
                na,
                n1,
            };
            o = f.row + n1 + 1;
            q = f.i + 27 * na;
            assert!(q <= 2 * NS);
            f
        })
        .collect();
    (v, 27 * o)
}
pub struct Lw {
    pub lo: [Vec<F>; 2],
    pub hi: [Vec<F>; 2],
}
pub fn longw(ps: &[Pass], n: usize) -> Lw {
    let f = |e: usize| {
        let t = tens(&ps[0].s[3..], &R3, 1 - e as u8, F::I, 81);
        (0..n / 27).map(|q| t[q % 81] * ps[1].w[e][R0 + q / 81]).collect()
    };
    Lw { lo: [tens(&ps[0].s[..3], &R3, 1, F::I, 27), tens(&ps[0].s[..3], &R3, 0, F::I, 27)], hi: [f(0), f(1)] }
}
/// terminal products (slots of the last pass) and linear terms (side 2), at the scale of the start of pass 3
pub fn lane1(
    ci: &Circ,
    gw: &[F],
    ps: &[Pass],
    lw: &Lw,
    sc: &impl Fn(usize, usize) -> F,
    put: &mut impl FnMut(usize, usize, F, u32),
    lin: bool,
) {
    let t = tb();
    let mut sl = R0;
    let k2 = ps[2].k;
    let k3 = sc(0, 2);
    let s2 = &ps[2].s;
    if ci.lanes.is_empty() {
        return;
    }
    let (l27, h27) = (tens(&s2[..3], &R3, 1, F::I, 27), tens(&s2[3..], &R3, 1, ps[2].al[0], 81));
    for (l, o) in ci.lanes.iter().zip(offs(ci).0) {
        let s = l.sh.as_ref().unwrap();
        let (nt, nk, w, rho) = (s.t, s.nk(), s.w, s.rho);
        let lam = |g: &[u32], k: F| -> Vec<F> { g.iter().map(|x| gw[*x as usize] * k).collect() };
        macro_rules! pr {
            ($ws:expr,$lo:expr,$f0:expr,$hi:expr,$f1:expr,$st:expr) => {{
                let (ws, lo, hi): (&[F], &[F], &[F]) = ($ws, $lo, $hi);
                for (j, x) in ws.iter().enumerate() {
                    let f = *x * sc(sl, 0);
                    for (d, c) in lo.iter().enumerate() {
                        put(sl, 0, f * *c, $f0[j * lo.len() + d]);
                    }
                    let f = sc(sl, 1);
                    for (d, c) in hi.iter().enumerate() {
                        put(sl, 1, f * *c, $f1[j * $st + d]);
                    }
                    sl += 1;
                }
            }};
        }
        pr!(&lam(&l.gp, k2), &lw.lo[0], l.x0, &lw.hi[0][o.g..o.g + o.nx], l.x1, o.nx);
        pr!(&lam(&l.gg, k2), &lw.lo[0], l.x0, &lw.hi[0][o.g2..o.g2 + o.nx], l.x1, o.nx);
        pr!(&[k2], &lw.lo[0], l.r0, &lw.hi[0][o.row..o.row + o.n1], l.r1, 0);
        let bs: Vec<F> = (0..nt).map(|j| gw[l.gp[j] as usize] * lw.lo[0][j]).collect();
        pr!(&bs, &l27, l.x0, &h27[(o.p - NS) / 27..(o.i - NS) / 27], l.x1, o.nx);
        pr!(&lw.hi[1][o.js..o.js + rho], &l27[..16], l.a0, &h27[(o.i - NS) / 27..][..o.na], l.a1, o.na);
        if lin {
            let k = k2 * k3;
            for (v, b, e) in [(&l.g, o.g, 1), (&l.g2, o.g2, 1), (&l.rb, o.row + o.n1, 0)] {
                for (q, c) in v.chunks(27).enumerate() {
                    let f = lw.hi[e][b + q] * k;
                    for (d, x) in c.iter().enumerate() {
                        put(0, 2, f * lw.lo[e][d], *x);
                    }
                }
            }
            for j in 0..rho {
                put(0, 2, ps[2].w[1][o.p + j] * lw.hi[0][o.js + j] * k3, l.y[j]);
            }
        }
        let cv = |f: &dyn Fn(usize) -> F| -> [Vec<F>; 2] {
            let mut c = [vec![F::O; nk + 9], vec![F::O; nk + 9]];
            for q in 0..nk - 1 {
                let x = (f(2 * q) * t.th[1] + f(2 * q + 1)).mulk(t.ie);
                c[0][q] = f(2 * q) + x;
                c[1][q] = x;
            }
            c
        };
        let mut c0 = [vec![F::O; nk + 9], vec![]];
        c0[0][nk - 1] = F::I;
        for (cq, ws, q0) in [
            (
                cv(&|i| {
                    let x = if i < w { i } else { 27 * o.n1 + i - w };
                    lw.lo[1][x % 27] * lw.hi[1][o.row + x / 27]
                }),
                lam(&l.gr, k2),
                0,
            ),
            (cv(&|i| ps[2].w[1][o.i + i / 16 * 27 + i % 16]), lw.lo[1][..nt].to_vec(), 0),
            (c0, lam(&l.gp, ps[0].k * ps[1].k * k2), nk - 1),
        ] {
            for e in 0..2 {
                if cq[e].is_empty() {
                    continue;
                }
                if lin {
                    for j in 0..nt {
                        let f = ws[j] * k3;
                        for q in q0..nk {
                            put(0, 2, f * cq[e][q], l.y1[e][j * nk + q]);
                        }
                    }
                }
                for b in q0 / 9..(nk + 8) / 9 {
                    let c = &cq[e][9 * b..9 * b + 9];
                    let z: [F; 17] = std::array::from_fn(|n| {
                        let m = zr(n);
                        (0..9).fold(F::O, |s, i| if m >> i & 1 == 1 { s + c[i] } else { s })
                    });
                    for k in 0..9 {
                        let f = sc(sl + k, 0);
                        for a in 0..9 {
                            put(sl + k, 0, f * z[a + k], l.tb[e][9 * b + a]);
                        }
                    }
                }
                for k in 0..9 {
                    let f = sc(sl + k, 1);
                    for j in 0..nt {
                        put(sl + k, 1, f * ws[j], l.sl[e][9 * j + k]);
                    }
                }
                sl += 9;
            }
        }
    }
    assert!(sl <= 2 * NS);
}
/// final weight of every atom
pub fn atomw(ci: &Circ, tp: &Top, f: F, gw: &[F], ps: &[Pass], one: F) -> Vec<F> {
    let lw = longw(ps, offs(ci).1);
    let mut fw = vec![F::O; ci.forms.len()];
    let k23 = ps[2].k * ps[3].k;
    let ka = k23 * ps[0].k * ps[1].k;
    for (q, c) in ci.ent.chunks(27).enumerate() {
        let (a, b) = (lw.hi[0][q] * k23, lw.hi[1][q] * k23 * f);
        for (d, x) in c.iter().enumerate() {
            fw[x.1 as usize] = gw[x.0 as usize] * (a * lw.lo[0][d]);
            fw[x.2 as usize] = b * lw.lo[1][d];
        }
    }
    let ec: Vec<F> = tp.ec.iter().map(|x| *x * ka).collect();
    for x in &ci.lin {
        fw[x.1 as usize] = gw[x.0 as usize] * ec[x.2 as usize];
    }
    let g1: Vec<F>;
    let g = if f == F::I || ci.lanes.is_empty() {
        gw
    } else {
        g1 = tp.gw(ci, F::I);
        &g1
    };
    let k3 = ps[3].k * f;
    let w3 = [0, 1].map(|e| {
        ps[3].w[e][R0..R0 + 250 * ci.lanes.len() + ci.lanes.iter().map(|l| l.y.len()).sum::<usize>()]
            .iter()
            .map(|x| *x * f)
            .collect::<Vec<F>>()
    });
    lane1(ci, g, ps, &lw, &|s, e| if e == 2 { k3 } else { w3[e][s - R0] }, &mut |_, _, c, x| fw[x as usize] += c, true);
    let mut wt = vec![F::O; ci.atoms.len()];
    for &(a, x, c) in &ci.ft {
        let v = fw[a as usize];
        wt[x as usize] += if c == F::I { v } else { v * c };
    }
    let k = ka * f;
    for (b, d) in ci.da.iter().enumerate() {
        let x = tp.et[b] * k;
        for a in d {
            if *a != NO {
                wt[*a as usize] = x;
            }
        }
    }
    wt[0] += one * f;
    wt
}
pub fn colw(s: &Shape, y: &[F], kind: u8) -> Vec<F> {
    let (a, b) = (tens(&y[..3], &R3, kind, F::I, 27), tens(&y[3..], &s.rh(), kind, F::I, s.h));
    (0..s.mu * s.h).map(|c| a[c % s.mu] * b[c / s.mu]).collect()
}
fn mpad(l: &mut Vec<F>, k: &mut F, r: &[F], rad: &[usize]) {
    for (x, &q) in r.iter().zip(rad).rev() {
        let x2 = x.sq();
        if q == 2 {
            l.extend([*k * x2, *k]);
            *k = *k * *x;
        } else {
            l.extend([*k * x2.sq(), *k * x2 * *x, *k * *x, *k]);
            *k = *k * x2;
        }
    }
}
/// weights of the plain pads after the lincheck, times kap
pub fn padw(s: &Shape, pt: &[F], kap: F) -> Vec<F> {
    let n = s.nir();
    let o = 14 + n;
    let ry = s.ry();
    let mut l = vec![];
    let mut k = kap;
    mpad(&mut l, &mut k, &pt[o + 4 * (n + 8)..][..ry.len()], &ry);
    for p in (0..4).rev() {
        let b = o + p * (n + 8);
        mpad(&mut l, &mut k, &pt[b + n..b + n + 7], &R3[..7]);
        for i in (0..n).rev() {
            let (r, t) = (pt[b + i], if p == 0 { pt[6 + i] } else { pt[b - n - 8 + i] });
            let r2 = r.sq();
            l.extend([k * (r2 + t).sq(), k * (r2 * r + t), k * (r2 + t), k * (r + t)]);
        }
    }
    l.reverse();
    l
}
pub fn roww(s: &Shape, z: &[F]) -> Vec<F> {
    let mut l = vec![];
    mpad(&mut l, &mut F::I.clone(), z, &s.rw());
    l.reverse();
    l
}
pub fn padfold(s: &Shape, pw: &[F], z: &[F]) -> Vec<F> {
    let zr = tens(z, &s.rw(), 1, F::I, s.w);
    let mut o = vec![F::O; s.mu];
    for (q, x) in pw.iter().enumerate() {
        for a in 0..4 {
            let i = 4 * q + a;
            o[s.t + 1 + i / s.w] += *x * (tb().th[a] * zr[i % s.w]);
        }
    }
    o
}
pub fn h23(s: &Shape, pt: &[F]) -> [F; 2] {
    let o = 14 + s.nir() + 4 * (s.nir() + 8) + s.ry().len();
    let nr = s.rw().len();
    let z = &pt[o + 1..o + 1 + nr];
    let ur = tens(&pt[o + 2 + nr..o + 5 + nr], &R3, 1, F::I, 27);
    let mut h = [dot(&padfold(s, &padw(s, pt, pt[o] * pt[o + 1 + nr]), z), &ur), F::O];
    for (n, x) in roww(s, z).iter().enumerate() {
        let c = s.t + n;
        h[c / s.mu] += *x * ur[c % s.mu];
    }
    h
}
pub fn h1(pk: &Pk, pt: &[F]) -> F {
    let s = &pk.s;
    let n = s.nir();
    let tp = Top::new(pk, pt);
    let mut om = tp.om0();
    let mut ps = vec![];
    let mut e = vec![];
    for p in 0..4 {
        let b = 14 + n + p * (n + 8);
        let q = Pass::new(&pt[b..b + n], &pt[b + n..b + n + 7], pt[b + n + 7]);
        let k;
        (k, e) = sels(pk, &tp, p, &q);
        step(&mut om, &tp, p, &q, &k);
        ps.push(q);
    }
    let y = &pt[14 + n + 4 * (n + 8)..];
    let ry = s.ry();
    let nr = s.rw().len();
    let eb = tens(&y[..4], &ry, 1, F::I, 32);
    let rw = tens(&y[4..4 + nr], &ry[4..], 1, F::I, s.w);
    let mut cw = colw(s, &y[4 + nr..ry.len()], 1);
    cw.extend([F::O; 2]);
    let ow: Vec<F> = om[..ONE].chunks(32).map(|c| dot(c, &eb)).collect();
    let mut ca = vec![None; s.w];
    let mut a = Wide::z();
    for b in 0..s.ni {
        let u = HB + IW * b;
        let r = u % s.w;
        let x = ca[r].get_or_insert_with(|| {
            let m = IW.min(s.w - r);
            let m2 = IW.min(m + s.w);
            [dot(&ow[..m], &rw[r..]), dot(&ow[m..m2], &rw), dot(&ow[m2..], &rw)]
        });
        a.mac(e[b], dot(x, &cw[u / s.w..]));
    }
    let one = om[ONE] * e.iter().fold(F::O, |m, x| m + *x);
    for c in 0..2 {
        let f = tp.fac[c];
        if f == F::O {
            continue;
        }
        let ci = &pk.ci[c];
        let wt = atomw(ci, &tp, f, &tp.gw(ci, f), &ps, one);
        let ty: Vec<F> =
            ci.types.iter().map(|x| &x[..]).chain(tp.mon[G0 + 2768..].chunks(32)).map(|x| dot(x, &eb)).collect();
        let sh: Vec<F> = ci
            .shp
            .iter()
            .map(|v| {
                let mut o = F::O;
                for p in v.chunk_by(|x, y| x.1 == y.1) {
                    let mut w = Wide::z();
                    for u in p {
                        w.mac(u.2, rw[u.0 as usize]);
                    }
                    o += w.red() * ty[p[0].1 as usize];
                }
                o
            })
            .collect();
        for (v, c) in ci.bycol.iter().zip(&cw) {
            let mut w = Wide::z();
            for x in v {
                w.mac(wt[x.0 as usize], sh[x.1 as usize]);
            }
            a.mac(w.red(), *c);
        }
    }
    a.red()
}
pub fn meval(pk: &Pk, pt: &[F]) -> F {
    let z = pt[pk.s.nc() - 1];
    let h = h23(&pk.s, pt);
    h1(pk, pt) + z * (h[0] + z * h[1])
}
