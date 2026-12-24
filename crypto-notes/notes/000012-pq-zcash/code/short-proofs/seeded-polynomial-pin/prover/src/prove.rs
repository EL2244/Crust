//! The prover, and its randomness (`Coins`), expanded from a seed.
use crate::{b3::*, cx::*, field::*, hash::*, matrix::*, tree::*, verify::*};
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::time::Instant;
#[derive(Clone)]
pub struct Coins {
    pub off: Vec<u32>,
    pub pm: Vec<u64>,
    pub u0: Vec<u64>,
    pub pi: Vec<F>,
    pub y: Vec<u32>,
    pub rho0: Vec<F>,
    pub key: Vec<u64>,
    pub salt: Dg,
}
impl Coins {
    pub fn new(s: &Shape, seed: &Dg) -> Coins {
        let w = |i, n| prg(seed, i, n).iter().map(|x| *x as u32).collect();
        let f =
            |i, n: usize| prg(seed, i, 2 * n).chunks(2).map(|x| F::n(x[0] as u128 | (x[1] as u128) << 64)).collect();
        Coins {
            off: w(0, s.w * s.mu),
            pm: prg(seed, 1, 4 * s.k()),
            u0: prg(seed, 2, s.kk()),
            pi: f(3, 16),
            y: w(4, NY),
            rho0: f(5, s.nc()),
            key: prg(seed, 6, 9),
            salt: prg(seed, 7, 4).try_into().unwrap(),
        }
    }
}
#[derive(Default)]
pub struct Opt {
    pub fixed: Option<u64>,
    pub extra: usize,
    pub cheat: u32,
}
pub struct Out {
    pub pf: Vec<u32>,
    pub view: Vec<u64>,
    pub ends: Vec<F>,
    pub ee: [F; 4],
    pub times: Vec<(&'static str, f64)>,
}
struct Tr {
    cv: [u32; 16],
    step: usize,
    pf: Vec<u32>,
    fx: Option<u64>,
    view: Vec<u64>,
}
impl Tr {
    fn ab(&mut self, d: &[u32], g: u32, pred: &(dyn Fn(&[u32]) -> bool + Sync)) -> F {
        self.pf.extend(d);
        let n = (d.len() + 15) / 16;
        for (i, c) in d.chunks(16).enumerate() {
            let mut w = [0u32; 26];
            w[..8].copy_from_slice(&self.cv[..8]);
            if self.fx.is_none() {
                w[8..8 + c.len()].copy_from_slice(c);
            }
            w[25] = tw(1, 0, self.step);
            self.step += 1;
            if i + 1 == n {
                w[24] = crate::tree::grind(&w, if self.fx.is_some() { 0 } else { g }, pred);
                self.pf.push(w[24]);
            }
            self.cv = comp(&w);
        }
        F::w(&self.cv)
    }
    fn el(&mut self, m: &[F], g: u32) -> F {
        self.view.extend(m.iter().flat_map(|x| [x.lo(), x.hi()]));
        let d: Vec<u32> = m.iter().flat_map(|x| x.ws()).collect();
        self.ab(&d, g, &|_| true)
    }
}
fn mmsg(l: &[F], r: &[F], q: usize) -> Vec<F> {
    let f = |(l, r): (&[F], &[F])| {
        let mut a = [Wide::z(); 4];
        if q == 2 {
            for (x, y) in l.chunks_exact(2).zip(r.chunks_exact(2)) {
                a[0].mac(x[1], y[0]);
                a[1].mac(x[0], y[1]);
            }
        } else {
            for (x, y) in l.chunks_exact(3).zip(r.chunks_exact(3)) {
                a[0].mac(x[2], y[0]);
                a[1].mac(x[2], y[1]);
                a[1].mac(x[1], y[0]);
                a[2].mac(x[1], y[2]);
                a[2].mac(x[0], y[1]);
                a[3].mac(x[0], y[2]);
            }
        }
        a.map(|x| x.red())
    };
    f((l, r))[..2 * q - 2].to_vec()
}
fn mfold(v: &mut Vec<F>, s: F, q: usize, rev: bool) {
    let s2 = s.sq();
    let n = v.len() / q;
    for i in 0..n {
        let (a, b) = if rev { (v[q * i + q - 1], v[q * i]) } else { (v[q * i], v[q * i + q - 1]) };
        v[i] = if q == 2 {
            a + b * s
        } else {
            let mut w = Wide::z();
            w.mac(b, s2);
            w.mac(v[3 * i + 1], s);
            a + w.red()
        };
    }
    v.truncate(n);
}
fn mrounds(tr: &mut Tr, l: &mut Vec<F>, r: &mut Vec<F>, rad: &[usize], pad: &mut dyn FnMut() -> F) -> Vec<F> {
    rad.iter()
        .map(|&q| {
            assert!(l.len() % q == 0);
            let m: Vec<F> = mmsg(l, r, q).iter().map(|x| *x + pad()).collect();
            let s = tr.el(&m, 2);
            mfold(l, s, q, true);
            mfold(r, s, q, false);
            s
        })
        .collect()
}
fn imsg(a: &mut Vec<F>, b: &mut Vec<F>, w: usize, tau: &[F]) -> [F; 4] {
    let n = (a.len() / w + 2) / 3;
    a.resize(3 * n * w, F::O);
    b.resize(3 * n * w, F::O);
    let e = tens(tau, &R3, 2, F::I, n);
    let mut o = [F::O; 4];
    for g in 0..n {
        let mut p = [Wide::z(); 6];
        let (x, y) = (&a[3 * g * w..3 * g * w + 3 * w], &b[3 * g * w..3 * g * w + 3 * w]);
        for i in 0..w {
            let (a0, a1, a2, b0, b1, b2) = (x[i], x[w + i], x[2 * w + i], y[i], y[w + i], y[2 * w + i]);
            p[0].mac(a0, b0);
            p[1].mac(a0 + a1 + a2, b0 + b1 + b2);
            p[2].mac(a2, b2);
            p[3].mac(a1 + a2, b1 + b2);
            p[4].mac(a0 + a2, b0 + b2);
            p[5].mac(a0 + a1, b0 + b1);
        }
        let p = p.map(|x| x.red());
        for (k, v) in [p[3] + p[0] + p[1], p[4] + p[0] + p[1] + p[2], p[5] + p[1] + p[2], p[2]].iter().enumerate() {
            o[k] += *v * e[g];
        }
    }
    o
}
fn ifold(a: &mut Vec<F>, w: usize, r: F) {
    let n = a.len() / w / 3;
    let r2 = r.sq() + r;
    for g in 0..n {
        for i in 0..w {
            let (a0, a1, a2) = (a[3 * g * w + i], a[(3 * g + 1) * w + i], a[(3 * g + 2) * w + i]);
            let mut x = Wide::z();
            x.mac(a0 + a1, r);
            x.mac(a2, r2);
            a[g * w + i] = a0 + x.red();
        }
    }
    a.truncate(n * w);
}
type AB = [[u8; 384]; 8];
fn grid(ab: &[AB], l: usize, t: &Lin, e: &[F]) -> Vec<F> {
    (0..6)
        .into_par_iter()
        .map(|c| unsafe {
            let mut g = vec![Wide::z(); 125];
            let nb = if c == 5 { 16 } else { 64 };
            let id: [usize; 27] = std::array::from_fn(|i| i % 3 + i / 3 % 3 * 5 + i / 9 * 25);
            let tp = t.0.as_ptr().add(c * 64 * 256);
            for (gr, e) in ab.chunks(27).zip(e) {
                let ld = |k: usize| {
                    let mut x: [V; 27] =
                        std::array::from_fn(|i| _mm512_loadu_si512(gr[i][k].as_ptr().add(64 * c) as _));
                    for st in [1, 3, 9] {
                        for i in 0..27 {
                            if i / st % 3 == 1 {
                                x[i] = _mm512_ternarylogic_epi64(x[i], x[i - st], x[i + st], 0x96);
                            }
                        }
                    }
                    x
                };
                let (a, b) = (ld(2 * l), ld(2 * l + 1));
                let mut o = [_mm512_setzero_si512(); 125];
                for i in 0..27 {
                    for j in 0..27 {
                        let k = id[i] + id[j];
                        o[k] = _mm512_ternarylogic_epi64(o[k], a[i], b[j], 0x78);
                    }
                }
                for k in 0..125 {
                    let p = &o[k] as *const V as *const u8;
                    let (mut x, mut y) = (F::O, F::O);
                    for i in (0..nb).step_by(2) {
                        x += *tp.add(i * 256 + *p.add(i) as usize);
                        y += *tp.add(i * 256 + 256 + *p.add(i + 1) as usize);
                    }
                    g[k].mac(x + y, *e);
                }
            }
            g.iter().map(|x| x.red()).collect::<Vec<F>>()
        })
        .reduce_with(|a, b| a.iter().zip(b).map(|(x, y)| *x + y).collect())
        .unwrap()
}
fn gfold(ab: &[AB], k: usize, r: &[F], om: Option<&[F]>) -> Vec<F> {
    let e = tens(r, &R3, 2, F::I, 27);
    let mut t = vec![F::O; 1536];
    for h in 0..3 {
        for v in 1..512usize {
            t[512 * h + v] = t[512 * h + (v & (v - 1))] + e[9 * h + v.trailing_zeros() as usize];
        }
    }
    let mut o = vec![F::O; ab.len() / 27 * NX];
    o.par_chunks_mut(NX).zip(ab.par_chunks(27)).for_each(|(o, gr)| unsafe {
        for n in 0..336 {
            let mut z = [0u8; 32];
            for i in 0..27 {
                z[i] = gr[i][k][n];
            }
            let mut m: __m256i = std::mem::transmute(z);
            for b in (0..8).rev() {
                let q = _mm256_movemask_epi8(m) as usize;
                m = _mm256_add_epi8(m, m);
                let x = t[q & 511] + t[512 + (q >> 9 & 511)] + t[1024 + (q >> 18 & 511)];
                o[8 * n + b] = if let Some(w) = om { x * w[8 * n + b] } else { x };
            }
        }
    });
    o
}
fn kdotw(a: &[u64], b: &[u64]) -> u64 {
    unsafe {
        let mut u = _mm_setzero_si128();
        for i in (0..a.len()).step_by(2) {
            let (x, y) = (_mm_loadu_si128(a.as_ptr().add(i) as _), _mm_loadu_si128(b.as_ptr().add(i) as _));
            u = _mm_ternarylogic_epi64(u, _mm_clmulepi64_si128(x, y, 0), _mm_clmulepi64_si128(x, y, 0x11), 0x96);
        }
        kred(u)
    }
}
fn addbits(o: &mut [F], mut w: u32, x: F) {
    while w != 0 {
        o[w.trailing_zeros() as usize] += x;
        w &= w - 1;
    }
}
pub fn prove(pk: &Pk, cb: u32, mut cx: crate::rec::Wit, x: &[u32; 8], co: &Coins, op: &Opt) -> Option<Out> {
    let s = &pk.s;
    let t = tb();
    let ci = &pk.ci[cb as usize];
    let (w, mu, k, nk, n) = (s.w, s.mu, s.k(), s.nk(), s.nir());
    let ns = nk - 1;
    assert_eq!(cx.vals.len(), ci.forms.len());
    let mut times = vec![];
    let mut t0 = Instant::now();
    macro_rules! tm {
        ($s:expr) => {
            times.push(($s, t0.elapsed().as_secs_f64() * 1e3));
            t0 = Instant::now();
        };
    }
    let mut ab: Vec<AB> = vec![[[0; 384]; 8]; (s.ni + 26) / 27 * 27];
    let outs: Vec<[u32; 16]> =
        cx.w[HB..HB + IW * s.ni].par_chunks_mut(IW).zip(&mut ab).map(|(w, a)| trace::<true>(w, a)).collect();
    if op.cheat == 1 {
        cx.w[HB + 40] ^= 4;
    }
    if op.cheat == 2 {
        cx.w[16] ^= 1;
    }
    let vals = &cx.vals;
    let al: Vec<u32> = [&co.off[..], &cx.w[..]].concat();
    let mut msg = Vec::with_capacity(k * ns);
    let mut ub = Vec::with_capacity(k * (w + 8));
    for d in 0..k {
        let o = ub.len();
        ub.extend(al[d * w..d * w + w].iter().map(|x| enc(*x as u64)));
        for q in 0..w / 2 {
            msg.push(ub[o + 2 * q] ^ kmul(ub[o + 2 * q + 1], t.c[32]));
        }
        msg.extend(&co.pm[4 * d..4 * d + 4]);
        ub.extend(co.pm[4 * d..4 * d + 4].iter().flat_map(|x| comps(*x)));
    }
    tm!("trace");
    let tmx = tmat(&co.key, nk);
    let kw: Vec<u32> = co.key.iter().flat_map(|x| [*x as u32, (x >> 32) as u32]).collect();
    let mut tr = Tr { cv: [0; 16], step: 0, pf: vec![], fx: op.fixed, view: vec![] };
    let tree = if let Some(f) = op.fixed {
        tr.cv[0] = f as u32;
        None
    } else {
        let mut m2 = vec![];
        if op.cheat == 3 {
            m2 = msg.clone();
            m2[ns * 50 + 3] ^= 1;
        }
        let tree = commit(s, if op.cheat == 3 { &m2 } else { &msg }, &co.u0, &tmx, &co.salt);
        let mut h: Vec<u32> = pk.vk.iter().chain(x).cloned().collect();
        for j in 0..s.t {
            h.extend(tree.lv[j][s.depth()][0]);
        }
        h.extend(&kw);
        h.push(cb);
        tr.cv[..8].copy_from_slice(&h[..8]);
        for (i, c) in h[8..].chunks(16).enumerate() {
            let mut v = [0u32; 26];
            v[..8].copy_from_slice(&tr.cv[..8]);
            v[8..8 + c.len()].copy_from_slice(c);
            v[25] = tw(4, 0, i);
            tr.cv = comp(&v);
        }
        Some(tree)
    };
    tr.pf.extend(&tr.cv[..8]);
    tr.pf.extend(&kw);
    tm!("commit");
    let sd: Vec<u64> = (0..(s.rho + 3) / 4)
        .flat_map(|i| {
            let mut v = [0u32; 26];
            v[..8].copy_from_slice(&tr.cv[..8]);
            v[25] = tw(5, 0, i);
            let r: [u64; 8] = unsafe { std::mem::transmute(comp(&v)) };
            r
        })
        .collect();
    let gs: Vec<Vec<u64>> = (0..s.rho)
        .into_par_iter()
        .map(|j| {
            let mut p = vec![sd[2 * j]; w + 8];
            for i in 1..w + 8 {
                p[i] = kmul(p[i - 1], sd[2 * j + 1]);
            }
            ub.chunks(w + 8).map(|c| kdotw(&p, c)).collect()
        })
        .collect();
    let mut g = co.u0.clone();
    for (j, v) in gs.iter().enumerate() {
        for (d, x) in v.iter().enumerate() {
            g[j + d] ^= x;
        }
    }
    if op.cheat == 5 {
        g[7] ^= 1;
    }
    tr.view.extend(&g);
    let ep = tr.ab(&g.iter().flat_map(|x| [*x as u32, (x >> 32) as u32]).collect::<Vec<_>>(), geps(s), &|_| true);
    if ep.frob(2) == ep {
        return None;
    }
    tm!("pin g");
    let mut pt = vec![F::k(cb as u64)];
    pt.extend((0..5).map(|i| ep.frob(2 * i)));
    pt.resize(14 + n, F::O);
    let ec = Top::new(pk, &pt).ec;
    let mut acc = vec![F::O; s.nc() + 6];
    for x in &ci.lin {
        if (x.0 as usize) < acc.len() {
            acc[x.0 as usize] += ec[x.2 as usize] * vals[x.1 as usize];
        }
    }
    let t1 = tr.el(&acc[5..], 16);
    let t2 = F::w(&tr.cv[8..]);
    for i in 0..n {
        pt[6 + i] = t1.frob(2 * i);
    }
    for i in 0..8 {
        pt[6 + n + i] = t2.frob(2 * i);
    }
    let tp = Top::new(pk, &pt);
    let gw = tp.gw(ci, F::I);
    let mut om = tp.om0();
    let mut pq = (s.t + 1) * w;
    let mut pad = || {
        pq += 4;
        (0..4).fold(F::O, |m, a| m + t.th[a].mulk(enc(co.off[pq - 4 + a] as u64)))
    };
    let (of, nl) = offs(ci);
    let nf = 3usize.pow(n as u32);
    let mut tau = pt[6..6 + n].to_vec();
    let mut val = vec![F::O; s.ni];
    let mut ps: Vec<Pass> = vec![];
    let mut cy = [vec![], vec![]];
    let mut ends = vec![];
    let mut e3 = vec![];
    let mut lw = None;
    let v = |i: u32| vals[i as usize];
    tm!("acc+tau");
    for p in 0..4 {
        let l = 3 - p;
        let on = om[NB + NX * l..][..NX].to_vec();
        let tl = Lin::new(&on);
        let (mut xa, mut xb) = (vec![F::O; 3 * nf], vec![F::O; 3 * nf]);
        for b in 0..nf {
            xb[3 * b] = F::I;
        }
        val.par_iter_mut().zip(&ab).for_each(|(x, a)| {
            let q: [u8; 336] = std::array::from_fn(|i| a[2 * l][i] & a[2 * l + 1][i]);
            *x += tl.ap(&q);
        });
        for b in 0..s.ni {
            xa[3 * b] = val[b];
        }
        if p == 0 {
            for h in 0..2 {
                let m = Lin::new(&tp.mon[G0 + 2768 + 256 * h..][..256]);
                for b in 0..s.ni {
                    let o: [u8; 64] = unsafe { std::mem::transmute(outs[b]) };
                    xa[3 * b + 1 + h] = m.ap(&o[32 * h..32 * h + 32]);
                    if ci.dest[b][h] != NO {
                        xb[3 * b + 1 + h] = F::I;
                    }
                }
            }
        }
        let x0 = xa.clone();
        let mut gr = grid(&ab, l, &tl, &tens(&tau[3..], &R3, 2, F::I, ab.len() / 27));
        let (mut a, mut b) = (vec![], vec![]);
        for i in 0..n {
            let mut q = imsg(&mut xa, &mut xb, 3, &tau[i + 1..]);
            if i < 3 {
                let mut h = gr.clone();
                for j in (i + 1..3).rev() {
                    let m = h.len() / 5;
                    h = (0..m)
                        .map(|u| h[u] + tau[j] * (h[m + u] + h[2 * m + u] + h[3 * m + u] + tau[j] * h[4 * m + u]))
                        .collect();
                }
                for d in 0..4 {
                    q[d] += h[d + 1];
                }
            } else {
                for (d, x) in imsg(&mut a, &mut b, NX, &tau[i + 1..]).iter().enumerate() {
                    q[d] += *x;
                }
            }
            let r = tr.el(&q.map(|x| x + pad()), 2);
            tau[i] = r;
            ifold(&mut xa, 3, r);
            ifold(&mut xb, 3, r);
            if i < 3 {
                gr = gr.chunks(5).map(|c| c.iter().rev().fold(F::O, |m, x| m * r + *x)).collect();
                if i == 2 {
                    a = gfold(&ab, 2 * l, &tau[..3], Some(&on));
                    b = gfold(&ab, 2 * l + 1, &tau[..3], None);
                }
            } else {
                ifold(&mut a, NX, r);
                ifold(&mut b, NX, r);
            }
        }
        tm!("instance rounds");
        let tot = 2 * NS + if p == 0 { (nl + NS - 1) / NS * NS } else { 0 };
        a.resize(tot, F::O);
        b.resize(tot, F::O);
        if p == 0 {
            let (a, b) = (&mut a[2 * NS..], &mut b[2 * NS..]);
            for (i, e) in ci.ent.iter().enumerate() {
                a[i] = gw[e.0 as usize] * v(e.1);
                b[i] = v(e.2);
            }
            for ((f, u), o) in ci.lanes.iter().zip(&cx.lanes).zip(&of) {
                let c = f.sh.as_ref().unwrap();
                let w = c.w;
                let xp = |j: usize, d: usize| kmul(v(f.x0[27 * j + d % 27]).lo(), v(f.x1[o.nx * j + d / 27]).lo());
                for j in 0..c.rho {
                    let ap: Vec<u64> = (0..w + 8)
                        .map(|i| kmul(v(f.a0[16 * j + i % 16]).lo(), v(f.a1[o.na * j + i / 16]).lo()))
                        .collect();
                    for q in 0..c.t {
                        a[27 * (o.js + j) + q] = gw[f.gp[q] as usize].mulk(kmul(v(f.y[j]).lo(), xp(q, j)));
                        b[27 * (o.js + j) + q] = F::k(kdotw(&ap, &u.u[q * (w + 10)..]));
                    }
                }
                for q in 0..c.t {
                    for d in 0..27 * o.nx {
                        let x = xp(q, d);
                        a[27 * o.g + d] += gw[f.gp[q] as usize].mulk(x);
                        a[27 * o.g2 + d] += gw[f.gg[q] as usize].mulk(x);
                    }
                    for i in 0..w + 8 {
                        b[27 * o.row + if i < w { i } else { 27 * o.n1 + i - w }] +=
                            gw[f.gr[q] as usize].mulk(u.u[q * (w + 10) + i]);
                    }
                }
                for (d, x) in f.g.iter().enumerate() {
                    b[27 * o.g + d] = v(*x);
                }
                for (d, x) in f.g2.iter().enumerate() {
                    b[27 * o.g2 + d] = v(*x);
                }
                for i in 0..27 * o.n1 {
                    a[27 * o.row + i] = v(f.r0[i % 27]) * v(f.r1[i / 27]);
                }
                for i in 0..8 {
                    a[27 * (o.row + o.n1) + i] = v(f.rb[i]);
                }
            }
        }
        if p == 1 {
            a[R0..R0 + cy[0].len()].copy_from_slice(&cy[0]);
            b[R0..R0 + cy[0].len()].copy_from_slice(&cy[1]);
        }
        if p == 2 {
            lw = Some(longw(&ps, nl));
            let lw = lw.as_ref().unwrap();
            for ((f, u), o) in ci.lanes.iter().zip(&cx.lanes).zip(&of) {
                let c = f.sh.as_ref().unwrap();
                for q in 0..c.t {
                    let z = gw[f.gp[q] as usize] * lw.lo[0][q];
                    for d in 0..o.i - o.p {
                        a[o.p + d] += z * v(f.x0[27 * q + d % 27]) * v(f.x1[o.nx * q + d / 27]);
                    }
                    for i in 0..c.w + 8 {
                        b[o.i + i / 16 * 27 + i % 16] += lw.lo[1][q].mulk(u.u[q * (c.w + 10) + i]);
                    }
                }
                for j in 0..c.rho {
                    b[o.p + j] = lw.hi[0][o.js + j] * v(f.y[j]);
                    for i in 0..o.na {
                        let z = lw.hi[1][o.js + j] * v(f.a1[o.na * j + i]);
                        for d in 0..16 {
                            a[o.i + 27 * i + d] += z * v(f.a0[16 * j + d]);
                        }
                    }
                }
            }
        }
        if p == 3 {
            lane1(
                ci,
                &gw,
                &ps,
                lw.as_ref().unwrap(),
                &|_, _| F::I,
                &mut |s, e, c, x| if e == 0 { a[s] += c * v(x) } else { b[s] += c * v(x) },
                false,
            );
        }
        let sv = mrounds(&mut tr, &mut a, &mut b, &R3[..7], &mut pad);
        let m = [a[0], b[0], a[1], b[1]];
        let m: Vec<F> = (0..4).map(|i| m[i] + co.pi[4 * p + i]).collect();
        ends.extend(&m);
        let al = tr.el(&m, 2);
        cy = [a[2..].to_vec(), b[2..].to_vec()];
        pt.extend(&tau);
        pt.extend(&sv);
        pt.push(al);
        let q = Pass::new(&tau, &sv, al);
        let kk;
        (kk, e3) = sels(pk, &tp, p, &q);
        step(&mut om, &tp, p, &q, &kk);
        if p < 3 {
            let (ta, tb) = (Lin::new(&(0..NX).map(|x| on[x] * q.w[0][x]).collect::<Vec<_>>()), Lin::new(&q.w[1][..NX]));
            val.par_iter_mut()
                .enumerate()
                .for_each(|(b, x)| *x = ta.ap(&ab[b][2 * l][..336]) + dot(&kk, &x0[3 * b..3 * b + 3]));
            val.par_iter_mut().enumerate().for_each(|(b, x)| *x += tb.ap(&ab[b][2 * l + 1][..336]));
        }
        ps.push(q);
        tm!("state rounds");
    }
    let lw = lw.unwrap();
    let ia = [ps[1].al[0].inv(), ps[1].al[1].inv()];
    let gt = gw[ci.ent[2].0 as usize];
    let ee = [
        gt * lw.lo[0][2] * lw.hi[0][0] * ia[0],
        lw.lo[1][2] * lw.hi[1][0] * ia[1],
        gt * lw.lo[0][3] * lw.hi[0][0] * ia[0],
        lw.lo[1][3] * lw.hi[1][0] * ia[1],
    ];
    if ee[2] == F::I || ee[3] == F::I {
        return None;
    }
    let wt = atomw(ci, &tp, F::I, &gw, &ps, om[ONE] * e3.iter().fold(F::O, |m, x| m + *x));
    let mut tv: Vec<(u32, u16, F)> = vec![];
    for (a, x) in ci.atoms.iter().zip(&wt) {
        for u in a {
            tv.push((u.0, u.1, u.2 * *x));
        }
    }
    let nt0 = tv.len();
    let mut kp = F::I;
    for p in (0..4).rev() {
        let al = pt[13 + n + (p + 1) * (n + 8)];
        for i in 0..5 {
            let x = if i == 4 { kp } else { kp * (al.pow(i + 1) + ends[4 * p + (i ^ 1)]) };
            for a in 0..4 {
                tv.push(((20 * p + 4 * i + a) as u32, 0, x * F::n(1 << (32 * a))));
            }
        }
        kp = kp * ps[p].k;
    }
    let mut a: Vec<F> = om[..ONE]
        .chunks(32)
        .chain(ci.types.iter().map(|x| &x[..]))
        .chain(tp.mon[G0 + 2768..].chunks(32))
        .flat_map(|c| c.iter().cloned().chain([F::O; 4]))
        .collect();
    let mut b = vec![F::O; a.len()];
    for i in 0..s.ni {
        for o in 0..IW {
            addbits(&mut b[36 * o..], cx.w[HB + IW * i + o], e3[i]);
        }
    }
    for u in &tv {
        addbits(&mut b[36 * (IW + u.1 as usize)..], cx.w[u.0 as usize], u.2);
    }
    let ry = s.ry();
    let rw = s.rw();
    let nr = rw.len();
    let mut y = mrounds(&mut tr, &mut a, &mut b, &ry[..4], &mut pad);
    let eb = tens(&y, &ry, 0, F::I, 32);
    let le = Lin::new(&eb);
    let r_: usize = rw.iter().product();
    let ix = |u: usize| {
        let c = u / w;
        u % w + r_ * (c % mu + 27 * (c / mu))
    };
    let sz = ry[4..].iter().product();
    let (mut l, mut r) = (vec![F::O; sz], vec![F::O; sz]);
    for (u, x) in cx.w.iter().enumerate() {
        r[ix(u)] = le.ap(&x.to_le_bytes());
    }
    for i in 0..s.ni {
        for o in 0..IW {
            l[ix(HB + IW * i + o)] = e3[i] * a[o];
        }
    }
    for u in &tv {
        l[ix(u.0 as usize)] += u.2 * a[IW + u.1 as usize];
    }
    y.extend(mrounds(&mut tr, &mut l, &mut r, &ry[4..], &mut pad));
    pt.extend(&y);
    let h1 = {
        let rv = tens(&y[4..], &ry[4..], 1, a[IW], 81);
        tv[nt0..].iter().fold(l[0], |m, u| m + u.2 * rv[u.0 as usize])
    };
    tm!("lincheck");
    let (er, ej, eh) = (
        tens(&y[4..4 + nr], &rw, 0, F::I, r_),
        tens(&y[4 + nr..7 + nr], &R3, 0, F::I, 27),
        tens(&y[7 + nr..], &ry[7 + nr..], 0, F::I, s.h),
    );
    let mut ew = vec![F::O; r_ * 27 * s.h];
    ew.par_chunks_mut(r_).enumerate().for_each(|(c, o)| {
        let x = ej[c % 27] * eh[c / 27];
        for i in 0..r_ {
            o[i] = er[i] * x;
        }
    });
    if rank2(&(81..HB).map(|u| ew[ix(u)]).collect::<Vec<_>>()) < 128 {
        return None;
    }
    let mut bk = vec![F::O; 1024];
    for (u, x) in cx.w.iter().enumerate() {
        let e = ew[ix(u)];
        for q in 0..4 {
            bk[256 * q + (x >> (8 * q) & 255) as usize] += e;
        }
    }
    let mut sv = [F::O; 32];
    for (i, x) in bk.iter().enumerate() {
        addbits(&mut sv[i / 256 * 8..], i as u32 & 255, *x);
    }
    let mut ct: Vec<F> =
        (0..32).map(|q| (0..32).fold(F::O, |m, v| m + frobf(eb[v], 128 - q).mulk(t.dual[v]))).collect();
    let mut z: Vec<F> = (0..32)
        .map(|q| ct[q] * frobf((0..32).fold(F::O, |m, v| m + sv[v] * frobf(F::k(t.c[v]), q)), 128 - q))
        .collect();
    let mut rho = F::O;
    for (h, f) in [(8, 0), (2, 1), (1, 1)] {
        let m: Vec<F> = z.chunks(h).skip(f).map(|c| c.iter().rev().fold(F::O, |m, x| m.sq() + *x)).collect();
        rho = tr.el(&m, 2);
        let zl = z.len();
        let c = |q: usize| frobf(rho.pow(q % zl / h), 128 - q % h);
        for q in 0..32 {
            ct[q] = ct[q] * c(q);
        }
        z = (0..h).map(|i| (i..zl).step_by(h).fold(F::O, |m, q| m + c(q) * z[q])).collect();
    }
    let kap = rho.sq();
    pt.push(kap);
    let phi = Lin::new(
        &(0..128)
            .map(|i| {
                let mut x = frobf(F::n(1 << i), 97);
                let mut a = Wide::z();
                for q in (0..32).rev() {
                    a.mac(x, ct[q]);
                    x = x.sq();
                }
                a.red()
            })
            .collect::<Vec<_>>(),
    );
    let mut l = vec![F::O; r_ * 27];
    ew.par_iter_mut().for_each(|x| *x = phi.ap(&x.u().to_le_bytes()));
    l.extend(ew);
    for (q, x) in padw(s, &pt, kap).iter().enumerate() {
        for a in 0..4 {
            l[ix((s.t + 1) * w + 4 * q + a)] = *x * t.th[a];
        }
    }
    let mut r = vec![F::O; l.len()];
    for d in 0..k {
        for i in 0..w {
            r[ix(d * w + i)] = F::k(ub[d * (w + 8) + i]);
        }
    }
    let pm = |d: usize, e: usize| F::n(co.pm[4 * d + 2 * e] as u128 | (co.pm[4 * d + 2 * e + 1] as u128) << 64);
    let mut j = s.t;
    let z = mrounds(&mut tr, &mut l, &mut r, &rw, &mut || {
        j += 1;
        pm(j - 1, 0)
    });
    let lp = roww(s, &z);
    let cj = |d: usize| d % mu + 27 * (d / mu);
    let mut e = [F::O; 3];
    for d in 0..k {
        e[1] += l[cj(d)] * pm(d, 0);
        e[2] += l[cj(d)] * pm(d, 1);
    }
    for (i, x) in lp.iter().enumerate() {
        e[0] += *x * r[cj(s.t + i)];
        e[1] += *x * pm(s.t + i, 1);
    }
    let b = tr.el(&e, 2);
    let zf = tens(&z, &rw, 0, F::I, 9);
    if b == F::O
        || lp[0] == F::O
        || l[cj(k - 1)] == F::O
        || rank2(&(0..288).map(|i| zf[i / 32].mulk(t.c[i % 32])).collect::<Vec<_>>()) < 128
    {
        return None;
    }
    for x in l.iter_mut() {
        *x = *x * b;
    }
    for (i, x) in lp.iter().enumerate() {
        l[cj(s.t + i)] += *x;
    }
    let gg: Vec<F> = (0..k).map(|d| r[cj(d)] + b * (pm(d, 0) + b * pm(d, 1))).collect();
    for d in 0..k {
        r[cj(d)] = gg[d];
    }
    tr.view.extend(gg.iter().flat_map(|x| [x.lo(), x.hi()]));
    let u = mrounds(&mut tr, &mut l, &mut r, &R3[..3], &mut || F::O);
    pt.extend(z);
    pt.push(b);
    pt.extend(&u);
    r.push(h1);
    r.extend(h23(s, &pt));
    if op.cheat == 4 {
        let i = r.len() - 1;
        r[i] += F::I;
        let x = r[1] * r[0].inv();
        r[i - 1] += x;
    }
    let ze = tr.el(&r, gzeta(s));
    if ze.hi() == 0 {
        return None;
    }
    let zi = zdec(ze);
    let ut = tens(&u, &R3, 0, F::I, mu);
    let mut g2 = vec![0u32; s.k2()];
    for d in 0..k {
        for j in 0..mu {
            let x = zi.ap(&(gg[d] * ut[j]).u().to_le_bytes()).ws();
            for a in 0..4 {
                g2[d + a * mu + mu - 1 - j] ^= x[a];
            }
        }
    }
    if op.cheat == 6 {
        g2[0] ^= 1;
    }
    tr.view.extend(g2.iter().map(|x| enc(*x as u64)));
    tm!("ring+rows+gadget");
    tr.ab(&g2, s.z, &|c| (0..s.t).all(|j| posn(s, c, j).2));
    tm!("grind");
    for j in 0..s.t {
        let (d, ix, _) = posn(s, &tr.cv, j);
        let c = column(s, &msg, &co.u0, enc(ix));
        tr.view.extend(&c);
        if let Some(t) = &tree {
            t.open(s, &c, &tmx, &co.salt, j, &d, &mut tr.pf);
        }
    }
    for j in 0..op.extra {
        tr.view.extend(column(s, &msg, &co.u0, enc((1 << 30) + j as u64)));
    }
    tm!("open");
    let _ = t0;
    Some(Out { pf: tr.pf, view: tr.view, ends, ee, times })
}
