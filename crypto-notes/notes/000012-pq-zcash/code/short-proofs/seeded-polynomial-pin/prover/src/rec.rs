//! The recursive system: a base circuit, and a circuit that verifies one or two proofs of the same system.
use crate::{b3::*, cx::*, field::*, hash::*, matrix::*, prove::*, verify::*};
use rayon::prelude::*;
#[derive(Clone)]
pub struct Wit {
    pub w: Vec<u32>,
    pub vals: Vec<F>,
    pub lanes: Vec<Lane>,
    pub x: [u32; 8],
    pub ok: bool,
    pub n: Cnt,
}
fn wit(c: Cx, x: [u32; 8]) -> Wit {
    Wit { w: c.w, vals: c.vals, lanes: c.lanes, x, ok: c.ok, n: c.n }
}
fn chain(c: &mut Cx, n: usize, data: &[u64], tag: u32) -> usize {
    let mut o = c.inst();
    for i in 0..n {
        let a = if i == 0 { 0 } else { 8 };
        for q in a..24 {
            c.w[o + q] = data[(24 * i + q) % data.len()] as u32;
        }
        c.tweak(o, tw(tag, 0, i), Some(&Lf::z()));
        let nx = if i + 1 < n { c.inst() } else { c.alloc(8) };
        c.run(o, nx as u32, NO, true);
        o = nx;
    }
    o
}
/// application: x[0..8] = end of a chain over d0 (8 calls); a second chain over d1 fills the shape and is not published
/// (many witnesses per x)
fn app(m: Mode, s: &Shape, pk: Option<&Pk>, d0: &[u64], d1: &[u64], co: &Coins) -> (Cx, [u32; 8]) {
    let mut c = Cx::new(m, s.ni, s.nc() + 6, &co.pi, &co.y);
    let o = chain(&mut c, 8, d0, 6);
    chain(&mut c, s.ni - 8, d1, 7);
    let vk = pk.map_or([0; 8], |p| p.vk);
    for i in 0..2 {
        let a = c.cell(F::w(&vk[4 * i..]), 4);
        c.publ(1 + i as u32, &a, 0);
        let a = c.f(o + 4 * i);
        c.publ(3 + i as u32, &a, 0);
    }
    for (i, v) in co.rho0.iter().cloned().chain([pk.map_or(F::O, |p| meval(p, &co.rho0))]).enumerate() {
        let a = c.cell(v, 4);
        c.publ(5 + i as u32, &a, 0);
    }
    let x = c.w[o..o + 8].try_into().unwrap();
    (c.finish(s), x)
}
fn interp(mut v: Vec<F>) -> Vec<F> {
    let n = v.len();
    let iv: Vec<u64> = (0..n.next_power_of_two() as u64).map(|i| kinv(enc(i))).collect();
    for j in 1..n {
        for i in (j..n).rev() {
            v[i] = (v[i] + v[i - 1]).mulk(iv[i ^ (i - j)]);
        }
    }
    let mut p = vec![F::O; n];
    for i in (0..n).rev() {
        let x = enc(i as u64);
        for d in (1..n - i).rev() {
            p[d] = p[d - 1] + p[d].mulk(x);
        }
        p[0] = p[0].mulk(x) + v[i];
    }
    p
}
fn rec(
    m: Mode,
    s: &Shape,
    pk: Option<&Pk>,
    ch: &[&Obj],
    napp: usize,
    co: &Coins,
    sel: bool,
    merge: bool,
) -> (Cx, [u32; 8], Vec<Vec<F>>) {
    let mut c = Cx::new(m, s.ni, s.nc() + 6, &co.pi, &co.y);
    let vk = pk.map_or([0; 8], |p| p.vk);
    let cl: Vec<Claims> = ch.iter().map(|o| verify(&mut c, s, &vk, o)).collect();
    c.part("deferral");
    let (mut xs, mut x) = (cl[0].x.clone(), ch[0].x);
    if ch.len() == 2 {
        let o = c.inst();
        c.zeros(o, o + 8);
        for i in 0..4 {
            c.w[o + 8 + 4 * i..][..4].copy_from_slice(&cl[i / 2].x[i % 2].v.ws());
            let a = c.f(o + 8 + 4 * i);
            c.eq(&a, &cl[i / 2].x[i % 2]);
        }
        c.tweak(o, tw(8, 0, 0), Some(&Lf::z()));
        let d = c.alloc(8);
        c.run(o, d as u32, NO, true);
        if sel {
            let so = c.alloc(1);
            c.w[so] = merge as u32;
            let sb = c.bit(so, 0);
            for i in 0..2 {
                let df = c.f(d + 4 * i).a(&cl[0].x[i]);
                xs[i] = c.dotc(&[(&sb, &df)], &cl[0].x[i], 4);
            }
        } else {
            assert!(merge);
            for i in 0..2 {
                xs[i] = c.f(d + 4 * i);
            }
        }
        if merge {
            x = c.w[d..d + 8].try_into().unwrap();
        }
        for i in 0..2 {
            c.eq(&cl[0].vk[i], &cl[1].vk[i]);
        }
    }
    if napp > 0 {
        chain(&mut c, napp, &co.key, 7);
    }
    for i in 0..2 {
        c.publ(1 + i as u32, &cl[0].vk[i], 0);
        c.publ(3 + i as u32, &xs[i], 0);
    }
    let p: Vec<&Vec<Lf>> = cl.iter().flat_map(|k| k.pt.iter()).collect();
    let (nn, nc) = (p.len() + 1, s.nc());
    let pv: Vec<Vec<F>> = p.iter().map(|v| v.iter().map(|x| x.v).collect()).chain([co.rho0.clone()]).collect();
    for i in 0..nc {
        for (n, v) in p.iter().enumerate() {
            c.publ(5 + i as u32, &v[i], 1 + n as u16);
        }
        let a = c.cell(co.rho0[i], 4);
        c.publ(5 + i as u32, &a, nn as u16);
    }
    let nq = (nn - 1) * s.dm() + 1;
    let q = pk.map_or(vec![F::O; nq], |pk| {
        interp(
            (0..nq)
                .into_par_iter()
                .map(|i| {
                    let e = F::k(enc(i as u64));
                    let l = lag(nn, &[F::I, e, e.sq(), e.sq() * e, e.frob(2)]);
                    meval(pk, &(0..nc).map(|j| (0..nn).fold(F::O, |m, n| m + l[n] * pv[n][j])).collect::<Vec<_>>())
                })
                .collect(),
        )
    });
    let qc: Vec<Lf> = q.iter().map(|x| c.cell(*x, 4)).collect();
    for (d, a) in qc.iter().enumerate() {
        c.publ(5 + nc as u32, a, 8 + d as u16);
    }
    c.tag = "deferred claim";
    for (n, v) in p.iter().enumerate() {
        let mut l = v[nc].a(&qc[0]);
        if n > 0 {
            let a = F::k(enc(n as u64));
            for d in 1..nq {
                let u = qc[d].s(a.pow(d % 3));
                l.v += u.v;
                l.t.extend(u.t);
            }
        }
        c.zero(&l);
    }
    c.part("fin");
    (c.finish(s), x, pv)
}
pub struct Sys {
    pub pk: Pk,
    pub napp: usize,
    pub cnt: Cnt,
    pub sel: bool,
}
impl Sys {
    pub fn new(s: &Shape, ell: usize, napp: usize) -> Sys {
        Sys::with(s, ell, napp, true)
    }
    /// sel = false: a two-input circuit without the selector bit, which always merges
    pub fn with(s: &Shape, ell: usize, napp: usize, sel: bool) -> Sys {
        let co = Coins::new(s, &[0; 4]);
        let a = app(Mode::Setup, s, None, &[0], &[0], &co).0;
        let d = Obj { c: 0, x: [0; 8], pf: vec![0; plen(s)] };
        let (r, cnt) = if ell > 0 {
            let r = rec(Mode::Setup, s, None, &vec![&d; ell], napp, &co, sel, true).0;
            (r.c, r.n)
        } else {
            (a.c.clone(), a.n.clone())
        };
        let mut h = [0u32; 26];
        for c in [&a.c, &r] {
            let t = format!(
                "{:?}{:?}{:?}{:?}{:?}{:?}{:?}{:?}",
                s,
                c.types,
                c.atoms,
                c.forms,
                c.ent,
                c.lin,
                c.dest,
                c.lanes.iter().map(|l| (&l.gp, &l.y, &l.g, &l.x0, &l.y1)).collect::<Vec<_>>()
            );
            for b in t.as_bytes().chunks(64) {
                let mut m = [0u8; 64];
                m[..b.len()].copy_from_slice(b);
                h[8..24].copy_from_slice(&unsafe { std::mem::transmute::<_, [u32; 16]>(m) });
                let o = comp(&h);
                h[..8].copy_from_slice(&o[..8]);
                h[24] += 1;
            }
        }
        Sys { pk: Pk { s: s.clone(), ci: [a.c, r], vk: h[..8].try_into().unwrap(), ell }, napp, cnt, sel }
    }
    pub fn appw(&self, d0: &[u64], d1: &[u64], co: &Coins) -> Wit {
        let (c, x) = app(Mode::Wit, &self.pk.s, Some(&self.pk), d0, d1, co);
        wit(c, x)
    }
    pub fn recw(&self, ch: &[&Obj], co: &Coins) -> (Wit, Vec<Vec<F>>) {
        let (c, x, p) = rec(Mode::Wit, &self.pk.s, Some(&self.pk), ch, self.napp, co, self.sel, true);
        (wit(c, x), p)
    }
    /// two-input circuit with the selector off: the output statement is that of the first input
    pub fn keepw(&self, ch: &[&Obj], co: &Coins) -> Wit {
        let (c, x, _) = rec(Mode::Wit, &self.pk.s, Some(&self.pk), ch, self.napp, co, self.sel, false);
        wit(c, x)
    }
    pub fn fin(&self, c: u32, w: Wit, co: &Coins, op: &Opt) -> (Obj, Out) {
        let x = w.x;
        let o = prove(&self.pk, c, w, &x, co, op).expect("not Good: restart");
        (Obj { c, x, pf: o.pf.clone() }, o)
    }
    pub fn leaf(&self, d0: &[u64], d1: &[u64], seed: &Dg) -> Obj {
        let co = Coins::new(&self.pk.s, seed);
        self.fin(0, self.appw(d0, d1, &co), &co, &Opt::default()).0
    }
    pub fn rerand(&self, ch: &[&Obj], seed: &Dg) -> Option<Obj> {
        if ch.len() != self.pk.ell || ch.iter().any(|o| o.pf.len() != plen(&self.pk.s)) {
            return None;
        }
        let co = Coins::new(&self.pk.s, seed);
        let w = self.recw(ch, &co).0;
        if !w.ok {
            return None;
        }
        Some(self.fin(1, w, &co, &Opt::default()).0)
    }
    pub fn check(&self, o: &Obj) -> (bool, &'static str, Cnt) {
        if o.pf.len() != plen(&self.pk.s) {
            return (false, "length", Cnt::default());
        }
        let mut c = Cx::new(Mode::Native, 2000, 0, &[], &[]);
        let k = verify(&mut c, &self.pk.s, &self.pk.vk, o);
        for (p, t) in k.pt.iter().zip(["hint", "acc"]) {
            c.tag = t;
            let v: Vec<F> = p.iter().map(|x| x.v).collect();
            c.req(meval(&self.pk, &v) == v[v.len() - 1]);
        }
        (c.ok, c.why, c.n)
    }
}
