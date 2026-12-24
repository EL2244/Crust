//! Instances for the proof-system tests and benchmark: random public matrices, short witnesses.
#![allow(dead_code)]
use sylvanite_core::nizk::*;
use sylvanite_core::nizk_a::ParamsA;
use sylvanite_core::nizk_pk::{ParamsPk, PkStmt};
use sylvanite_core::nizk_proj::{gather, Proj};
use sylvanite_core::nizk_stmt::*;
use sylvanite_core::nizk_vec::*;
use sylvanite_core::ntt::Ntt;
use sylvanite_core::params::*;
use sylvanite_core::params::HW;
pub use sylvanite_core::suites::*;
use sylvanite_core::xof::{hash, Digest, Stream, Xof};
use sylvanite_core::zq::Zq;

pub struct Rng(pub Stream);
impl Rng {
    pub fn new(seed: u64) -> Rng { Rng(Stream::new(99, &[seed; HW], 0)) }
    pub fn w(&mut self) -> u64 { self.0.word() }
    pub fn f(&mut self, z: &Zq) -> u64 { self.w() % z.q }
    pub fn fs(&mut self, z: &Zq, n: usize) -> Vec<u64> { (0..n).map(|_| self.f(z)).collect() }
    pub fn digest(&mut self) -> Digest { core::array::from_fn(|_| self.w()) }
    pub fn gauss(&mut self, sd: f64) -> i64 {
        let u = ((self.w() >> 11) + 1) as f64 / 9007199254740993.0;
        let v = (self.w() >> 11) as f64 / 9007199254740992.0;
        (sd * (-2.0 * u.ln()).sqrt() * (6.283185307179586 * v).cos()).round() as i64
    }
    pub fn gs(&mut self, z: &Zq, n: usize, sd: f64) -> Vec<u64> { (0..n).map(|_| z.from_i64(self.gauss(sd))).collect() }
    pub fn cbd(&mut self, n: usize) -> Vec<i64> {
        (0..n).map(|_| { let x = self.w(); (x & 3).count_ones() as i64 - ((x >> 2) & 3).count_ones() as i64 }).collect()
    }
}

pub struct Env { pub s: Suite, pub z: Zq, pub t: Ntt, pub th: Vec<u64>, pub tinv: Vec<u64> }
pub fn env(s: &Suite) -> Env {
    let z = Zq::new(s.q);
    let lg = s.deg.trailing_zeros() as usize;
    let t = Ntt::new(&z, lg, z.pow(s.prim, (s.q - 1) >> (lg + 1)));
    let mut th = vec![0u64; s.deg];
    for i in 0..s.d { th[i * s.s] = z.from_i64(s.t[i] as i64); }
    t.fwd(&z, &mut th);
    let tinv = th.iter().map(|&x| z.inv(x)).collect();
    Env { s: *s, z, t, th, tinv }
}
pub struct Pk { pub a: Vec<Vec<u64>>, pub b: Vec<Vec<u64>>, pub u: Vec<Vec<u64>>, pub v: Vec<Vec<u64>> }
impl Pk {
    pub fn random(e: &Env, r: &mut Rng) -> Pk {
        let s = &e.s;
        let mut m = |n: usize| (0..n).map(|_| r.fs(&e.z, s.deg)).collect::<Vec<_>>();
        Pk { a: m(s.n * s.n), b: m(s.n * s.m), u: m(s.n * s.tau * s.m), v: m(s.m * s.tau * s.m) }
    }
    pub fn stmt(&self, e: &Env) -> PkStmt { PkStmt { a: self.a.clone(), b: self.b.clone(), u: self.u.clone(), v: self.v.clone(), tinv: e.tinv.clone() } }
    pub fn h0(&self) -> Digest { hash(7, &[concat(&self.a), concat(&self.b), concat(&self.u), concat(&self.v)].concat()) }
    /// Sets U and V from the secret elements (NTT form).
    pub fn link(&mut self, e: &Env, xs: &[Vec<u64>]) {
        let (s, z) = (&e.s, &e.z);
        let cols = s.tau * s.m;
        for j in 0..cols { for c in 0..s.deg {
            for i in 0..s.n {
                let mut t = xs[(s.n + i) * cols + j][c];
                for l in 0..s.n { t = z.add(t, z.mul(self.a[l * s.n + i][c], xs[l * cols + j][c])); }
                self.u[i * cols + j][c] = t;
            }
            for i in 0..s.m {
                let mut t = xs[(2 * s.n + i) * cols + j][c];
                for l in 0..s.n { t = z.add(t, z.mul(self.b[l * s.m + i][c], xs[l * cols + j][c])); }
                if j % s.m == i { t = z.add(t, z.mul(e.tinv[c], xs[(2 * s.n + s.m) * cols + j / s.m][c])); }
                self.v[i * cols + j][c] = t;
            }
        } }
    }
}
pub fn ring_mul(e: &Env, fh: &[u64], v: &[u64]) -> Vec<u64> {
    let n = v.len() / e.s.deg;
    let x: Vec<u64> = ntt_many(&e.z, &e.t, v, e.s.deg, n, false).iter().flat_map(|a| a.iter().zip(fh).map(|(&a, &b)| e.z.mul(a, b)).collect::<Vec<_>>()).collect();
    intt_many(&e.z, &e.t, &x, e.s.deg, n, false)
}
pub fn norm2(z: &Zq, v: &[u64]) -> f64 { v.iter().map(|&x| (z.centre(x) as f64).powi(2)).sum() }

/// A client instance: the statement (key, kid, hh, u, v), the witness w and the masks y of the projections.
pub struct Client { pub p: ParamsA, pub key: Vec<Vec<Vec<u64>>>, pub kid: Digest, pub hh: Vec<u64>, pub u: Vec<u64>, pub v: Vec<u64>, pub w: Vec<u64>, pub y: Vec<u64> }
impl Client {
    pub fn h0(&self) -> Digest { hash(5, &[&self.kid[..], &self.hh, &self.u, &self.v].concat()) }
    pub fn prove(&self, e: &Env, seed: &Digest) -> Option<Vec<u64>> {
        client_prove(&e.z, &e.t, &self.p, &self.key, &e.th, &e.tinv, &self.hh, &self.h0(), &self.u, &self.v, &self.w, &self.y, u128::MAX >> 1, u128::MAX >> 1, seed)
    }
    pub fn verify(&self, e: &Env, pf: &[u64]) -> bool {
        client_verify(&e.z, &e.t, &self.p, &self.key, &e.th, &e.tinv, &self.hh, &self.h0(), &self.u, &self.v, pf)
    }
}
/// The mask width that puts the expected squared norm of z at 0.85 of its bound, given |s|^2.
pub fn mask_sd(p: &Proj, s2: f64) -> f64 { (0.85 * p.zsq as f64 / p.rows as f64 - s2 / 2.0).max(1.0).sqrt() }
/// Witness entries are sized so that R s takes about a tenth of the squared norm bound.
pub fn client(e: &Env, pk: &Pk, r: &mut Rng) -> Client {
    let (s, z) = (&e.s, &e.z);
    let p = params_a(s, z);
    let sh = p.shape;
    let key = key_matrix(z, &sh, &pk.stmt(e), &e.th);
    let b1 = 0.2 * p.p1.zsq as f64 / p.p1.rows as f64;
    let b2 = 0.2 * p.p2.zsq as f64 / p.p2.rows as f64;
    let (lr, lm) = (s.cts * s.n * s.deg, s.m * s.deg);
    let sr = (b1 / (3 * lr) as f64).sqrt();
    let mut h = vec![0u64; s.deg];
    for i in 0..s.d { h[i * s.s] = z.from_i64(r.gauss(1.0)); }
    let mut hh = h.clone();
    e.t.fwd(z, &mut hh);
    let mut w = r.gs(z, lr, sr);
    for _ in 0..s.cts {
        let b0 = r.gs(z, lm, 8.0);
        w.extend(&b0);
        if s.tau == 2 { let ex = r.gs(z, lm, 1.0); w.extend(vadd(z, &ring_mul(e, &e.th, &ex), &ring_mul(e, &hh, &b0))); }
    }
    let x0: Vec<u64> = hh.iter().zip(&e.tinv).map(|(&a, &b)| z.mul(a, b)).collect();
    let mw = forward(z, &e.t, &sh, &key, &x0, &vscale(z, &e.tinv, z.q - 1), &w);
    let (ev, wh) = (r.gs(z, lr, sr), r.gs(z, s.cts * lm, (b2 / (s.cts * lm) as f64).sqrt()));
    let u = vadd(z, &mw[..lr], &ev);
    let v = ring_mul(e, &e.tinv, &vadd(z, &mw[lr..lr + s.cts * lm], &wh));
    let all = [&w[..], &ev, &wh, &vscale(z, &mw[lr + s.cts * lm..], z.q - 1)].concat();
    let mut y = r.gs(z, s.j1, mask_sd(&p.p1, norm2(z, &gather(z, &p.p1.segs, &all))));
    y.extend(r.gs(z, s.j2, mask_sd(&p.p2, norm2(z, &wh))));
    Client { p, key, kid: pk.h0(), hh, u, v, w, y }
}

/// Secret key elements in coefficient form: CBD(2) entries and small k~ in R_d.
pub fn key_secret(e: &Env, r: &mut Rng, ksd: f64) -> Vec<i64> {
    let s = &e.s;
    let mut x = r.cbd((2 * s.n + s.m) * s.tau * s.m * s.deg);
    for j in 0..s.tau * s.deg { x.push(if j % s.s == 0 { r.gauss(ksd) } else { 0 }); }
    x
}
pub fn to_ntt(e: &Env, x: &[i64]) -> Vec<Vec<u64>> { ntt_many(&e.z, &e.t, &e.z.vfrom_i64(x), e.s.deg, x.len() / e.s.deg, false) }
pub fn guard_mask(e: &Env, p: &ParamsPk, x: &[i64], r: &mut Rng) -> Vec<u64> {
    r.gs(&e.z, p.guard.rows, mask_sd(&p.guard, x.iter().map(|&v| (v * v) as f64).sum()))
}
pub fn suites() -> [(&'static str, Suite); 4] { [("P192T", P192T), ("V192", V192), ("V192T", V192T), ("B192", B192)] }
/// The suite with fewer leaves and grinding bits, for fast tests.
pub fn small(mut s: Suite) -> Suite { s.client.log_d = 10; s.pk.log_d = 10; s.client.grind = 4; s.pk.grind = 4; s }
/// A key that passes the certificate, its proof, and the number of restarts.
pub fn keygen(e: &Env, p: &ParamsPk, pk: &mut Pk, r: &mut Rng) -> (Vec<i64>, Vec<u64>, usize) {
    let ksd = (0.8 * e.s.pk.groups[2].f2 as f64 / (e.s.tau * e.s.d) as f64).sqrt();
    for i in 0..100 {
        let x = key_secret(e, r, ksd);
        let xs = to_ntt(e, &x);
        pk.link(e, &xs);
        let y = guard_mask(e, p, &x, r);
        if let Some(pf) = pk_prove(&e.z, &e.t, p, &pk.stmt(e), &pk.h0(), &xs, &y, &r.digest()) { return (x, pf, i); }
    }
    panic!("no key")
}

/// A section of a proof: name, first word, number of values, bits per value.
pub type Section = (&'static str, usize, usize, u32);
pub fn get(w: &[u64], bit: usize, n: u32) -> u64 { (0..n as usize).map(|b| ((w[(bit + b) / 64] >> ((bit + b) % 64)) & 1) << b).sum() }
pub fn set(w: &mut [u64], bit: usize, n: u32, v: u64) {
    for b in 0..n as usize { let (i, o) = ((bit + b) / 64, (bit + b) % 64); w[i] = (w[i] & !(1 << o)) | (((v >> b) & 1) << o); }
}
/// Every mutation of a valid proof must be rejected. The last two sections are the columns and the siblings.
pub fn mutate_all(z: &Zq, pf: &[u64], secs: &[Section], r: &mut Rng, every_word: bool, ok: &dyn Fn(&[u64]) -> bool) {
    assert!(ok(pf));
    let bad = |what: String, f: &dyn Fn(&mut Vec<u64>)| { let mut w = pf.to_vec(); f(&mut w); assert!(w != pf, "{what}: unchanged"); assert!(!ok(&w), "accepted: {what}"); };
    let mut plus_q = 0;
    for &(name, o, n, b) in secs {
        let (lo, len) = (64 * o, n * b as usize);
        let mut at = vec![0, len - 1, b as usize - 1];
        at.extend((0..6).map(|_| r.w() as usize % len));
        at.extend(len..len.next_multiple_of(64));
        for i in at { bad(format!("{name} bit {i}"), &|w| w[(lo + i) / 64] ^= 1 << ((lo + i) % 64)); }
        if b == z.bits {
            bad(format!("{name} all ones"), &|w| set(w, lo, b, (1 << b) - 1));
            bad(format!("{name} = q"), &|w| set(w, lo + len - b as usize, b, z.q));
            for i in (0..n).filter(|i| get(pf, lo + i * b as usize, b) + z.q < 1 << b) {
                plus_q += 1;
                bad(format!("{name} value {i} + q"), &|w| { let p = lo + i * b as usize; let v = get(w, p, b); set(w, p, b, v + z.q) });
            }
        }
        if n > 1 && get(pf, lo, b) != get(pf, lo + b as usize, b) {
            bad(format!("{name} swap"), &|w| { let (x, y) = (get(w, lo, b), get(w, lo + b as usize, b)); set(w, lo, b, y); set(w, lo + b as usize, b, x) });
        }
        for d in [0, 1] { bad(format!("cut at {name} + {d}"), &|w| w.truncate((o + d).min(pf.len() - 1))); }
        bad(format!("{name} zero"), &|w| { w[o..o + len.div_ceil(64)].fill(0); if name == "nonce" { w[o] = pf[o] + 1 } });
    }
    println!("values with room for + q: {plus_q}");
    let sib = secs[secs.len() - 1].1;
    for k in 1..=13 { bad(format!("cut {k}"), &|w| w.truncate(pf.len() - k)); bad(format!("extend {k}"), &|w| w.resize(pf.len() + k, 0)); }
    bad("repeat last sibling".into(), &|w| w.extend_from_slice(&pf[pf.len() - HW..]));
    bad("swap siblings".into(), &|w| for i in 0..HW { w.swap(sib + i, sib + HW + i) });
    bad("drop first sibling".into(), &|w| { w.drain(sib..sib + HW); });
    bad("insert sibling".into(), &|w| { w.splice(sib..sib, [0u64; HW]); });
    bad("all ones".into(), &|w| w.fill(u64::MAX));
    bad("all zero".into(), &|w| w.fill(0));
    for _ in 0..20 { let n = r.w() as usize % (2 * pf.len()); let w: Vec<u64> = (0..n).map(|_| r.w()).collect(); assert!(!ok(&w)); }
    if every_word { for i in 0..pf.len() { let b = r.w() % 64; bad(format!("word {i} bit {b}"), &|w| w[i] ^= 1 << b); } }
}
/// Row-reduced vectors; insert returns whether v was independent of them.
pub struct Span(pub Vec<Option<Vec<u64>>>);
impl Span {
    pub fn new(n: usize) -> Span { Span(vec![None; n]) }
    pub fn insert(&mut self, z: &Zq, mut v: Vec<u64>) -> bool {
        for c in 0..v.len() {
            let f = v[c];
            if f == 0 { continue; }
            match &self.0[c] {
                Some(r) => for j in c..v.len() { v[j] = z.sub(v[j], z.mul(f, r[j])); },
                None => { let i = z.inv(f); self.0[c] = Some(v.iter().map(|&x| z.mul(x, i)).collect()); return true; }
            }
        }
        false
    }
}
/// x with m x = b, for an invertible square matrix.
pub fn solve(z: &Zq, m: &[Vec<u64>], b: &[u64]) -> Vec<u64> {
    let n = b.len();
    let mut a: Vec<Vec<u64>> = m.iter().zip(b).map(|(r, &x)| [&r[..], &[x]].concat()).collect();
    for c in 0..n {
        let p = (c..n).find(|&r| a[r][c] != 0).unwrap();
        a.swap(c, p);
        let i = z.inv(a[c][c]);
        a[c] = vscale(z, &a[c], i);
        for r in 0..n { if r != c { a[r] = vsub(z, &a[r], &vscale(z, &a[c], a[r][c])); } }
    }
    a.iter().map(|r| r[n]).collect()
}
