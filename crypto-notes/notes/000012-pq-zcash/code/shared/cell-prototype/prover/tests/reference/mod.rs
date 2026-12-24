//! Slow reference prover for wide shapes, written from the verifier: every message is the true polynomial, from full tables.
#![allow(dead_code)]
use prover::{block::*, circuit::*, field::*, hash::*, pcs::*, prove::*, verify::*, wide::*}; use rayon::prelude::*;
pub struct Rng(pub u64); impl Rng { pub fn n(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15); let mut z = self.0; z = (z ^ z >> 30).wrapping_mul(0xbf58476d1ce4e5b9); z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb); z ^ z >> 31 }
    pub fn f(&mut self) -> F { F([self.n(), self.n(), self.n()]) } }
/// carries and outputs of one block from its inputs
pub fn trace2(z: &mut [u64]) { let u = |z: &[u64], q: usize| (z[q / 2] >> (32 * (q & 1))) as u32; let one = 0u32.wrapping_sub((z[167] >> 56 & 1) as u32); let mut m: Vec<u32> = (336..352).map(|q| u(z, q)).collect();
    let mut s: Vec<u32> = (352..360).map(|q| u(z, q)).chain([0x6A09E667 & one, 0xBB67AE85 & one, 0x3C6EF372 & one, 0xA54FF53A & one, u(z, 332), u(z, 333), u(z, 334) & 255, u(z, 335) & 255]).collect();
    for j in (0..166).chain(184..194) { z[j] = 0; }
    for r in 0..7 { for i in 0..8 { let (a, d) = (i % 4, i / 4); let (b, c, e) = (4 + (a + d) % 4, 8 + (a + 2 * d) % 4, 12 + (a + 3 * d) % 4); let mut sl = 12 * r + 6 * d;
        let mut add = |x: u32, y: u32| { let t = x as u64 + y as u64; z[2 * (if sl == 83 { 94 } else { sl }) + a / 2] |= ((t ^ x as u64 ^ y as u64) >> 1) << (32 * (a & 1)); sl += 1; t as u32 };
        for (x, r1, r2) in [(m[2 * i], 16, 12), (m[2 * i + 1], 8, 7)] { s[a] = add(s[a], s[b]); s[a] = add(s[a], x); s[e] = (s[e] ^ s[a]).rotate_right(r1); s[c] = add(s[c], s[e]); s[b] = (s[b] ^ s[c]).rotate_right(r2); } }
        m = PERM.iter().map(|&i| m[i]).collect(); }
    for i in 0..4 { z[184 + i] = (s[2 * i] ^ s[2 * i + 8]) as u64 | ((s[2 * i + 1] ^ s[2 * i + 9]) as u64) << 32; z[190 + i] = z[176 + i] ^ (s[2 * i + 8] as u64 | (s[2 * i + 9] as u64) << 32); } }
/// k copies of a chain of n calls with products, a dot gate, a node and a comparison
pub fn demo(c: &mut Cx, k: usize, n: usize, s: u64, lvl: u64) { c.parallel(40, k); let key = c.digest(&[s, 1, 2, 3]); let mut o = vec![];
    for i in 0..k { o.push(c.copy(i, |c| { let mut x = c.digest(&[s, i as u64, 5, 6]); let mut f = Fv::pack(&key);
        for j in 0..n as u64 { if j % 3 == 0 { let (a, b) = (c.bit(x[0].v() % 3 == 1), c.bit(x[0].v() % 3 == 2)); c.enforce(a.f(), b.f(), &Fv::default()); let t = c.ck(tweak(T_APP, 0, 1, j)); x = c.node(&t, &x, &a, &b, [&[j, 1, s, 2], &[9, j, 9, s]]); }
            else { x = c.hw(tweak(T_APP, 0, 0, j), &[&x[..], &key].concat()); let u = Fv::pack(&x); let v = c.mul(&u, &f); f = c.dot([(&u, &v), (&v, &v), (&f, &u)], &f); } }
        let (p, q) = (c.word(i as u64 & 15), c.word(7)); let l = c.less(&[p], &[q]); (x, f, l) })); }
    let mut x = key.clone(); let mut f = Fv::default(); for y in &o { for i in 0..4 { x[i] = x[i].xor(&y.0[i]).xor(&y.2); } f = c.mul_add(&f, &f, &y.1); } let f = c.dot([(&f, &f), (&f, &o[0].1)], &f); c.mul(&f, &f);
    let d = c.hw(tweak(T_APP, 0, 2, 0), &x); for i in 0..4 { c.public(1 + i, &d[i]); } let l = c.word(lvl); c.public(6, &l); }
pub fn make(sh: &str, k: usize, n: usize, s: u64) -> (Circuit, Witness) { let sh = Shape::parse(sh); let mut c = Cx::new(Mode::Setup, &sh); demo(&mut c, k, n, 0, 0); let ci = c.finish().1.unwrap(); let mut c = Cx::new(Mode::Witness, &sh); demo(&mut c, k, n, s, 3); assert!(c.ok); (ci, c.finish().0) }
pub fn full(ci: &Circuit, w: &Witness) -> Vec<u64> { let (st, k) = (ci.sh.words() - 166, 1 << ci.kb); let mut o = vec![0; 256 << ci.sh.nb];
    for b in 0..ci.sh.cap() { let i = if b < ci.tb { b } else { ci.tb + b % k * ((ci.sh.cap() - ci.tb) / k) + (b - ci.tb) / k }; o[256 * b + 166..][..st].copy_from_slice(&w.w[i * st..][..st]); trace2(&mut o[256 * b..][..256]); } o }
pub fn slot(c: &Circuit, s: usize) -> Vec<Vec<(u32, F)>> { let mut o = vec![]; for n in 0..c.rep[s].ptr.len() { for k in 0..1u32 << c.kb { o.push(c.rep[s].row(n).iter().map(|e| (if e.0 as usize >> 8 >= c.tb { e.0 + 256 * k } else { e.0 }, e.1)).collect()); } }
    for n in 0..c.top[s].ptr.len() { o.push(c.top[s].row(n).to_vec()); } o }
fn fft<T: Copy>(a: &mut [T], off: u64, inv: bool, ad: impl Fn(T, T) -> T, mu: impl Fn(T, u64) -> T) { let n = a.len().trailing_zeros() as usize; for jj in 0..n { let j = if inv { jj } else { n - 1 - jj }; let s = 1 << j;
    for p in (0..a.len()).step_by(2 * s) { let w = omega_fast((off + p as u64) >> j); for i in p..p + s { if inv { a[i + s] = ad(a[i + s], a[i]); a[i] = ad(a[i], mu(a[i + s], w)); } else { a[i] = ad(a[i], mu(a[i + s], w)); a[i + s] = ad(a[i + s], a[i]); } } } } }
pub fn ff(a: &mut [F], off: u64, inv: bool) { fft(a, off, inv, |x, y| x + y, |x, k| x.mulk(k)) }
fn grow(mut v: Vec<F>) -> Vec<F> { ff(&mut v, 0, true); v.resize(1024, F::ZERO); ff(&mut v, 0, false); v }
pub fn unit(i: usize) -> F { let mut e = F::ZERO; e.0[i / 64] = 1 << (i % 64); e }
fn horner(p: &[F], x: F) -> F { p.iter().rev().fold(F::ZERO, |s, c| s * x + *c) }
pub fn refprove(ci: &Circuit, key: &Dg, w: &[u64], x: [u64; 8]) -> Option<Vec<u64>> {
    let sh = &ci.sh; let (nb, ng, lt, nr, m0, z0, one) = (sh.nb, sh.ng(), sh.nb - 11, sh.rows, sh.m(0), F::ZERO, F::ONE); assert!(sh.lanes == 1); let lv28 = x[6] << 28; let mut f0 = fmt(sh, 0); f0.sid |= lv28;
    let msg: Vec<u64> = (0..nr << m0).map(|i| w[i / nr / 2 * 256 + 2 * (i % nr) + (i / nr & 1)]).chain([0; 8]).collect(); let cm = commit(&msg, f0, m0, sh.lv[0].d, sh.lv[0].t, &[], &[0; 4], &[]);
    let mut c = Cx::native(); let k0_ = c.cd(key); let mut ch = Ch { tr: Tr::new(&mut c, k0_, T_TR, sh.sid() | lv28, &Kv::default()), c, p: vec![], replay: &[], cheat: Default::default(), mark: F::ZERO, nonce0: 0 }; ch.tr.fresh(&mut ch.c, &x);
    ch.words(&cm.root);
    let th = ch.tr.chal().v; let rho = Fv::pack(&ch.tr.more(&mut ch.c)).v; let ks: Vec<u64> = [ch.tr.more(&mut ch.c), ch.tr.more(&mut ch.c)].concat().iter().map(|k| k.v()).collect();
    // glue
    let ms: Vec<_> = (0..NS).map(|s| slot(ci, s)).collect(); let ev = |s: usize, n: usize| ms[s].get(n).map_or(z0, |r| r.iter().fold(z0, |a, e| a + e.1.mulk(w[e.0 as usize])));
    let mut r: Vec<F> = (3..6).map(|b| F::k(fixed_r(b))).collect(); let mut p = rho; for _ in 0..ng { r.push(p); p = p * p; } let mu = [one, p, p * p];
    let mut tb: Vec<Vec<F>> = (0..6).map(|k| (0..8 << ng).map(|i| { let (n, i) = (i / 8, i % 8); match k { 0..=2 => ev(k, n), 3 => ev(S_DA + i, n).mulk(dot_w(i)), 4 => ev(S_DB + i, n), _ => if i == 0 { ev(S_DC, n).mulk(dot_w(0)) } else { z0 } } }).collect()).collect();
    let mut xz = vec![];
    for b in 0..ng + 3 { let e = eq_table(&r[b + 1..], one); let mut s = [z0; 3]; for (i, e) in e.iter().enumerate() { for l in 0..2 { let (a, bb, c) = (&tb[3 * l][2 * i..], &tb[3 * l + 1][2 * i..], &tb[3 * l + 2][2 * i..]); let u = *e * mu[l + 1];
            s[0] += u * (a[0] * bb[0] + c[0]); s[1] += u * (a[1] * bb[1] + c[1]); s[2] += u * (a[0] + a[1]) * (bb[0] + bb[1]); } }
        assert!(b > 0 || (s[0] + r[0] * (s[0] + s[1])).is_zero());
        let x = ch.send(&[s[0] + s[1] + s[2], s[2]]); xz.push(x); for t in &mut tb { *t = fold1(t, x); } }
    // weights
    let tp: Vec<F> = (0..20).map(|i| th.frob(i)).collect(); let ne = 2 << lt; let u = eq_table(&tp[..3], one); let kk: Vec<Vec<F>> = ks.iter().map(|k| eq_table(&(0..6 + lt).map(|i| F::k(*k).frob(i)).collect::<Vec<_>>(), one)).collect();
    let wx = |e: usize, gt: usize| { let (j, pos) = (gt >> 7 & 7, gt >> 6 & 1 | (e & 1) << 1 | gt >> 10 << 2 | e >> 1 << 6); if j > 5 { z0 } else { (u[j] * kk[j][pos] + u[6] * kk[6][pos] + (u[7] * kk[7][pos]).mulk(1 << (5 - j))).mulk(1 << (gt & 63)) } };
    let blk = |e: usize, d: usize, i: usize| e & 1 | (d & 1) << 1 | i << 2 | d >> 1 << 4 | e >> 1 << 11;
    let mut m = vec![vec![z0; 8]; 512];
    for e in 0..ne { let wc: Vec<[F; 8]> = (0..1 << 14).map(|q| { let mut o = [wx(e, q); 8]; for j in 1..8 { o[j] = o[j - 1].sq(); } o }).collect();
        let uu: Vec<Vec<u64>> = (0..1 << 14).into_par_iter().map(|y| { let mut v: Vec<u64> = (0..256).map(|d| (0..4).fold(0, |s, i| s ^ RV[i] * (w[256 * blk(e, d, i) + (y & 255)] >> (y >> 8) & 1))).collect(); let mut t = v.clone(); if t.iter().any(|a| *a != 0) { fft(&mut t, 0, true, |a, b| a ^ b, kmul); fft(&mut t, 256, false, |a, b| a ^ b, kmul); } v.extend(t); v }).collect();
        m.par_iter_mut().enumerate().for_each(|(pt, m)| { let t = apply2(|y| uu[y][pt], |a, b| a ^ b); let mut s = [Wide::zero(); 8]; for q in 0..1 << 14 { let p = kmul(t[0][q], t[1][q]) ^ t[2][q]; if p != 0 { for j in 0..8 { s[j].acc(wc[q][j].widek(p)); } } } for j in 0..8 { m[j] += s[j].red(); } }); }
    let om: Vec<Vec<F>> = (0..8).map(|j| { let t = eq_table(&tp[j + 3..j + 5], one); eq_table(&tp[j + 5..j + 13], (0..4).fold(z0, |s, i| s + t[i].mulk(THETA[i]))) }).collect();
    let y: Vec<F> = (0..8).map(|j| (0..256).fold(z0, |s, d| s + om[j][d] * m[d][j])).collect(); assert!((0..8).fold(z0, |s, j| s + y[j].frob(7 - j)).is_zero());
    let gam = ch.send(&y[..7]);
    let mut h = vec![z0; 1024]; for j in (0..8).rev() { let (a, b) = (grow(om[j].clone()), grow(m.iter().map(|v| v[j]).collect())); for i in 0..1024 { h[i] = h[i] * gam + a[i] * b[i]; } } ff(&mut h, 0, true); assert!(h[766..].iter().all(|c| c.is_zero()) && h[255] == horner(&y, gam));
    let z = ch.send(&(0..766).filter(|i| *i != 255).map(|i| h[i]).collect::<Vec<_>>()); let mut ten = vec![one]; let mut s = z; for _ in 0..10 { ten.extend(ten.clone().iter().map(|t| *t * s)); s = s * s + s; }
    let lag: Vec<F> = (0..256).map(|a| (0..256).filter(|b| *b != a).fold(one, |s, b| s * (z + F::k(omega(b))))).collect(); let mut gj = vec![]; let mut p = one; for j in 0..8 { gj.push(p * dot(&om[j], &lag)); p = p * gam; }
    let f1: Vec<Vec<F>> = (0..ne).into_par_iter().map(|e| { let mut o = vec![z0; 1 << 14]; for a in 0..256 { for i in 0..4 { let c = lag[a].mulk(RV[i]); for j in 0..256 { let mut v = w[256 * blk(e, a, i) + j]; while v != 0 { o[ix(j, v.trailing_zeros() as usize)] += c; v &= v - 1; } } } } o }).collect();
    let mut t4 = vec![vec![z0; ne << 14]; 4]; for e in 0..ne { let t = apply2(|y| f1[e][y], |a, b| a + b); for q in 0..1usize << 14 { let i = e >> 1 | (e & 1) << lt | (q.reverse_bits() >> 50) << (lt + 1); for k in 0..3 { t4[k][i] = t[k][q]; } let mut v = wx(e, q); for j in 0..8 { t4[3][i] += gj[j] * v; v = v.sq(); } } }
    let mut xs = vec![]; for b in 0..lt + 15 { let mut s = [z0; 4]; for i in (0..t4[0].len()).step_by(2) { let l: [F; 4] = std::array::from_fn(|k| t4[k][i]); let v: [F; 4] = std::array::from_fn(|k| l[k] + t4[k][i + 1]); let q = [l[0] * l[1] + l[2], l[0] * v[1] + l[1] * v[0] + v[2], v[0] * v[1]]; for k in 0..3 { s[k] += l[3] * q[k]; s[k + 1] += v[3] * q[k]; } }
        if b == 0 { assert!(s[1] + s[2] + s[3] == dot(&h, &ten)); }
        let x = ch.send(&[s[0], s[2], s[3]]); xs.push(x); for t in &mut t4 { *t = fold1(t, x); } }
    let er = eq_table(&xz[3..], one); let ep = eq_table(&xz[..3], one);
    let al = ch.send(&[t4[0][0], t4[1][0], t4[2][0], tb[0][0], tb[1][0], tb[3][0], tb[4][0]]); let mut ap = vec![one]; for i in 0..9 { ap.push(ap[i] * al); }
    let gp: Vec<F> = xs[lt + 1..].iter().rev().copied().collect(); let ee = eq_table(&[&xs[lt..lt + 1], &xs[..lt]].concat(), one);
    let mut mm = left2([ap[1], ap[2], one], &eq_table(&gp[..6], one), &eq_table(&gp[6..], one)); let zb: Vec<F> = (0..1 << 14).map(|y| (0..ne).fold(z0, |s, e| s + ee[e] * f1[e][y])).collect(); let mut zz = zb.clone();
    let rounds = |ch: &mut Ch, n: usize, a: &mut Vec<F>, b: &mut Vec<F>| -> Vec<F> { (0..n).map(|_| { let s = sc_msg(a, b); let x = ch.send(&[s[0], s[1]]); *a = fold1(a, x); *b = fold1(b, x); x }).collect() };
    let rl = rounds(&mut ch, 8, &mut mm, &mut zz); let ew = eq_table(&rl, one); let s: Vec<F> = zb.chunks(256).map(|c| dot(c, &ew)).collect();
    let lam = |sg: [F; 2], v: F, i: usize| (0..64).rev().fold(z0, |a, j| a * a + sg[j / 32] * v.mulk(moore()[j][i]));
    let sg = [ch.send(&s), Fv::pack(&ch.tr.more(&mut ch.c)).v];
    let lm = LinMap::new(&(0..192).map(|i| lam(sg, unit(i), 0)).collect::<Vec<_>>()); let at = |v: usize| v >> 1 & 127 | (v & 1) << 7 | v >> 8 << 8; let (mut a, mut f) = (vec![z0; 256 << nb], vec![z0; 256 << nb]);
    for e in 0..ne { for q in 0..1024 { let (b, c) = (blk(e, q / 4, q % 4), ee[e] * lag[q / 4].mulk(RV[q % 4])); for j in 0..256 { let u = c * ew[j]; a[at(256 * b + j)] = lm.word(0, u.0[0]) + lm.word(1, u.0[1]) + lm.word(2, u.0[2]); f[at(256 * b + j)] = F::k(w[256 * b + j]); } } }
    let sc = rl.iter().fold(one, |s, x| s * *x); for s in 0..NS { let cf = sc * match s { 0 => ap[3], 1 => ap[4], 2 => ap[9] * mu[1], 3 => ap[5], 8 => ap[9] * mu[2] * ep[0].mulk(dot_w(0)), 16..=23 => ap[6] * ep[s - 16].mulk(dot_w(s - 16)), 24..=31 => ap[7] * ep[s - 24], _ => z0 };
        for (n, r) in ms[s].iter().enumerate() { for e in r { a[at(e.0 as usize)] += cf * er[n] * e.1; } } } for i in 0..8 { a[at(168 + i)] += sc * ap[8] * ep[i]; }
    rounds(&mut ch, 7, &mut a, &mut f);
    tail(&mut ch, sh, f, a, cm, &mut |xs, cm| open_columns(cm, &msg, nr, m0, xs, sh.dim(0)), &mut |_| {})?; Some(ch.p) }
