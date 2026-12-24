//! The reference prover. It follows Section C step by step and holds every table in full.
use crate::*; use prover::hash::h3;
/// One deviation from the honest prover, for tests and experiments.
#[derive(Clone, Copy, Default, PartialEq, Debug)] pub enum Fault { #[default] None,
    /** bit of the trace: slot, word, bit */ Trace(usize, usize, u32), /** pad n, after the ties are set */ Pad(usize), /** message number, bit */ Message(usize, usize),
    /** entry r of every a-th column */ Column(usize, usize), /** bit of the final digest of a leaf */ Digest(usize, usize), /** a nonce that fails the proof of work */ NoGrind,
    /** Y adjusted to pass the final identity */ PatchY, /** mask word */ Mask(usize) }
/// A build and a session's randomness. Nonces are tried from nonce0 upward. With fixed, the challenges do not depend on the messages.
#[derive(Clone, Copy, Default)] pub struct Build { pub beta: Dg, pub rnd: Dg, pub nonce0: u64, pub fault: Fault, pub fixed: bool }
pub struct Reply { pub words: Vec<u64>, pub calls: usize, /** the entries of G and the D_e in the opened columns, which are not sent */ pub unsent: Vec<u64>, /** the entries of the W_l in one column that is not opened */ pub closed: Vec<u64>, /** whether the final identity holds */ pub identity: bool }
struct Chain { t: usize, st: Dg, n: usize, last: (Dg, Blk), out: Vec<u64>, msg: usize, calls: usize, b: Build }
impl Chain {
    fn absorb(&mut self, w: &[u64]) { for c in w.chunks(8) { let m = if self.b.fixed { [0; 8] } else { std::array::from_fn(|i| *c.get(i).unwrap_or(&0)) }; self.last = (self.st, m); self.st = h(t_chain(self.t, self.n, 0), &self.st, &m); self.n += 1; self.calls += 1; } }
    fn sibling(&mut self, s: usize) -> Dg { self.calls += 1; h(t_chain(self.t, self.n - 1, s), &self.last.0, &self.last.1) }
    fn send(&mut self, m: &mut [F]) -> F { if let Fault::Message(a, b) = self.b.fault { if a == self.msg { let n = m.len(); m[b / 192 % n].0[b / 64 % 3] ^= 1 << (b & 63); } } self.msg += 1;
        let w: Vec<u64> = m.iter().flat_map(|x| x.0).collect(); self.absorb(&w); self.out.extend(w); first(&self.st) } }
pub fn first(d: &Dg) -> F { F([d[0], d[1], d[2]]) }
pub fn dot(a: &[F], b: &[F]) -> F { a.iter().zip(b).fold(F::ZERO, |s, (x, y)| s + *x * *y) }
fn fold(a: &[F], r: F) -> Vec<F> { a.chunks(2).map(|p| p[0] + r * (p[0] + p[1])).collect() }
/// A plain round with pads p[n], p[n + 1] (none if p is empty); e holds the coefficients of the terms outside the inner product.
fn plain(c: &mut Chain, a: &mut Vec<F>, b: &mut Vec<F>, e: &mut [F], p: &[F], n: usize, gam: &mut F) -> F { let mut m = if p.is_empty() { [F::ZERO; 2] } else { [p[n], p[n + 1]] };
    for i in (0..a.len()).step_by(2) { m[0] += a[i] * b[i]; m[1] += (a[i] + a[i + 1]) * (b[i] + b[i + 1]); }
    let r = c.send(&mut m); *gam = m[0] + r * (*gam + m[1] + r * m[1]); for w in e.iter_mut() { *w = *w * r; } if !p.is_empty() { (e[n], e[n + 1]) = (F::ONE, r + r * r); } (*a, *b) = (fold(a, r), fold(b, r)); r }
pub fn phi(u: &Dg, beta: F) -> F { first(u) + beta.mulk(u[3]) }
/// The three nodes over a group of eight digests, and the group's root.
pub fn group(t: usize, g: usize, d: &[Dg]) -> ([Dg; 3], Dg) { let q = |k: usize| *d.get(GROUP[k]).unwrap_or(&Z); let n: [Dg; 3] = std::array::from_fn(|s| h3(t_node(t, g, s), &q(3 * s), &q(3 * s + 1), &q(3 * s + 2))); (n, h3(t_node(t, g, 3), &n[0], &n[1], &n[2])) }
pub fn leaf(t: usize, y: usize, v: &[u64]) -> Dg { (0..5).fold(v[..4].try_into().unwrap(), |k, s| h(t_leaf(t, y, s), &k, v[4 + 8 * s..][..8].try_into().unwrap())) }
/// The mask stream of this build: 32 long words for each hiding and zone position, then 12 for each position (G, D_1, D_2, D_3).
pub fn masks(t: usize, s: &Stmt, cs: &Dg, b: &Build) -> Vec<u64> { let mut k = h3(tweak(3, 0, 0, 0), cs, &b.beta, &b.rnd); for (i, c) in s.words().chunks(8).enumerate() { k = h(tweak(3, 0, 0, i as u64 + 1), &k, c.try_into().unwrap()); }
    (0..(32 * (t + 13) + 12 * (t + 45)).div_ceil(8)).flat_map(|i| wide(tweak(3, 1, 0, i as u64), &k, &[0; 8])).collect() }
/// The weights Lambda of Step 4, at index i + 64 l + 2048 w.
fn weights(s: &Stmt, beta: F, z: &[F], r: &[F], th: F) -> Vec<F> { let mut lam = vec![F::ZERO; 1 << 16]; let (ez, er, pr) = (eq_table(z, F::ONE), eq_table(r, F::ONE), r.iter().fold(F::ONE, |a, b| a * *b)); let (t2, t3) = (th * th, th * th * th);
    for c in 0..4 { for hh in 1..15 { for j in 0..4 { let e = ez[hh + 16 * c + 64 * j]; let mut put = |x: Ex, l: usize, v: F| for &(s, rot) in x { let (g, w) = place(hh, j, s); lam[16 * c + g + 64 * ((l + rot as usize) % 32) + 2048 * w] += v; };
        for l in 0..32 { for a in 0..6 { let k = e * pr * nu(a).mulk(((l < 31) as u64) << l ^ 1 << ((l + 31) % 32)); let (p, q) = if l < 31 { (e * th * nu(a).mulk(1 << l) * er[32 * a + l], e * t2 * er[32 * a + l]) } else { (F::ZERO, F::ZERO) };
                put(ADD[a][0], l, k + p + q); put(ADD[a][1], l, k + q); put(ADD[a][2], l, k + p); }
            for q in 0..2 { put(LIN[q], l, (e * t3).mulk(1 << (l + 32 * q))); } } } } }
    let mut w = t2 * t2 * beta; for n in 0..17 { for &(c, u) in UNITS[n] { for j in 0..8 { for (g, wd) in unit_words(u, j) { for l in 0..32 { lam[16 * c + g + 64 * l + 2048 * wd] += w * [F::ONE, F::Y, F::Y2, beta][j / 2].mulk(1 << (l + 32 * (j & 1))); } } } }
        lam[15] += w * phi(&unit_pub(s, n).1, beta); w = w * beta * beta; } lam }

pub fn prove(t: usize, s: &Stmt, x: &Trace, cs: &Dg, b: Build) -> Option<Reply> { let (kp, d0, z0, nn) = (t + 45, t + 1, t + 33, 32 * t); let mut x = *x; if let Fault::Trace(i, w, l) = b.fault { x[i][w] ^= 1 << l; }
    let mut mk = masks(t, s, cs, &b); let mut calls = 6 + mk.len() / 8; if let Fault::Mask(i) = b.fault { mk[i] ^= 1; }
    // col[c] holds position c of the 44 rows over K: W_0 to W_31, G, D_1, D_2, D_3
    let mut col: Vec<Vec<u64>> = (0..kp).map(|c| { let w: Vec<u64> = if (d0..z0).contains(&c) { (0..32).map(|l| (0..64).fold(0, |a, i| a ^ dual()[i] * (x[i][c - d0] >> l & 1) as u64)).collect() } else { mk[32 * (if c < d0 { c } else { c - 32 })..][..32].to_vec() };
        [&w[..], &mk[32 * (t + 13) + 12 * c..][..12]].concat() }).collect();
    let mut p: Vec<F> = (0..128).map(|n| F(std::array::from_fn(|i| col[z0 + 3 * (n % 4) + i][n / 4]))).collect(); p[34] = p[32] * p[33]; for q in 0..6 { p[69 + 2 * q] = p[68 + 2 * q].frob(1 << q); } if let Fault::Pad(n) = b.fault { p[n] += F::ONE; }
    for n in 0..128 { for i in 0..3 { col[z0 + 3 * (n % 4) + i][n / 4] = p[n].0[i]; } } let at = |c: usize, o: usize| F([col[c][o], col[c][o + 1], col[c][o + 2]]); let g: Vec<F> = (0..kp).map(|c| at(c, 32)).collect();
    let column = |y: usize| { let ch = chi(y, kp); let mut v: Vec<u64> = (0..44).map(|r| (0..kp).fold(0, |a, c| a ^ kmul(col[c][r], ch[c]))).collect(); if let Fault::Column(a, r) = b.fault { if y % a == 0 { v[r] ^= y as u64 + 1; } } v };
    // Step 0
    let c = &mut Chain { t, st: start(t), n: 0, last: (Z, [0; 8]), out: s.words(), msg: 0, calls: 0, b }; c.absorb(&s.words());
    let mut lv: Vec<Dg> = if b.fixed { vec![Z; nn] } else { (0..nn).map(|y| leaf(t, y, &column(y))).collect() }; if let Fault::Digest(y, i) = b.fault { lv[y][i / 64] ^= 1 << (i & 63); }
    let cap: Vec<u64> = lv.chunks(8).enumerate().flat_map(|(i, d)| group(t, i, d).1).collect(); c.absorb(&cap); c.out.extend(cap); calls += 5 * nn + nn / 2 + 43 * t;
    // Step 1
    let ga = [first(&c.st), first(&c.sibling(1)), first(&c.sibling(2))];
    let mut r1: Vec<F> = (0..3 * kp).map(|i| { let (e, q) = (i / kp, i % kp); (0..12).fold(F::ZERO, |a, j| (a + if j < 10 { at(q, 3 * j) } else if j == 10 { F([col[q][30], col[q][31], 0]) } else { g[q] }) * ga[e]) + at(q, 35 + 3 * e) }).collect();
    let beta = c.send(&mut r1); let tau: Vec<F> = (0..8).map(|i| beta.frob(i)).collect(); let (mut e, mut gam) = (vec![F::ZERO; 128], F::ZERO);
    // Step 2: tables over the lanes y = h + 16 call + 64 j
    let ws: Vec<[[u32; 3]; 6]> = (0..256).map(|y| { let (hh, q, j) = (y & 15, y >> 4 & 3, y >> 6); std::array::from_fn(|a| if (1..15).contains(&hh) { abc(read(&x, q, hh, j, ADD[a][0]), read(&x, q, hh, j, ADD[a][1]), read(&x, q, hh, j, ADD[a][2])) } else { [0; 3] }) }).collect();
    let tab = |k: usize, sc: &dyn Fn(usize) -> F| -> Vec<Vec<F>> { (0..192).map(|n| ws.iter().map(|w| if w[n / 32][k] >> (n % 32) & 1 == 1 { sc(n) } else { F::ZERO }).collect()).collect() };
    let (mut ta, mut tb) = (tab(0, &|n| nu(n / 32).mulk(1 << (n % 32))), tab(1, &|_| F::ONE)); let mut tc: Vec<F> = ws.iter().map(|w| (0..6).fold(F::ZERO, |s, a| s + nu(a).mulk(w[a][2] as u64))).collect(); let mut z = vec![];
    for i in 0..8 { let mut m = [p[2 * i], p[2 * i + 1]];
        for (y, w) in eq_table(&tau[i + 1..], F::ONE).iter().enumerate() { let (mut q1, mut q2) = (tc[2 * y] + tc[2 * y + 1], F::ZERO);
            for (u, v) in ta.iter().zip(&tb) { q1 += u[2 * y] * v[2 * y] + u[2 * y + 1] * v[2 * y + 1]; q2 += (u[2 * y] + u[2 * y + 1]) * (v[2 * y] + v[2 * y + 1]); } m[0] += *w * (q1 + q2); m[1] += *w * q2; }
        let r = c.send(&mut m); z.push(r); (e[2 * i], e[2 * i + 1]) = (tau[i] + r, tau[i] + r * r); gam += dot(&m, &e[2 * i..]); for v in ta.iter_mut().chain(&mut tb) { *v = fold(v, r); } tc = fold(&tc, r); }
    // Steps 3 and 4
    let (mut a, mut bb): (Vec<F>, Vec<F>) = ta.iter().zip(&tb).map(|(u, v)| (u[0], v[0])).unzip();
    let r: Vec<F> = (0..8).map(|i| { if i == 6 { a.push(p[32]); bb.push(p[33]); e[34] = F::ONE; } plain(c, &mut a, &mut bb, &mut e, &p, 16 + 2 * i, &mut gam) }).collect();
    let mut ab = [a[0], bb[0]]; let th = c.send(&mut ab); let t2 = th * th; let mut w = t2 * t2 * beta; gam += ab[0] * ab[1] + th * ab[0] + t2 * ab[1]; for n in 0..17 { gam += w * phi(&unit_pub(s, n).0, beta); w = w * beta * beta; }
    (e[32], e[33]) = (th * r[6] * r[7], t2 * r[6] * r[7]);
    // Step 5
    let bit = |n: usize| (x[n & 63][n >> 11] >> (n >> 6 & 31) & 1) as u64; let (mut a, mut bb) = (weights(s, beta, &z, &r, th), (0..1 << 16).map(|n| F::k(bit(n))).collect::<Vec<F>>());
    let v: Vec<F> = (0..16).map(|i| plain(c, &mut a, &mut bb, &mut e, &p, 36 + 2 * i, &mut gam)).collect(); let (ei, ev) = (eq_table(&v[..6], a[0]), eq_table(&v[6..], F::ONE));
    let mut ck: Vec<F> = (0..64).map(|k| (0..64).fold(F::ZERO, |s, i| s + ei[i].mulk(root()[k][i]))).collect();
    let mut wk: Vec<u64> = (0..1024).map(|n| col[d0 + n / 32][n % 32]).collect(); let mut yk = vec![F::ZERO; 64];
    for k in 0..64 { let k = (64 - k) % 64; yk[k] = ck[k] * (0..1024).fold(F::ZERO, |s, n| s + ev[n].mulk(wk[n])); for q in &mut wk { *q = kmul(*q, *q); } }
    // Step 6
    for i in 0..6 { let mut m = [yk.chunks(2).fold(p[68 + 2 * i], |s, q| s + q[1])]; let sg = c.send(&mut m); gam += m[0] + sg * m[0].frob(1 << i); (e[68 + 2 * i], e[69 + 2 * i]) = (F::ONE, sg);
        yk = yk.chunks(2).map(|q| q[0] + sg * q[1].frob(1 << i)).collect(); for k in 0..64 { if k >> i & 1 == 1 { ck[k] = sg * ck[k].frob(1 << i); } } }
    // Step 7: index l + 32 q, for the data and zone positions q
    let mut a: Vec<F> = ev.iter().map(|&q| { let mut q = q; ck.iter().fold(F::ZERO, |s, k| { let o = s + *k * q; q = q.sq(); o }) }).chain((0..384).map(|n| zeta(n / 32 % 3) * e[4 * (n % 32) + n / 96])).collect();
    let mut bb: Vec<F> = (0..44 * 32).map(|n| F::k(col[d0 + n / 32][n % 32])).collect(); let mut xi = vec![F::ZERO; 12];
    let u: Vec<F> = (0..5).map(|i| plain(c, &mut a, &mut bb, &mut xi, &g[z0..], 2 * i, &mut gam)).collect();
    // Steps 8 and 9
    let mut ep = [dot(&xi, &bb[32..]), dot(&a, &g[d0..])]; let la = c.send(&mut ep); gam = ep[0] + la * (gam + la * ep[1]); let eu = eq_table(&u, F::ONE);
    let mut y: Vec<F> = (0..kp).map(|q| (0..32).fold(la * g[q], |s, l| s + eu[l].mulk(col[q][l]))).collect(); let claim = |y: &[F]| (0..12).fold(gam, |s, i| s + (xi[i] + la * a[32 + i]) * y[z0 + i]);
    let err = claim(&y) + la * dot(&a[..32], &y[d0..]); if b.fault == Fault::PatchY { y[d0] += err * (la * a[0]).inv(); }
    c.send(&mut y); gam = claim(&y); let (mut a, mut bb) = (a[..32].iter().map(|q| la * *q).collect(), y[d0..z0].to_vec()); for i in 0..5 { plain(c, &mut a, &mut bb, &mut [], &[], i, &mut gam); }
    // Step 10
    let (st, n) = (c.st, c.n); let nonce = (0..1 << 17).map(|i| b.nonce0.wrapping_add(i)).find(|&q| { (c.st, c.n) = (st, n); c.absorb(&[q]); b.fixed || (c.st[3] & ((1 << GRIND) - 1) == 0) != (b.fault == Fault::NoGrind) })?;
    c.out.push(nonce); let (st, sib, mut unsent) = (c.st, c.sibling(1), vec![]);
    for q in 0..t { let y = opened(&st, &sib, q); let (v, d) = (column(y), &lv[y & !7..][..8]); c.out.extend(&v[..32]); unsent.extend(&v[32..]); let k = GROUP.iter().position(|&i| i == y & 7).unwrap(); let nd = group(t, y >> 3, d).0;
        for i in (k / 3 * 3..k / 3 * 3 + 3).filter(|&i| i != k) { c.out.extend(d.get(GROUP[i]).unwrap_or(&Z)); } for i in (0..3).filter(|&i| i != k / 3) { c.out.extend(nd[i]); } }
    Some(Reply { words: std::mem::take(&mut c.out), calls: calls + c.calls, unsent, closed: column(opened(&st, &sib, 0) ^ 1)[..32].to_vec(), identity: err.is_zero() }) }
/// Sign of Section A.
pub fn sign(t: usize, k: &Keys, tt: &Dg, m: &Dg, rho: [Blk; 2], b: Build) -> Option<Reply> { let s = k.statement(m, tt, rho); prove(t, &s, &trace(k, &s), &k.cs, b) }
