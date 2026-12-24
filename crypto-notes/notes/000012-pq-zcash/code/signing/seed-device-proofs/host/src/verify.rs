//! The verifier, written once: it runs directly (Cx::native) or as part of a circuit.
use crate::*; use base::{andc, chk, hint, on}; use prover::circuit::*;
struct Chain<'a> { t: usize, st: Dv, n: usize, last: Vec<Kv>, p: &'a [u64], at: usize }
impl Chain<'_> {
    fn take(&mut self, n: usize) -> Vec<u64> { self.at += n; (self.at - n..self.at).map(|i| *self.p.get(i).unwrap_or(&0)).collect() }
    /// Absorbs the next n words of the reply, as fresh wires except where fix names one.
    fn absorb(&mut self, c: &mut Cx, n: usize, fix: &dyn Fn(usize) -> Option<Kv>) -> Vec<Kv> { let (w, mut o) = (self.take(n), vec![]);
        for (q, g) in w.chunks(8).enumerate() { let (t, f) = (c.ck(t_chain(self.t, self.n, 0)), (0..8).map(|i| fix(8 * q + i)).collect::<Vec<_>>());
            let (iv, d) = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::Wire(&self.st[i]) } else if i - 4 >= g.len() { In::Zero } else if let Some(k) = &f[i - 4] { In::Wire(k) } else { In::New(g[i - 4]) }));
            o.extend_from_slice(&iv[4..4 + g.len()]); (self.st, self.last) = (d, iv.to_vec()); self.n += 1; } o }
    fn sibling(&self, c: &mut Cx, s: usize) -> Dv { c.hw(t_chain(self.t, self.n - 1, s), &self.last) }
    fn msg(&mut self, c: &mut Cx, m: &mut Vec<Fv>, n: usize) -> Fv { m.extend(self.absorb(c, 3 * n, &|_| None).chunks(3).map(Fv::pack)); Fv::pack(&self.st) } }
fn sum(i: impl Iterator<Item = Fv>) -> Fv { i.fold(Fv::default(), |mut s, x| { s.acc(&x); s }) }
fn dotv(c: &mut Cx, p: &[(Fv, Fv)], l: &Fv) -> Fv { c.dot(p.iter().map(|x| (&x.0, &x.1)), l) }
fn zip(a: &[Fv], b: &[Fv]) -> Vec<(Fv, Fv)> { a.iter().cloned().zip(b.iter().cloned()).collect() }
fn frob(c: &mut Cx, a: &Fv, n: usize) -> Fv { (0..n).fold(a.clone(), |a, _| c.mul(&a, &a)) }
/// eq(r, .); in the small levels the last product follows from the others, since the table sums to 1
fn eq(c: &mut Cx, r: &[Fv]) -> Vec<Fv> { let mut t = vec![c.not(&r[0]), r[0].clone()];
    for x in &r[1..] { let (n, mut s) = (t.len(), x.clone()); for i in 0..n { let p = if i + 1 == n && n <= 4 { s.clone() } else { c.mul(&t[i], x) }; if n <= 4 { s = s.add(&p); } t[i] = t[i].add(&p); t.push(p); } } t }
/// Coefficients of the pads of plain rounds r, when later rounds multiply by s; returns the product of all.
fn pads(c: &mut Cx, e: &mut [Fv], r: &[Fv], s: Option<Fv>) -> Fv { let mut s = s;
    for j in (0..r.len()).rev() { e[2 * j] = s.clone().unwrap_or(c.cf(F::ONE)); let n = match &s { Some(s) => c.mul(s, &r[j]), None => r[j].clone() }; e[2 * j + 1] = c.mul_add(&n, &r[j], &n); s = Some(n); } s.unwrap() }
/// The weight Lambda~(v). bo holds the odd powers of beta, and ds is the sum of beta^(2n+1) phi(Delta_n).
fn weight(c: &mut Cx, beta: &Fv, bo: &[Fv], ds: &Fv, z: &[Fv], r: &[Fv], pr: &Fv, th: &[Fv], v: &[Fv], eh_v: &[Fv], ec_v: &[Fv]) -> Fv { let zero = Fv::default();
    let (eh, ej, rl, rh, el, ew) = (eq(c, &z[..4]), eq(c, &z[6..]), eq(c, &r[..5]), eq(c, &r[5..]), eq(c, &v[6..11]), eq(c, &v[11..])); let ec = { let (a, b) = (c.not(&z[4].add(&v[4])), c.not(&z[5].add(&v[5]))); c.mul(&a, &b) };
    // what each source of a lane contributes, summed over slots and lanes
    let mut hs = |f: &dyn Fn(usize) -> bool, d: usize| dotv(c, &(1..15).filter(|&h| f(h)).map(|h| (eh[h].clone(), eh_v[h - d].clone())).collect::<Vec<_>>(), &zero); let (ho, hp) = (hs(&|_| true, 0), [hs(&|h| h & 1 == 0, 1), hs(&|h| h & 1 == 1, 1)]);
    let (wl, wh): (Vec<Fv>, Vec<Fv>) = ((0..4).map(|j| sum((0..8).map(|q| ew[4 * q + j].clone()))).collect(), (0..8).map(|q| sum((0..4).map(|j| ew[4 * q + j].clone()))).collect());
    let js: Vec<Fv> = (0..4).map(|d| dotv(c, &(0..4).map(|j| (ej[j].clone(), wl[(j + d) % 4].clone())).collect::<Vec<_>>(), &zero)).collect(); let hj = c.mul(&ho, &js[0]);
    let own: Vec<Fv> = wh.iter().map(|w| c.mul(&hj, w)).collect();
    let prev: Vec<Fv> = (0..4).map(|q| { let s = dotv(c, &[(hp[0].clone(), js[SHIFT[q]].clone()), (hp[1].clone(), js[(4 - SHIFT[q]) % 4].clone())], &zero); c.mul(&s, &wh[4 + q]) }).collect();
    let msg: Vec<Fv> = (0..2).map(|k| { let i: Vec<Fv> = (0..4).map(|j| dotv(c, &(1..15).map(|h| (eh[h].clone(), ew[place(h, j, Src::Msg(k)).1].clone())).collect::<Vec<_>>(), &zero)).collect(); let s = dotv(c, &zip(&ej, &i), &zero); c.mul(&s, &eh_v[0]) }).collect();
    let src = |x: &[Ex], rot: u32| sum(x.iter().flat_map(|e| e.iter()).filter(|s| s.1 == rot).map(|s| match s.0 { Src::Own(i) => own[i].clone(), Src::Prev(i) => prev[i].clone(), Src::Msg(i) => msg[i].clone() }));
    let has = |x: &[Ex], rot: u32| x.iter().flat_map(|e| e.iter()).any(|s| s.1 == rot); let bit = |l: usize, rot: u32| el[(l + rot as usize) % 32].clone();
    let (mut pa, mut pk) = (vec![], vec![]);
    for rot in [0, 12, 16] { let k = dotv(c, &(0..31).map(|l| (rl[l].scalek(1 << l), bit(l, rot))).collect::<Vec<_>>(), &zero);
        let s = dotv(c, &(0..6).filter(|&a| has(&[ADD[a][0], ADD[a][2]], rot)).map(|a| (rh[a].scale(nu(a)), src(&[ADD[a][0], ADD[a][2]], rot))).collect::<Vec<_>>(), &zero); pa.push((k, s));
        pk.push((sum((0..32).map(|l| bit(l, rot).scalek(((l < 31) as u64) << l ^ 1 << ((l + 31) % 32)))), sum((0..6).map(|a| src(&ADD[a], rot).scale(nu(a)))))); }
    let kb = dotv(c, &zip(&rl[..31], &el), &zero); let sb = dotv(c, &(0..6).map(|a| (rh[a].clone(), src(&ADD[a][..2], 0))).collect::<Vec<_>>(), &zero); let sb = c.mul(&kb, &sb);
    let word = |rot: u32| sum((0..32).map(|l| bit(l, rot).scalek(1 << l))); let pl: Vec<(Fv, Fv)> = [(0, 0), (0, 24), (0, 8), (1, 0), (1, 19), (1, 7)].iter().map(|&(q, rot)| (word(rot).scalek(1 << (32 * q)), src(&LIN[q..q + 1], rot))).collect();
    let (sa, sk, sl) = (dotv(c, &pa, &zero), dotv(c, &pk, &zero), dotv(c, &pl, &zero)); let lanes = dotv(c, &[(th[1].clone(), sa), (th[2].clone(), sb), (pr.clone(), sk), (th[3].clone(), sl)], &zero);
    // the unit constraints and the branch bit
    let us = [Unit::Key, Unit::Par, Unit::Lo, Unit::Hi, Unit::Out];
    let eu: Vec<Fv> = us.iter().map(|&u| { let w = |j: usize| sum(unit_words(u, j).iter().map(|x| ew[x.1].scalek(1 << (32 * (j & 1))))); let s = c.mul_add(beta, &w(6).add(&w(7)), &sum((0..6).map(|j| w(j).scale(zeta(j / 2))))); c.mul(&s, &eh_v[unit_words(u, 0)[0].0]) }).collect();
    let per: Vec<Fv> = (0..4).map(|q| { let p: Vec<(Fv, Fv)> = (0..5).filter(|&u| UNITS.iter().any(|x| x.contains(&(q, us[u])))).map(|u| (eu[u].clone(), sum((0..17).filter(|&n| UNITS[n].contains(&(q, us[u]))).map(|n| bo[n].clone())))).collect(); dotv(c, &p, &zero) }).collect();
    let un = dotv(c, &zip(ec_v, &per), &zero); let (b1, b2) = (c.mul(&eh_v[15], &ec_v[0]), c.mul(&el[0], &ew[0])); let b = c.mul(&b1, &b2); let un = dotv(c, &[(un, word(0)), (b, ds.clone())], &zero);
    dotv(c, &[(ec, lanes), (th[4].clone(), un)], &zero) }

/// V(x, pi) on a reply, which starts with the statement. Returns the statement's 40 words as wires; its target is the constant tt.
pub fn verify_in(c: &mut Cx, t: usize, tt: &Dg, reply: &[u64]) -> Vec<Kv> { let (kp, d0, z0, zero, one) = (t + 45, t + 1, t + 33, Fv::default(), c.cf(F::ONE)); assert!((32..=36).contains(&t));
    let tk = c.cd(tt); let tr = &mut Chain { t, st: c.cd(&start(t)), n: 0, last: vec![], p: reply, at: 0 }; let x = tr.absorb(c, 40, &|i| (8..12).contains(&i).then(|| tk[i - 8].clone()));
    let cap = tr.absorb(c, 16 * t, &|_| None); let ga = [Fv::pack(&tr.st), Fv::pack(&tr.sibling(c, 1)), Fv::pack(&tr.sibling(c, 2))];
    let (mut rm, mut m, mut ab, mut m6, mut m7, mut ep, mut y, mut m9) = (vec![], vec![], vec![], vec![], vec![], vec![], vec![], vec![]);
    let beta = tr.msg(c, &mut rm, 3 * kp); let z: Vec<Fv> = (0..8).map(|_| tr.msg(c, &mut m, 2)).collect(); let r: Vec<Fv> = (0..8).map(|_| tr.msg(c, &mut m, 2)).collect(); let th = tr.msg(c, &mut ab, 2);
    let v: Vec<Fv> = (0..16).map(|_| tr.msg(c, &mut m, 2)).collect(); let sg: Vec<Fv> = (0..6).map(|_| tr.msg(c, &mut m6, 1)).collect(); let u: Vec<Fv> = (0..5).map(|_| tr.msg(c, &mut m7, 2)).collect();
    let la = tr.msg(c, &mut ep, 2); tr.msg(c, &mut y, kp); let u2: Vec<Fv> = (0..5).map(|_| tr.msg(c, &mut m9, 2)).collect(); tr.absorb(c, 1, &|_| None); let (st, sib) = (tr.st.clone(), tr.sibling(c, 1));
    // the pads' coefficients and the claim after Step 6
    let mut e = vec![zero.clone(); 80]; let pv = pads(c, &mut e[36..], &v, None); let mut e3 = vec![zero.clone(); 16]; let pr = pads(c, &mut e3, &r, None); let prv = c.mul(&pr, &pv); for i in 0..16 { e[16 + i] = if i == 14 { pv.clone() } else { c.mul(&e3[i], &pv) }; }
    let mut tau = vec![beta.clone()]; for i in 0..7 { let s = frob(c, &tau[i], 1); tau.push(s); }
    for i in 0..8 { let s = frob(c, &z[i], 1); (e[2 * i], e[2 * i + 1]) = (c.mul(&tau[i].add(&z[i]), &prv), c.mul(&tau[i].add(&s), &prv)); }
    let mut tp = vec![one.clone(), th.clone()]; for i in 1..4 { let s = c.mul(&tp[i], &th); tp.push(s); } e[34] = e[26].clone(); (e[32], e[33]) = (c.mul(&th, &e[34]), c.mul(&tp[2], &e[34])); for i in 0..6 { (e[68 + 2 * i], e[69 + 2 * i]) = (one.clone(), sg[i].clone()); }
    let mut bo = vec![beta.clone()]; for i in 0..16 { let s = c.mul(&bo[i], &tau[1]); bo.push(s); }
    let kf = |d: &Dg| (c.cf(prove::first(d)), d[3]); let fixed: Vec<_> = (0..4).map(|n| kf(&par(ROLE[n]))).collect(); let tf = kf(tt);
    let lo = dotv(c, &(7..17).map(|n| (bo[n].clone(), Fv::pack(&x[PUB_AT[n - 7]..]))).collect::<Vec<_>>(), &sum((0..4).map(|n| bo[n].scale(fixed[n].0.v))));
    let hi = dotv(c, &(7..17).map(|n| (bo[n].clone(), x[PUB_AT[n - 7] + 3].f().clone())).collect::<Vec<_>>(), &sum((0..4).map(|n| bo[n].scalek(fixed[n].1)))); let ps = c.mul_add(&beta, &hi, &lo);
    let ds = c.mul_add(&beta, &bo[7].scalek(tf.1), &ps.add(&bo[0].scale(fixed[0].0.v)).add(&tau[1].scalek(fixed[0].1)).add(&bo[7].scale(tf.0.v)));
    let k4 = dotv(c, &[(ab[0].clone(), ab[1].add(&th)), (tp[2].clone(), ab[1].clone()), (tp[4].clone(), ps)], &zero); let mq: Vec<Fv> = (0..6).map(|i| frob(c, &m6[i], 1 << i)).collect();
    let gam = dotv(c, &[zip(&e[..32], &m), zip(&e[36..68], &m[32..]), vec![(k4, pv)], zip(&sg, &mq)].concat(), &sum(m6.iter().cloned()));
    // Steps 7 to 9
    let mut xi = vec![zero.clone(); 10]; let pu = pads(c, &mut xi, &u, None); let eu = eq(c, &u); let zc: Vec<Fv> = (0..4).map(|s| dotv(c, &(0..20).filter(|l| 4 * l + s != 35).map(|l| (eu[l].clone(), e[4 * l + s].clone())).collect::<Vec<_>>(), &zero)).collect();
    let yz: Vec<Fv> = (0..4).map(|s| sum((0..3).map(|i| y[z0 + 3 * s + i].scale(zeta(i))))).collect();
    let g = dotv(c, &[zip(&xi, &m7), zip(&zc, &yz), vec![(gam, pu), (la.clone(), ep[1].clone())]].concat(), &zero); let mut g = dotv(c, &[zip(&xi, &y[z0..]), vec![(la.clone(), g)]].concat(), &ep[0]);
    for i in 0..5 { let s = c.mul_add(&u2[i], &m9[2 * i + 1], &g.add(&m9[2 * i + 1])); g = c.mul_add(&u2[i], &s, &m9[2 * i]); }
    let e8 = eq(c, &u2[..3]); let mut yt: Vec<Fv> = (0..4).map(|q| dotv(c, &zip(&e8, &y[d0 + 8 * q..]), &zero)).collect(); for i in 3..5 { yt = yt.chunks(2).map(|p| c.mul_add(&u2[i], &p[0].add(&p[1]), &p[0])).collect(); }
    // Omega~(u, u') by Step 6's rule for lists
    let (vh, vc) = (eq(c, &v[..4]), eq(c, &v[4..6])); let lam = weight(c, &beta, &bo, &ds, &z, &r, &pr, &tp, &v, &vh, &vc); let lc: Vec<Fv> = vc.iter().map(|q| c.mul(q, &lam)).collect();
    let mut rt: Vec<Fv> = u.iter().chain(&u2).cloned().collect(); let mut term = vec![];
    for k in 0..64 { if k > 0 { rt = rt.iter().map(|a| { let s = c.elem(a.v.frob(191)); c.enforce(&s, &s, a); s }).collect(); } let f = |b: usize| rt[b].add(&v[6 + b]).add(&one);
        let mut a = c.mul(&sum((0..16).map(|h| vh[h].scalek(root()[k][h]))), &sum((0..4).map(|q| lc[q].scalek(moore()[k][16 * q])))); for b in 0..9 { a = c.mul(&a, &f(b)); } term.push((a, f(9))); }
    let mut a: Vec<Fv> = term.chunks(2).map(|p| { let o = c.mul(&p[1].0, &p[1].1); let o = frob(c, &o, 1); dotv(c, &[p[0].clone(), (sg[0].clone(), o)], &zero) }).collect();
    for i in 1..6 { a = a.chunks(2).map(|p| { let o = frob(c, &p[1], 1 << i); c.mul_add(&sg[i], &o, &p[0]) }).collect(); }
    let s = c.mul(&la, &a[0]); chk(c, "sd.final", |c| c.enforce(&s, &yt[0], &g));
    // Step 10
    let mut qb = if on("sd.grind") { c.bits(&st[3], GRIND, 64) } else { c.bits(&st[3], 0, 64)[GRIND as usize..].to_vec() }; qb.extend(c.bits(&sib[0], 0, 64)); let n = 5 * t as u32 - 118; let s = andc(c, &sib[1], (1 << n) - 1); qb.extend(c.bits(&s, 0, n));
    let m1 = Fv::pack(&st); let m2 = c.mul(&m1, &m1); let m3 = c.mul(&m1, &m2); let mu = [m1, m2, m3];
    let gp: Vec<Vec<Fv>> = (0..3).map(|i| { let mut p = vec![c.mul(&ga[i], &mu[i])]; for j in 0..11 { let s = c.mul(&p[j], &ga[i]); p.push(s); } p }).collect(); let gs = |j: usize| sum(gp.iter().map(|p| p[11 - j].clone()));
    let mut wt: Vec<Fv> = (0..32).map(|l| eu[l].add(&gs(l / 3).scale(zeta(l % 3)))).collect(); wt.push(la.add(&gs(11))); wt.extend(mu.clone());
    let mm: Vec<Fv> = (0..kp).map(|q| c.dot((0..3).map(|i| (&mu[i], &rm[i * kp + q])), &y[q])).collect(); let (li, given) = (la.v.inv(), hint("sd.col", &[]));
    for s in 0..t { let b = &qb[5 * s..5 * s + 5]; let ix = (0..5).fold(32 * s, |a, i| a | (b[i].v() as usize & 1) << i); let mut w = tr.take(32);
        // the host solves for the entries of G and the D_e
        let ch = chi(ix, kp); let ev = |f: &[Fv]| (0..kp).fold(F::ZERO, |a, q| a + f[q].v.mulk(ch[q])); let gv = li * (0..32).fold(ev(&y), |a, l| a + eu[l].v.mulk(w[l]));
        let dv: Vec<F> = (0..3).map(|i| (0..12).fold(F::ZERO, |a, j| (a + if j < 10 { F([w[3 * j], w[3 * j + 1], w[3 * j + 2]]) } else if j == 10 { F([w[30], w[31], 0]) } else { gv }) * ga[i].v) + ev(&rm[i * kp..])).collect();
        w.extend(gv.0); w.extend(dv.iter().flat_map(|d| d.0)); if !given.is_empty() { w[32..].copy_from_slice(&given[12 * s..12 * s + 12]); }
        let (mut col, mut cur): (Vec<Kv>, Dv) = (vec![], Default::default());
        for i in 0..5 { let mut k = c.ck(t_leaf(t, 32 * s, i)); for q in 0..5 { k.acc_bit(&b[q], 8 << q); } let (iv, o) = c.h(&k, &std::array::from_fn(|q| if q < 4 && i > 0 { In::Wire(&cur[q]) } else { In::New(w[8 * i + q]) })); col.extend_from_slice(&iv[if i == 0 { 0 } else { 4 }..]); cur = o; }
        // position in the triples (0, 1, 4), (2, 3, 5), (6, 7, 0): (e1, e2) inside the triple, (f1, p) among the triples
        let sb: Vec<Dg> = tr.take(16).chunks(4).map(|q| q.try_into().unwrap()).collect(); let p = c.mulk(&b[2], &b[1]); let e2 = b[2].xor(&p); let q = c.mulk(&b[0], &e2); let (e1, f1) = (b[0].xor(&q), b[1].xor(&p).xor(&q));
        let mut k = c.ck(t_node(t, 4 * s, 0)); k.acc_bit(&b[3], 4); k.acc_bit(&b[4], 8); let mut k1 = k.clone(); k1.acc_bit(&f1, 1); k1.acc_bit(&p, 2); let nd = c.node(&k1, &cur, &e1, &e2, [&sb[0], &sb[1]]); let top = c.node(&k.xor(&c.ck(3)), &nd, &f1, &p, [&sb[2], &sb[3]]);
        let pt = |b0: usize| { let mut k = c.ck(omega((32 * s >> b0) as u64)); for q in b0..5 { k.acc_bit(&b[q], cantor()[q - b0]); } k }; let sv: Vec<Kv> = (0..5).map(pt).collect();
        let mut tens = |s: &[Kv]| { let mut x = vec![c.ck(1)]; for q in s { for i in 0..x.len() { let o = if i == 0 { q.clone() } else { c.mulk(&x[i], q) }; x.push(o); } } x }; let (xl, xh) = (tens(&sv[..3]), tens(&sv[3..]));
        // the group's root is entry 4 s + b3 + 2 b4 of the cap
        let b34 = c.mulk(&b[3], &b[4]); chk(c, "sd.path", |c| { let cp = |g: usize, o: usize| &cap[16 * s + 4 * g + o]; let d = |f: &dyn Fn(usize) -> Kv| (Fv::pack(&[f(0), f(1), f(2)]), f(3));
            let (d1, d2, d3, d0) = (d(&|o| cp(0, o).xor(cp(1, o))), d(&|o| cp(0, o).xor(cp(2, o))), d(&|o| cp(0, o).xor(cp(1, o)).xor(cp(2, o)).xor(cp(3, o))), d(&|o| cp(0, o).xor(&top[o])));
            c.dot_eq(&[(b[3].f(), &d1.0), (b[4].f(), &d2.0), (b34.f(), &d3.0)], &d0.0); c.dot_eq(&[(b[3].f(), d1.1.f()), (b[4].f(), d2.1.f()), (b34.f(), d3.1.f())], d0.1.f()); });
        let cf: Vec<Fv> = (0..32).map(|q| { let mut o = mm[q].add(&mm[q + 32].scalek(omega(s as u64))); if q + 64 < kp { o.acc(&mm[q + 64].scalek(omega(s as u64 >> 1))); } o }).collect();
        let inn: Vec<Fv> = cf.chunks(8).map(|g| c.dot((1..8).map(|i| (xl[i].f(), &g[i])), &g[0])).collect(); let cv: Vec<Fv> = col[..32].iter().map(|k| k.f().clone()).chain(col[32..].chunks(3).map(Fv::pack)).collect();
        let pp: Vec<(&Fv, &Fv)> = (1..4).map(|i| (xh[i].f(), &inn[i])).chain(wt.iter().zip(&cv)).collect(); let o = c.dot(pp[..32].iter().cloned(), &inn[0]); chk(c, "sd.col", |c| c.dot_eq(&pp[32..], &o)); }
    x }
/// Direct verification: the statement if the reply is accepted, and the circuit's counts.
pub fn verify(t: usize, tt: &Dg, reply: &[u64]) -> (Option<Stmt>, Count) { let mut c = Cx::native(); verify_in(&mut c, t, tt, reply); base::failed(); ((c.ok && reply.len() == reply_words(t) && reply[8..12] == *tt).then(|| Stmt::read(reply)), c.n) }
