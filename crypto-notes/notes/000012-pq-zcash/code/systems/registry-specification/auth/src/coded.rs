//! Coded ladders. Device, host and native verifier are the reference signer's (crate ladder); this file adds the circuit.
use crate::{hypertree::*, *}; use prover::{circuit::*, field::*}; use ladder::signer as rf;
fn lag(p: &[u64], z: u64) -> Vec<u64> { (0..p.len()).map(|k| { let (mut n, mut d) = (1, 1); for j in 0..p.len() { if j != k { n = kmul(n, z ^ p[j]); d = kmul(d, p[k] ^ p[j]); } } kmul(n, kinv(d)) }).collect() }
/// products of words, three to a dot gate (one per coordinate of F)
struct Pk(Vec<[Kv; 3]>);
impl Pk { fn put(&mut self, c: &mut Cx, n: &'static str, a: &Kv, b: &Kv, o: &Kv) { if on(n) { self.0.push([a.clone(), b.clone(), o.clone()]); } if self.0.len() == 3 { self.flush(c) } }
    fn flush(&mut self, c: &mut Cx) { if self.0.is_empty() { return; } let at = |i: usize, x: &Kv| { let mut v = [Kv::default(), Kv::default(), Kv::default()]; v[i] = x.clone(); Fv::pack(&v) }; let v = std::mem::take(&mut self.0);
        let b: Vec<Fv> = v.iter().enumerate().map(|(i, x)| at(i, &x[1])).collect(); let o = v.iter().enumerate().fold(Fv::default(), |s, (i, x)| s.add(&at(i, &x[2]))); c.dot_eq(&v.iter().zip(&b).map(|(x, b)| (x[0].f(), b)).collect::<Vec<_>>(), &o) }
    /// bits of d at the wanted positions; positions below z are zero
    fn bits(&mut self, c: &mut Cx, n: &'static str, d: &Dv, z: usize, want: impl Fn(usize) -> bool, h: Option<Vec<u64>>) -> Vec<Kv> { let mut o = vec![Kv::default(); 256];
        for w in 0..4 { let mk: u64 = (0..64).map(|i| ((want(64 * w + i) || 64 * w + i < z) as u64) << i).sum(); if mk == 0 { continue; } let x = if mk == !0 { d[w].clone() } else { andc(c, &d[w], mk) }; let mut s = Kv::default();
            for i in (0..64).filter(|i| want(64 * w + i)) { let b = c.word(h.as_ref().map_or(x.v() >> i & 1, |h| h[64 * w + i])); self.put(c, "cl.bit", &b, &b, &b); s = s.xor(&b.scale(1 << i)); o[64 * w + i] = b; } chk(c, n, |c| c.eqk(&s, &x)); } o } }
fn pw(b: &[Kv], e: usize, o: usize) -> Kv { b.iter().enumerate().fold(Kv::default(), |s, (t, x)| s.xor(&x.scale(1 << (o + e * t)))) }
pub fn flat(s: &rf::Sig) -> Sig { Sig { r: s.r, rows: s.segs.iter().flat_map(|g| g.sel.iter().chain(&g.lad)).chain(&s.bot).map(|r| Row { x: r.0, b: r.1 }).collect() } }
impl Geo { pub fn reference(&self, ty: u64) -> rf::Set { rf::Set { hs: self.s.iter().map(|h| *h as u32).collect(), w: self.sets[0].1, lp: self.lb, g0: self.g0 as u32, v: self.lo, n: 4 + 4 * (self.lo - self.cl[self.cl.len() - 1]), g: self.g as u32, prof: self.cl.to_vec(), ty }.ck() }
    pub(crate) fn cl_verify(&self, ak: &Desc, m: &Dg, g: &Sig) -> bool { let s = self.reference(0); let r = |a: usize, n: usize| g.rows[a..a + n].iter().map(|r| (r.x, r.b)).collect::<Vec<_>>();
        g.rows.iter().all(|r| r.x[2] < 256) && rf::lane(&s, ak, m, &g.r, &(0..s.d()).map(|k| rf::Seg { sel: r(self.start(k), s.sel(k)), lad: r(self.start(k) + s.sel(k), s.v + 1) }).collect::<Vec<_>>(), &r(self.start(s.d()), s.lp + 1), rf::Skip::Param) }
    pub(crate) fn cl_dev(&self, sk: &Dg, index: u64, ty: u64) -> rf::Device { rf::Device { seed: *sk, path: [kdom("sigkey")[0], index / 64, index % 64, ty], s: self.reference(ty), stored: false } }
    pub(crate) fn cl_in(&self, c: &mut Cx, ty: &Kv, ak: &[Kv], m: &Dv, g: &Sig, h: &Hint) { let (s, z, t, lf) = (self.reference(0), Kv::default(), c.ck(walk::hash::T_MSG << 54), c.ck(prover::hash::LF)); let (d, hh, g0, mut q) = (s.d(), s.below(0) as usize, self.g0, Pk(vec![]));
        assert!(self.cl.iter().all(|b| [1, 2, 4].contains(b)) && self.cl[0] < 4 && self.cl.windows(2).all(|w| w[1] < 4 * w[0]));
        let p1 = andc(c, &ak[3], 0xff_ffff); let want = c.ck(self.word(0, 0)).xor(&ty.scale(1 << 24)); chk(c, "ht.type", |c| c.eqk(&ak[3].xor(&p1), &want));
        let dg = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::New(g.r[i]) } else if i < 8 { In::Wire(&ak[i - 4]) } else { In::Wire(&m[i - 8]) })).1;
        let db = q.bits(c, "cl.digest", &dg, if on("ht.grind") { g0 } else { 0 }, |i| (g0..g0 + hh + 2 * self.lb).contains(&i), h.bits.clone()); let (ib, wb) = (&db[g0..g0 + hh], &db[g0 + hh..]);
        // (tweak part, key part) of the address with bits below lo cleared
        let adr = |a: &[Kv], lo: usize| (pw(&a[a.len().min(32)..], 1, 0), pw(&a[lo..a.len().min(32)], 1, 8 + lo).xor(&p1.scale(1 << 40)));
        let keep = |c: &mut Cx, a: (Kv, Kv)| { let w = (c.word(a.0.v()), c.word(a.1.v())); c.eqk(&w.0, &a.0); c.eqk(&w.1, &a.1); w };
        let hash = |c: &mut Cx, t: u64, v: &Kv, a: &(Kv, Kv), n: usize, kid: Option<(&Dv, &Kv, &Kv)>| { let mut r = g.rows.get(n).copied().unwrap_or_default(); let t = c.ck(walk::hash::T_NODE << 54 | t).xor(v).xor(&a.0);
            let kid = kid.filter(|_| on("ht.link")).map(|(y, b0, b1)| { if h.fill.is_some_and(|f| n >= f) && b0.v() < 2 { let a = 2 * (b0.v() + 2 * b1.v()) as usize; (r.b[a], r.b[a + 1]) = (y[0].v(), y[1].v()); }
                (std::array::from_fn(|i| y[i % 2].clone()), c.mulk(b0, b1).scale(60).xor(&b0.scale(12)).xor(&b1.scale(20)).xor(&c.ck(4))) });
            let o = c.compress(&t, &lf, &std::array::from_fn(|i| match i { 0 | 1 => In::New(r.x[i]), 2 => In::New(r.x[2] ^ a.1.v()), 3 => In::Wire(&ak[2]), _ => In::New(r.b[i - 4]) }), kid.as_ref().map(|k: &(Dv, Kv)| (&k.0, k.1.clone())));
            let e = andc(c, &o.0[2], !255); chk(c, "ht.index", |c| c.eqk(&e, &a.1)); o };
        let a = keep(c, adr(ib, 0)); let mut y: Option<Dv> = None;
        for j in (0..=self.lb).rev() { let v = (0..j.min(s.w)).fold(z.clone(), |v, i| v.xor(&pw(&wb[2 * (j - i - 1)..][..2], 1, 46 - 2 * s.w + 2 * i))); y = Some(hash(c, 1 << 53 | (j as u64) << 46, &v, &a, self.start(d) + j, y.as_ref().map(|y| (y, &wb[2 * j], &wb[2 * j + 1]))).1); }
        let mut y = y.unwrap(); let nl = self.cl.len(); let b = |j: usize| if j == 0 { 1 } else { self.cl[j - 1] }; let lw = |j: usize| s.wd(j).trailing_zeros() as usize; let off = |j: usize| self.g + (1..j).map(|i| b(i) * lw(i)).sum::<usize>(); let row = |j: usize| (0..j).map(b).sum::<usize>();
        for k in (0..d).rev() { let (at, sl, tk) = (&ib[s.below(k + 1) as usize..], s.sel(k), (k as u64) << 49); let st = self.start(k) + sl;
            let bs = q.bits(c, "ht.inner", &y, if on("ht.grind.inner") { self.g } else { 0 }, |i| (self.g..off(nl + 1)).contains(&i), h.y.filter(|x| x.0 == k).map(|x| (0..256).map(|i| x.1[i / 64] >> (i % 64) & 1).collect()));
            let (a, mut kids): (_, Vec<Dv>) = (keep(c, adr(at, 0)), vec![]); let dig = |j: usize, i: usize| &bs[off(j) + i * lw(j)..][..lw(j)];
            for j in (0..=nl).rev() { let n = b(j); let al: Vec<Kv> = (0..n).map(|i| if j > 0 { pw(dig(j, i), 1, 0) } else { z.clone() }).collect(); let one = n == 1 && kids.len() == 1;
                let (iv, o): (Vec<_>, Vec<_>) = (0..n).map(|i| hash(c, tk | (j as u64) << 44, &al[i].scale(1 << 40), &a, st + row(j) + i, one.then(|| (&kids[0], &dig(j + 1, 0)[0], &dig(j + 1, 0)[1])))).unzip();
                // inner layers: repeated points make the coefficient equation unsatisfiable
                if j == nl && n > 1 { let mut p = al[0].xor(&al[1]); for i in 2..n { for l in 0..i { p = c.mulk(&p, &al[i].xor(&al[l])); } } let (w, o) = (c.word(kinv(p.v())), c.ck(1)); chk(c, "cl.distinct", |c| c.enforce(p.f(), w.f(), o.f())); }
                if j < nl && !one { let (pts, k0): (Vec<u64>, _) = (al.iter().map(|x| x.v()).collect(), st + row(j + 1));
                    // xs[i] = slots 0, 0+1, 0+2, all of row 0's block (i = 0) or of its difference with row i
                    let sv = |i: usize, s: usize| Fv::pack(&[iv[i][4 + 2 * s].clone(), iv[i][5 + 2 * s].clone(), z.clone()]); let fm = |i: usize| [sv(i, 0), sv(i, 0).add(&sv(i, 1)), sv(i, 0).add(&sv(i, 2)), sv(i, 0).add(&sv(i, 1)).add(&sv(i, 2)).add(&sv(i, 3))];
                    let xs: Vec<[Fv; 4]> = (0..n).map(|i| if i == 0 { fm(0) } else { let (p, r) = (fm(0), fm(i)); std::array::from_fn(|e| p[e].add(&r[e])) }).collect();
                    let pws: Vec<Fv> = (0..n).map(|i| if n == 4 { let sq = pw(dig(j, i), 2, 0); let cu = c.word(kmul(sq.v(), pts[i]) ^ (h.cheat == Some((k0, 4)) && i == 3) as u64); chk(c, "cl.cube", |c| c.enforce(sq.f(), al[i].f(), cu.f())); Fv::pack(&[al[i].clone(), sq, cu]) } else { al[i].f().clone() }).collect(); let da: Vec<Fv> = (1..n).map(|i| pws[i].add(&pws[0])).collect();
                    for (i, kid) in kids.iter().enumerate() { let e = dig(j + 1, i); let be = pw(&e[2..], 1, 0).xor(&c.ck(16)); let yk = Fv::pack(&[kid[0].clone(), kid[1].clone(), z.clone()]); let ch = h.cheat.filter(|x| x.0 == k0 + i).map_or(0, |x| x.1);
                        let mut lv = lag(&pts, be.v())[1..].to_vec(); let pick = |x: &[Fv; 4]| x[0].v + x[1].v.mulk(e[0].v()) + (x[2].v + x[3].v.mulk(e[0].v())).mulk(e[1].v());
                        let solve = |u: F, v: F, r: F| { let di = kinv(kmul(u.0[0], v.0[1]) ^ kmul(u.0[1], v.0[0])); (kmul(di, kmul(r.0[0], v.0[1]) ^ kmul(r.0[1], v.0[0])), kmul(di, kmul(u.0[0], r.0[1]) ^ kmul(u.0[1], r.0[0]))) };
                        if ch == 1 { (lv[0], lv[1]) = solve(pick(&xs[1]), pick(&xs[2]), yk.v + pick(&xs[0]) + pick(&xs[3]).mulk(lv[2])); } if ch == 5 { lv[0] ^= 1; }
                        let mut mv: Vec<u64> = lv.iter().map(|l| kmul(*l, e[0].v())).collect(); if ch == 6 { mv[0] ^= 1; }
                        if ch == 2 { let o = |x: &[Fv; 4]| x[1].v + x[3].v.mulk(e[1].v()); let r = (1..n).fold(yk.v + pick(&xs[0]), |s, k| s + pick(&xs[k]).mulk(lv[k - 1])); let (p, r) = solve(o(&xs[1]), o(&xs[2]), r); mv[0] ^= p; mv[1] ^= r; }
                        let l: Vec<Kv> = lv.iter().map(|v| c.word(*v)).collect(); let mu: Vec<Kv> = mv.iter().map(|v| c.word(*v)).collect();
                        if n == 4 { let b2 = pw(&e[2..], 2, 0).xor(&c.ck(256)); let hi = Fv::pack(&[z.clone(), z.clone(), be.clone()]); let r = Fv::pack(&[be.clone(), b2.clone(), z.clone()]).add(&pws[0]);
                            chk(c, "cl.lambda", |c| c.dot_eq(&[(l[0].f(), &da[0]), (l[1].f(), &da[1]), (l[2].f(), &da[2]), (b2.f(), &hi)], &r)); chk(c, "cl.mu", |c| c.enforce(e[0].f(), &Fv::pack(&l), &Fv::pack(&mu))); }
                        else if n == 2 { chk(c, "cl.lambda2", |c| c.enforce(l[0].f(), &da[0], be.xor(&al[0]).f())); chk(c, "cl.mu2", |c| c.enforce(e[0].f(), l[0].f(), mu[0].f())); }
                        let ps = |o: usize| { let mut p = vec![(e[0].f(), &xs[0][o + 1])]; for k in 1..n { p.push((l[k - 1].f(), &xs[k][o])); p.push((mu[k - 1].f(), &xs[k][o + 1])); } p }; let ev = |o: usize| ps(o).iter().fold(xs[0][o].v, |s, p| s + p.0.v * p.1.v);
                        let wv = if ch == 3 { ev(0) + yk.v } else { ev(2) }; let w = Fv::pack(&[c.word(wv.0[0]), c.word(wv.0[1]), z.clone()]); chk(c, "cl.half", |c| c.dot_eq(&ps(2), &w.add(&xs[0][2])));
                        let mut p = ps(0); p.push((e[1].f(), &w)); chk(c, "cl.label", |c| c.dot_eq(&p, &yk.add(&xs[0][0]))); } }
                kids = o; }
            y = kids.pop().unwrap();
            for j in (0..sl).rev() { let lo = 2 * (sl - 1 - j); let hi = (lo + 2).min(self.s[k]); y = hash(c, tk | (256 + j as u64) << 40, &z, &adr(at, hi), self.start(k) + j, Some((&y, &at[lo], if hi - lo == 2 { &at[lo + 1] } else { &z }))).1; } }
        q.flush(c); chk(c, "ht.root", |c| for i in 0..2 { c.eqk(&y[i], &ak[i]); }); } }
/// the device's byte stream carried in a Sig
pub(crate) fn wrap(b: &[u8]) -> Sig { Sig { r: [b.len() as u64, 0, 0, 0], rows: words(b).chunks(8).map(|w| Row { x: [0; 3], b: std::array::from_fn(|i| *w.get(i).unwrap_or(&0)) }).collect() } }
pub(crate) fn expand(g: &Geo, ak: &Desc, cache: &[Lb], m: &Dg, s: &Sig) -> Sig { let mut c = cache.to_vec(); c.resize(1 << g.s[0], [0; 2]);
    // a malformed stream gives a signature that fails to verify
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| flat(&rf::expand(&g.reference(0), ak, m, &bytes(&s.rows.iter().flat_map(|r| r.b).collect::<Vec<_>>())[..s.r[0] as usize], &c)))).unwrap_or(Sig { r: Z, rows: vec![Row::default(); g.rows()] }) }
/// Attack tests: a signature from other secrets under ak's addresses (set s may differ in its grinding); only the root differs.
pub fn foreign(s: &rf::Set, ak: &Desc, m: &Dg, seed: u64) -> Sig { let mut k = rf::Keys::new(&[seed; 4], &Z, s, &Z); k.pid = rf::pid(ak); flat(&rf::expand(s, ak, m, &k.pass(ak, m, None, 0, rf::Fault::None).clear, &key(&k.gen(None, rf::Fault::None).clear).2)) }
pub(crate) fn key(b: &[u8]) -> (Desc, Dg, Vec<Lb>) { let w = words(b); let n = w.len() - 8; (w[n..n + 4].try_into().unwrap(), w[n + 4..].try_into().unwrap(), w[..n].chunks(2).map(|c| [c[0], c[1]]).collect()) }
