//! Circuit for the reference encoding (ladder::signer) and the two-lane rule with a 7-key leaf. Signatures come from the reference device.
use crate::*; use crate::coded::{Pk, CHEAT}; use prover::{circuit::*, field::*}; use std::sync::Mutex; use ladder::signer as rf;
static SEL: Mutex<Option<(rf::Set, usize)>> = Mutex::new(None);
pub fn select(s: rf::Set, rows: usize) { *SEL.lock().unwrap() = Some((s, rows)) } pub fn selected() -> Option<(rf::Set, usize)> { SEL.lock().unwrap().clone() }
pub fn main_set() -> rf::Set { rf::Set::coded(&[10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], 4, 75, 8) }
fn mask(n: usize) -> u64 { if n >= 64 { !0 } else { (1 << n) - 1 } }
fn lag(p: &[u64], z: u64) -> Vec<u64> { (0..p.len()).map(|k| { let (mut n, mut d) = (1, 1); for j in 0..p.len() { if j != k { n = kmul(n, z ^ p[j]); d = kmul(d, p[k] ^ p[j]); } } kmul(n, kinv(d)) }).collect() }
pub fn flat(g: &rf::Sig) -> Sig { Sig { r: g.r, rows: g.segs.iter().flat_map(|x| x.sel.iter().chain(&x.lad)).chain(&g.bot).map(|r| Row { x: r.0, b: r.1 }).collect() } }
/// bits g..n of y; bits below g are zero because they are left out of the sum
fn split(c: &mut Cx, q: &mut Pk, nm: &'static str, y: &Dv, g: usize, n: usize) -> Vec<Kv> { let mut o = vec![]; for w in 0..(n + 63) / 64 { let u = (n - 64 * w).min(64); let x = if u == 64 { y[w].clone() } else { andc(c, &y[w], mask(u)) }; let mut s = Kv::default();
    for i in 0..u { if w > 0 || i >= g || !on(nm) { let b = c.word(x.v() >> i & 1); q.put(c, &b, &b, &b); s.acc_bit(&b, 1 << i); if w > 0 || i >= g { o.push(b); } } } c.eqk(&s, &x); } o }
pub fn verify_in(s: &rf::Set, c: &mut Cx, ty: &Kv, ak: &[Kv], m: &Dv, sg: &Sig) { let (z, t, dr, d, hh) = (Kv::default(), c.ck(9 << 54), Row::default(), s.d(), s.below(0) as usize); let rw = |i: usize| sg.rows.get(i).unwrap_or(&dr);
    let dg = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::New(sg.r[i]) } else if i < 8 { In::Wire(&ak[i - 4]) } else { In::Wire(&m[i - 8]) })).1; let mut q = Pk(vec![]);
    let p2 = andc(c, &ak[3], mask(24)); let pw = c.ck(s.word() >> 32 << 32).xor(&ty.scale(1 << 24)); chk(c, "cl.set", |c| c.eqk(&ak[3].xor(&p2), &pw));
    let db = split(c, &mut q, "cl.grind0", &dg, s.g0 as usize, s.g0 as usize + hh + 2 * s.lp);
    // index >> sh with its low cut bits cleared
    let adr = |c: &mut Cx, sh: usize, cut: usize, keep: bool| { let (mut t, mut u) = (z.clone(), p2.scale(1 << 40)); for b in cut..hh - sh { if b < 32 { u.acc_bit(&db[sh + b], 1 << (8 + b)) } else { t.acc_bit(&db[sh + b], 1 << (b - 32)) } }
        if keep { let mut f = |x: Kv| { let w = c.word(x.v()); c.eqk(&w, &x); w }; if hh - sh > 32 { t = f(t); } u = f(u); } (t, u) };
    let hash = |c: &mut Cx, t: &Kv, u: &Kv, r: &Row, sel: Option<(&Dv, &Kv, &Kv)>| { let key = [In::New(r.x[0]), In::New(r.x[1]), In::New(r.x[2] ^ u.v()), In::Wire(&ak[2])];
        let o = match sel { Some((y, b0, b1)) if on("cl.link") => c.node4(t, key, &[y[0].clone(), y[1].clone()], b0, b1, &r.b), _ => { let mut k = key.into_iter(); c.h(t, &std::array::from_fn(|a| k.next().unwrap_or_else(|| In::New(r.b[a - 4])))) } }; let e = andc(c, &o.0[2], !255); chk(c, "cl.pin", |c| c.eqk(&e, u)); o };
    let start = |k: usize| (0..k).map(|k| s.sel(k) + 1 + s.v).sum::<usize>(); let (t0, u0) = adr(c, 0, 0, true); let mut y: Option<Dv> = None;
    for j in (0..=s.lp).rev() { let mut t = c.ck(8 << 54 | 1 << 53 | (j as u64) << 46).xor(&t0); for i in 0..j.min(s.w) { for b in 0..2 { t.acc_bit(&db[hh + 2 * (j - i - 1) + b], 1 << (46 - 2 * s.w + 2 * i + b)); } }
        y = Some(hash(c, &t, &u0, rw(start(d) + j), y.as_ref().map(|y| (y, &db[hh + 2 * j], &db[hh + 2 * j + 1]))).1); }
    let mut y = y.unwrap(); let nl = s.prof.len(); let bb = |j: usize| if j == 0 { 1 } else { s.prof[j - 1] }; let lw = |j: usize| s.wd(j).trailing_zeros() as usize; let row = |j: usize| (0..j).map(bb).sum::<usize>(); let off = |j: usize| (1..j).map(|i| bb(i) * lw(i)).sum::<usize>(); assert!(s.prof.iter().all(|b| [1, 2, 4].contains(b)));
    for k in (0..d).rev() { let (st, n, sh) = (start(k), s.sel(k), s.below(k + 1) as usize); let bs = split(c, &mut q, "cl.grind", &y, s.g as usize, s.g as usize + off(nl + 1)); let tk = |x: usize| 8 << 54 | (k as u64) << 49 | (x as u64) << 40;
        let (t0, u) = adr(c, sh, 0, true); let mut kids: Vec<Dv> = vec![]; let dig = |j: usize, i: usize| &bs[off(j) + i * lw(j)..][..lw(j)];
        let pw = |b: &[Kv], e: usize| { let mut v = z.clone(); for (t, x) in b.iter().enumerate() { v.acc_bit(x, 1 << (e * t)); } v };
        for j in (0..=nl).rev() { let b = bb(j); let al: Vec<Kv> = (0..b).map(|i| if j > 0 { pw(dig(j, i), 1) } else { z.clone() }).collect(); let one = b == 1 && kids.len() == 1;
            let (iv, o): (Vec<_>, Vec<_>) = (0..b).map(|i| { let t = c.ck(tk(j << 4)).xor(&t0).xor(&al[i].scale(1 << 40)); hash(c, &t, &u, rw(st + n + row(j) + i), one.then(|| (&kids[0], &dig(j + 1, 0)[0], &dig(j + 1, 0)[1]))) }).unzip();
            if j == nl && b > 1 { let mut p: Option<Kv> = None; for i in 0..b { for l in 0..i { let e = al[i].xor(&al[l]); p = Some(match p { None => e, Some(p) => q.mul(c, &p, &e) }); } } let p = p.unwrap(); let (w, o) = (c.word(kinv(p.v())), c.ck(1)); chk(c, "cl.distinct", |c| c.enforce(p.f(), w.f(), o.f())); }
                if j < nl && !one { let pws: Vec<Fv> = (0..b).map(|i| if b == 4 { let s = pw(dig(j, i), 2); let cu = q.mul(c, &s, &al[i]); Fv::pack(&[al[i].clone(), s, cu]) } else { al[i].f().clone() }).collect(); let da: Vec<Fv> = (1..b).map(|i| pws[i].add(&pws[0])).collect();
                    // xs[i][e]: row 0's block (i = 0) or its difference with row i; e = slots 0, 0+1, 0+2, all
                    let sl = |i: usize, s: usize| Fv::pack(&[iv[i][4 + 2 * s].clone(), iv[i][5 + 2 * s].clone(), z.clone()]); let fm = |i: usize| [sl(i, 0), sl(i, 0).add(&sl(i, 1)), sl(i, 0).add(&sl(i, 2)), sl(i, 0).add(&sl(i, 1)).add(&sl(i, 2)).add(&sl(i, 3))];
                    let xs: Vec<[Fv; 4]> = (0..b).map(|i| if i == 0 { fm(0) } else { let (p, r) = (fm(0), fm(i)); std::array::from_fn(|e| p[e].add(&r[e])) }).collect(); let pts: Vec<u64> = al.iter().map(|x| x.v()).collect();
                    for (i, kid) in kids.iter().enumerate() { let e = dig(j + 1, i); let be = pw(&e[2..], 1).xor(&c.ck(16)); let yk = Fv::pack(&[kid[0].clone(), kid[1].clone(), z.clone()]); let ch = if CHEAT.get().0 == st + n + row(j + 1) + i { CHEAT.get().1 } else { 0 };
                        let mut lv = lag(&pts, be.v())[1..].to_vec(); let pick = |x: &[Fv; 4]| x[0].v + x[1].v.mulk(e[0].v()) + (x[2].v + x[3].v.mulk(e[0].v())).mulk(e[1].v());
                        let solve = |u: F, v: F, r: F| { let di = kinv(kmul(u.0[0], v.0[1]) ^ kmul(u.0[1], v.0[0])); (kmul(di, kmul(r.0[0], v.0[1]) ^ kmul(r.0[1], v.0[0])), kmul(di, kmul(u.0[0], r.0[1]) ^ kmul(u.0[1], r.0[0]))) };
                        if ch == 1 { if b == 4 { (lv[0], lv[1]) = solve(pick(&xs[1]), pick(&xs[2]), yk.v + pick(&xs[0]) + pick(&xs[3]).mulk(lv[2])); } else { lv[0] ^= 1; } }
                        let mut mv: Vec<u64> = lv.iter().map(|l| kmul(*l, e[0].v())).collect();
                        if ch == 2 { let o = |x: &[Fv; 4]| x[1].v + x[3].v.mulk(e[1].v()); let r = (1..b).fold(yk.v + pick(&xs[0]), |s, k| s + pick(&xs[k]).mulk(lv[k - 1])); let (p, r) = solve(o(&xs[1]), o(&xs[2]), r); mv[0] ^= p; mv[1] ^= r; }
                        let l: Vec<Kv> = lv.iter().map(|v| c.word(*v)).collect(); let mu: Vec<Kv> = mv.iter().map(|v| c.word(*v)).collect();
                        if b == 4 { let b2 = pw(&e[2..], 2).xor(&c.ck(256)); let hi = Fv::pack(&[z.clone(), z.clone(), be.clone()]); let r = Fv::pack(&[be.clone(), b2.clone(), z.clone()]).add(&pws[0]);
                            chk(c, "cl.lambda", |c| c.dot_eq(&[(l[0].f(), &da[0]), (l[1].f(), &da[1]), (l[2].f(), &da[2]), (b2.f(), &hi)], &r)); chk(c, "cl.mu", |c| c.enforce(e[0].f(), &Fv::pack(&l), &Fv::pack(&mu))); }
                        else if b == 2 { if on("cl.lambda") { q.put(c, &l[0], &al[0].xor(&al[1]), &be.xor(&al[0])); } if on("cl.mu") { q.put(c, &e[0], &l[0], &mu[0]); } }
                        let ps = |o: usize| { let mut p = vec![(e[0].f(), &xs[0][o + 1])]; for k in 1..b { p.push((l[k - 1].f(), &xs[k][o])); p.push((mu[k - 1].f(), &xs[k][o + 1])); } p }; let ev = |o: usize| ps(o).iter().fold(xs[0][o].v, |s, p| s + p.0.v * p.1.v);
                        let wv = if ch == 3 { ev(0) + yk.v } else { ev(2) }; let w = Fv::pack(&[c.word(wv.0[0]), c.word(wv.0[1]), z.clone()]); chk(c, "cl.half", |c| c.dot_eq(&ps(2), &w.add(&xs[0][2])));
                        let mut p = ps(0); p.push((e[1].f(), &w)); chk(c, "cl.label", |c| c.dot_eq(&p, &yk.add(&xs[0][0]))); } }
                kids = o; }
        y = kids.pop().unwrap();
        for j in (0..n).rev() { let lo = 2 * (n - 1 - j); let hi = (lo + 2).min(s.hs[k] as usize); let (t, u) = adr(c, sh, hi, false); let t = t.xor(&c.ck(tk(256 + j))); y = hash(c, &t, &u, rw(st + j), Some((&y, &db[sh + lo], if hi > lo + 1 { &db[sh + lo + 1] } else { &z }))).1; } }
    q.flush(c); chk(c, "cl.root", |c| for i in 0..2 { c.eqk(&y[i], &ak[i]); }); }
/// w.bits = t, i_0, i_1, 7 keys. rho = 2 includes the delegation bit (w.chain, w.sub, w.until2).
pub fn rule_in(s: &rf::Set, rho: usize, c: &mut Cx, w: &AuthWit, m: &Dv, h: &Kv, expiry: &Kv) -> Dv { let e = w.bits.clone().unwrap_or(vec![0; 31]); let (z, one) = (Kv::default(), c.ck(1));
    let (v, pol) = gadget::leaf_words(c, w, &[&[w.leaf.alg, w.leaf.from, w.leaf.until, e[0]][..], &e[3..31]].concat(), h, expiry);
    let two = if rho > 1 { bit(c, "a.bit", (e[0] == 2) as u64) } else { z.clone() }; chk(c, "a.t", |c| c.eqk(&v[0], &one.xor(&two.scale(3))));
    let pick = |c: &mut Cx, i: u64| { let b: Vec<Kv> = (0..7).map(|j| bit(c, "a.bit", (j == i) as u64)).collect(); let (mut t, mut x) = (z.clone(), z.clone()); for j in 0..7 { t = t.xor(&b[j]); x = x.xor(&b[j].scale(1 << j)); }
        // one-hot: odd weight and x & (x - 1) = 0, as prefix sums
        chk(c, "a.hot", |c| { c.eqk(&t, &one); let mut p = b[0].clone(); for j in 1..7 { c.enforce(p.f(), b[j].f(), z.f()); p = p.xor(&b[j]); } });
        let mut ak = vec![]; for r in [0..3, 3..4] { let p: Vec<Fv> = (0..7).map(|j| Fv::pack(&(0..3).map(|a| if a < r.len() { v[1 + 4 * j + r.start + a].clone() } else { z.clone() }).collect::<Vec<_>>())).collect();
            let o: Vec<Kv> = (0..3).map(|a| if a < r.len() { c.word(if i < 7 { e[3 + 4 * i as usize + r.start + a] } else { w.sub[r.start + a] }) } else { z.clone() }).collect(); chk(c, "a.member", |c| c.dot_eq(&b.iter().zip(&p).map(|(b, p)| (b.f(), p)).collect::<Vec<_>>(), &Fv::pack(&o))); ak.extend_from_slice(&o[..r.len()]); } (ak, x) };
    let (a0, x0) = pick(c, e[1]); if rho == 1 { verify_in(s, c, &one, &a0, m, &w.sig[0]); return pol; }
    let (a1, x1) = pick(c, e[2]); let lt = c.less(&[x0], &[x1]).xor(&one); chk(c, "a.incr", |c| c.enforce(lt.f(), two.f(), z.f()));
    let ch = bit(c, "a.bit", w.chain); chk(c, "a.chain_t", |c| c.enforce(ch.f(), two.f(), z.f())); let (u, cm) = hk_in(c, "cert", &[A::N(&w.sub), A::W(&pol), A::N(&[w.until2])]);
    chk(c, "a.until2", |c| { let l = c.less(&[expiry.clone()], &[u[8].clone()]); c.eqk(&l, &one) }); chk(c, "a.second", |c| { let n = not(c, &ch); eq_if(c, &n, &u[..4], &a1) });
    let m0 = seld(c, &ch, m, &cm); verify_in(s, c, &one.xor(&ch.scale(3)), &a0, &m0, &w.sig[0]); verify_in(s, c, &one, &u[..4], m, &w.sig[1]); pol }
pub struct Quorum { pub t: u64, pub keys: Vec<rf::Key>, pub who: [usize; 2] }
impl Quorum { pub fn new(s: &rf::Set, t: u64, n: u64) -> Quorum { Quorum { t, keys: (0..n).map(|i| rf::Key::new(2 + i, s)).collect(), who: [0, (t as usize - 1) * (n as usize - 1)] } }
    fn aks(&self) -> Vec<u64> { (0..7).flat_map(|i| self.keys.get(i).map_or(Z, |k| k.ak)).collect() } fn path() -> PolPath { (0..3).map(|i| (i & 1, [i + 5; 4])).collect() }
    pub fn lay(&self, i: [u64; 2], chain: u64, sub: Desc, until2: u64, sig: [Sig; 2]) -> AuthWit { AuthWit { leaf: Leaf::always(Z), path: Self::path(), chain, sub, until2, sig, bits: Some([vec![self.t, i[0], i[1]], self.aks()].concat()) } } }
impl Signer for Quorum { fn pol(&self) -> Dg { pol_climb(hk("pl", &[vec![1, 0, !0, self.t], self.aks()].concat()), &Self::path()) } fn hashes(&self) -> Hashes { Hashes { gen: vec![], sign: vec![] } }
    fn sign(&self, m: &Dg) -> AuthWit { self.lay(self.who.map(|x| x as u64), 0, self.keys[self.who[1]].ak, !0, self.who.map(|i| flat(&self.keys[i].sign(m)))) } }
#[cfg(test)] mod t { use super::*;
    fn force(sh: &str, f: &dyn Fn(&mut Cx, bool) -> Vec<Kv>) -> bool { let sh = Shape::parse(sh); let g = |c: &mut Cx, b| { let v = f(c, b); let d = c.hw(11 << 54, &v); for i in 0..4 { c.public(1 + i, &d[i]); } };
        let mut c = Cx::new(Mode::Setup, &sh); g(&mut c, false); let ci = c.finish().1.unwrap(); let mut x = [0; 8];
        let p = (0..9).find_map(|i| { let mut c = Cx::new(Mode::Witness, &sh); g(&mut c, true); let w = c.finish().0; x = w.x; prover::prove::prove_dbg(&ci, &ci.vk, w, &[i, 9, 9, 9], false, &mut Default::default()) }).expect("no proof"); failed(); prover::verify::verify(&ci, &x, &p).0 }
    const SH: &str = "10,50,1,1,8,0,256,6,10,57,10,4,10,32,10";
    fn inl(s: &rf::Set, ak: &Desc, m: &Dg, g: &Sig) -> (bool, Count) { let mut c = Cx::native(); let (a, m, o) = (c.digest(ak), c.digest(m), c.ck(1)); verify_in(s, &mut c, &o, &a, &m, g); failed(); (c.ok, c.n) }
    fn real(s: &rf::Set, ak: &Desc, m: &Dg, g: &Sig) -> bool { let ok = force(SH, &|c, b| { let (a, x, o) = (c.digest(ak), c.digest(m), c.ck(1)); verify_in(s, c, &o, &a, &x, &if b { g.clone() } else { blank_sig(0) }); [a, x].concat() }); assert_eq!(ok, inl(s, ak, m, g).0); ok }
    #[test] fn cross() { for s in [main_set(), rf::Set::coded(&[10, 6, 6, 6, 6, 6, 6, 5, 5, 5], 4, 66, 10), rf::Set::coded(&[10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], 4, 92, 10), rf::Set::coded(&[3, 1, 2], 2, 20, 2)] { let k = rf::Key::new(2, &s);
        for i in 0..40 { let g = flat(&k.sign(&[i; 4])); assert!(inl(&s, &k.ak, &[i; 4], &g).0 && !inl(&s, &k.ak, &[i + 1; 4], &g).0); }
        let (m, mut r) = ([1, 2, 3, 4], Rng::new(1)); let g = flat(&k.sign(&m)); for j in 0..g.rows.len() { for w in [r.below(11), 2, 11 + r.below(8)] { let (mut f, mut a, w, b) = (g.clone(), k.ak, w as usize, 1 << r.below(64)); if w < 3 { f.rows[j].x[w] ^= b } else if w < 11 { f.rows[j].b[w - 3] ^= b } else if w < 15 { a[w - 11] ^= b } else { f.r[w - 15] ^= b } assert!(!inl(&s, &a, &m, &f).0); } }
        assert!(real(&s, &k.ak, &m, &g)); println!("cross {:?} flips {} {:?}", s.hs, 3 * g.rows.len(), inl(&s, &k.ak, &m, &g).1); } }
    #[test] fn attacks() { let s = rf::Set::coded(&[3, 3], 2, 30, 2); let k = rf::Key::new(4, &s); let (ak, p) = (k.ak, rf::pid(&k.ak));
        let only = |nm: &str, ak: &Dg, g: &Sig, m: &Dg| { assert!(!real(&s, ak, m, g), "{nm} accepted"); let o = without(&[nm], || real(&s, ak, m, g)); println!("{nm}: rejected; accepted without the check: {o}"); o };
        let hon = k.sign(&Z); let at = s.index(&rf::digest(&hon.r, &ak, &Z)); let kk = k.dev.k(); let mut all = std::collections::HashMap::new(); kk.ladder(1, &kk.keys(at)[1], at, |q, r, _| { all.insert(q, *r); });
        let redo = |f: &dyn Fn(bool, bool, bool) -> bool| { let mut g = hon.clone(); loop { g.bot[0].0[0] += 1; let y = rf::head(&s, &p, 2, at, &g.bot[0]); let e = s.pos(&y); if f(y[0] & 3 == 0, s.shape(&e[..44]), s.shape(&e[44..])) { g.segs[1].lad = e.iter().map(|q| all[q]).collect(); assert!(!rf::verify(&s, &ak, &Z, &g)); return flat(&g); } } };
        assert!(only("cl.grind", &ak, &redo(&|a, b, c| !a && b && c), &Z)); assert!(only("cl.distinct", &ak, &redo(&|a, b, c| a && b && !c), &Z)); assert!(!only("cl.distinct", &ak, &redo(&|a, b, c| a && !b && c), &Z));
        for (nm, w, b) in [("cl.set", 3, 50), ("cl.set", 3, 25), ("cl.root", 0, 1)] { let mut a = ak; a[w] ^= 1 << b; let g = rf::expand(&s, &a, &Z, &kk.pass(&a, &Z, None, 0, rf::Fault::None).clear, &k.cache); assert!(only(nm, &a, &flat(&g), &Z)); }
        { let mut a = ak; a[3] ^= 4; let o = kk.pass(&a, &Z, None, 0, rf::Fault::None); let mut g = flat(&rf::expand_p(&s, &a, &p, &Z, &o.clear, &k.cache)); for r in &mut g.rows { r.x[2] ^= 4 << 40; } assert!(only("cl.pin", &a, &g, &Z)); }
        { let t = rf::Set::coded(&[1], 1, 3, 2); let q = rf::Key::new(4, &t); let mut g = flat(&q.sign(&Z)); let d = rf::digest(&g.r, &q.ak, &Z)[0]; loop { g.r[0] += 1; let e = rf::digest(&g.r, &q.ak, &[1; 4])[0] ^ d; if e & 511 == 1 { break; } } assert!(!real(&t, &q.ak, &[1; 4], &g) && without(&["cl.grind0"], || real(&t, &q.ak, &[1; 4], &g))); }
        { let mut g = flat(&hon); g.rows[105].x[0] ^= 1; assert!(only("cl.link", &ak, &g, &Z)); }
        let (last, mut hit) = (99, 0); for i in 0..10 { let (m, mut g) = ([i; 4], flat(&k.sign(&[i; 4]))); g.rows[last].x[0] ^= 1; if i == 0 { assert!(only("cl.label", &ak, &g, &m)); CHEAT.set((last, 1)); assert!(only("cl.lambda", &ak, &g, &m)); CHEAT.set((last, 2)); assert!(only("cl.mu", &ak, &g, &m)); }
            CHEAT.set((last, 3)); hit += only("cl.half", &ak, &g, &m) as u32; CHEAT.set((!0, 0)); } assert!(hit > 0); }
    #[test] fn rule() { let s = rf::Set::coded(&[3, 3], 2, 30, 2); let m = [7; 4]; let go = |w: &AuthWit| force(SH, &|c, b| { let (x, h, e) = (c.digest(&m), c.ck(5), c.ck(9)); let p = rule_in(&s, 2, c, &if b { w.clone() } else { AuthWit::default() }, &x, &h, &e); [p, x].concat() });
        let only = |nm: &[&str], w: &AuthWit| { assert!(!go(w), "{nm:?}"); let o = without(nm, || go(w)); println!("{nm:?} rejected; accepted without: {o}"); assert!(o); };
        let mut q = Quorum::new(&s, 2, 7); let g: Vec<Sig> = q.keys.iter().map(|k| flat(&k.sign(&m))).collect(); let pr = |q: &Quorum, a: usize, b: usize| q.lay([a as u64, b as u64], 0, q.keys[b].ak, !0, [g[a].clone(), g[b].clone()]);
        for a in 0..7 { for b in 0..7 { assert_eq!(go(&pr(&q, a, b)), a < b); } } only(&["a.incr"], &pr(&q, 3, 3));
        let ev = rf::Key::new(99, &s); let eg = flat(&ev.sign(&m)); only(&["a.second"], &q.lay([0, 1], 0, ev.ak, !0, [g[0].clone(), eg.clone()]));
        q.t = 3; only(&["a.t"], &pr(&q, 0, 1)); q.t = 0; only(&["a.t"], &pr(&q, 0, 1)); q.t = 1; assert!(go(&pr(&q, 4, 4))); only(&["a.hot", "a.member"], &q.lay([7, 7], 0, ev.ak, !0, [eg.clone(), eg.clone()]));
        let mut c = s.clone(); c.ty = 2; q.keys[1] = rf::Key::new(50, &c); let cert = |q: &Quorum, i: usize, u| q.lay([i as u64, 2], 1, ev.ak, u, [flat(&q.keys[i].sign(&chain_msg(&ev.ak, &q.pol(), u))), eg.clone()]);
        assert!(go(&cert(&q, 1, 10))); only(&["a.until2"], &cert(&q, 1, 9)); only(&["cl.set"], &cert(&q, 0, 10)); let cg = flat(&q.keys[1].sign(&m)); only(&["cl.set"], &q.lay([1, 1], 0, q.keys[1].ak, !0, [cg.clone(), cg])); q.t = 2; only(&["a.chain_t"], &cert(&q, 1, 10)); } }
