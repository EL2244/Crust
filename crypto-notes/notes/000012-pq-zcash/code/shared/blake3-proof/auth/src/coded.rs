//! Hypertree with coded one-time layers and shared roots. Heights are fixed in the circuit or, with hid, read from the key.
use crate::*; use prover::{circuit::*, field::*}; use std::sync::Mutex; use walk::hash::xof;
/// n1 rows of width 1 after the first, then prof; digit bits below pure are index only, the next flex bits index or message
#[derive(Clone, Debug)] pub struct Seg { pub h: usize, pub pure: usize, pub flex: usize, pub n1: usize, pub prof: Vec<usize>, pub g: usize }
#[derive(Clone, Debug)] pub struct Set { pub seg: Vec<Seg>, pub w: usize, pub lb: usize, pub g0: usize, pub hid: bool, pub am: usize }
static SEL: Mutex<Option<(Set, usize)>> = Mutex::new(None);
pub fn select(s: Set, rows: usize) { *SEL.lock().unwrap() = Some((s, rows)) } pub fn selected() -> Option<(Set, usize)> { SEL.lock().unwrap().clone() }
// Test hook (row, kind), off by default and shared with quorum.rs. Kinds 1 to 4 falsify the witness in the ways that the checks cl.lambda, cl.mu, cl.half and cl.pin catch.
thread_local! { pub static CHEAT: std::cell::Cell<(usize, u8)> = std::cell::Cell::new((!0, 0)); }
type Blk = [u64; 8]; const TB: usize = 33; const WM: usize = 5;
fn mask(n: usize) -> u64 { if n >= 64 { !0 } else { (1 << n) - 1 } } fn m128(n: usize) -> u128 { (1 << n) - 1 }
fn at(d: &[u64], o: usize, n: usize) -> u64 { (0..n).map(|i| (d[(o + i) / 64] >> ((o + i) % 64) & 1) << i).sum() }
fn tw0(k: usize, j: usize) -> u64 { 8 << 54 | (k as u64) << 50 | (j as u64) << 43 }
pub const PB: Blk = [0x243f6a8885a308d3, 0x13198a2e03707344, 0xa4093822299f31d0, 0x082efa98ec4e6c89, 0x452821e638d01377, 0xbe5466cf34e90c6c, 0xc0ac29b7c97c50dd, 0x3f84d5b5b5470917];
/// low tweak bits, key words 2 and 3, in address layout am (0, 1 or 2)
pub fn addr(am: usize, pid: u128, a: u128, x: u64) -> (u64, u64, u64) { let (u, pb) = (pid as u64, (pid >> 64) as u64); match am { 0 => (a as u64 & mask(TB), x, u ^ (a >> TB) as u64), 1 => (pb & mask(33), a as u64, u), _ => (pb & mask(25) | ((a >> 56) as u64) << 25, x.rotate_left(56) ^ a as u64 & mask(56), u) } }
fn pid(ak: &Desc) -> u128 { ak[2] as u128 | (ak[3] as u128) << 64 }
fn lag(p: &[u64], z: u64) -> Vec<u64> { (0..p.len()).map(|k| { let (mut n, mut d) = (1, 1); for j in 0..p.len() { if j != k { n = kmul(n, z ^ p[j]); d = kmul(d, p[k] ^ p[j]); } } kmul(n, kinv(d)) }).collect() }
fn comb(l: &[u64], b: &[Blk]) -> Blk { if l.len() == 1 { return b[0]; } std::array::from_fn(|a| (0..l.len()).fold(0, |s, k| s ^ kmul(l[k], b[k][a]))) }
impl Seg { fn b(&self, j: usize) -> usize { if j <= self.n1 { 1 } else { self.prof[j - self.n1 - 1] } } fn layers(&self) -> usize { self.n1 + self.prof.len() }
    fn lw(&self, j: usize) -> usize { 2 + self.b(j - 1).trailing_zeros() as usize } fn row(&self, j: usize) -> usize { (0..j).map(|i| self.b(i)).sum() }
    /// offset of layer j's digits in the string (index-only bits, then bits of the child's output)
    fn off(&self, j: usize) -> usize { (1..j).map(|i| self.b(i) * self.lw(i)).sum() } fn ny(&self) -> usize { self.off(self.layers() + 1) - self.pure }
    pub fn bits(&self) -> f64 { (self.ny() + self.g) as f64 - self.prof.iter().map(|&b| (1..=b).map(|x| (x as f64).log2()).sum::<f64>()).sum::<f64>() }
    fn new(h: usize, pure: usize, flex: usize, n1: usize, prof: Vec<usize>) -> Seg { let mut s = Seg { h, pure, flex, n1, prof, g: 0 }; s.g = (128. - s.bits() - 1e-9).ceil().max(0.) as usize; assert!(s.ny() <= 192 && h <= pure + flex && pure + flex <= 2 * n1); s }
    /// digits per layer; the flags say: zeros hold, flex zeros hold, inner layers distinct, last layer distinct
    fn digits(&self, ix: u64, y: &[u64]) -> (Vec<Vec<u64>>, [bool; 4]) { let bit = |t: usize| (if t < self.h { ix >> t & 1 } else { 0 }) ^ if t >= self.pure { at(y, t - self.pure, 1) } else { 0 }; let mut f = [y[3] & mask(self.g) == 0, y[0] & mask(self.h.saturating_sub(self.pure)) == 0, true, true]; let mut o = 0;
        let d = (1..=self.layers()).map(|j| { let v: Vec<u64> = (0..self.b(j)).map(|_| { o += self.lw(j); (0..self.lw(j)).map(|t| bit(o - self.lw(j) + t) << t).sum() }).collect(); f[2 + (j == self.layers()) as usize] &= v.iter().fold(0u32, |s, x| s | 1 << x).count_ones() as usize == v.len(); v }).collect(); (d, f) } }
impl Set { /// kind = widest layer (2 or 4); name = kind,d,htop,hmid,w,lb,g0,hid[/address layout[,height of each segment]]
    pub fn parse(s: &str) -> Set { let (s, ex) = s.split_once('/').unwrap_or((s, "0")); let ex: Vec<usize> = ex.split(',').map(|x| x.parse().unwrap()).collect(); let a: Vec<usize> = s.split(',').map(|x| x.parse().unwrap()).collect(); let hid = a[7] > 0;
        let seg = (0..a[1]).map(|k| { let h = *ex.get(1 + k).unwrap_or(&a[2 + (k > 0) as usize]); let e = 2 * (k == 0) as usize; let four = |n: usize, t: &[usize]| [&[2][..], &vec![4; n], t].concat();
            match (a[0], hid) { (2, false) => Seg::new(h, h, 0, (h + 1) / 2, vec![2; 25]), (_, false) => Seg::new(h, h, 0, h / 2 + 1, four(11, &[])),
                (2, true) => Seg::new(h, 2 + 2 * e, 10, 6 + e, vec![2; 24]), (_, true) => Seg::new(h, 4 + 2 * e, 8, 6 + e, four(10, &[2])) } }).collect();
        Set { seg, w: a[4], lb: a[5], g0: a[6], hid, am: ex[0] } }
    fn nb(&self) -> usize { [0, 33, 25][self.am] }
    pub fn word(&self) -> u64 { if self.am > 0 { return 7 << 44 | 2 << 40; } 7 << 44 | mask(self.seg[0].h) | mask(self.seg[1].h) << 16 | mask(2 * self.w) << 28 | !mask(64 - self.g0) }
    fn d(&self) -> usize { self.seg.len() } fn ao(&self, k: usize) -> usize { self.seg[..k].iter().map(|s| s.pure + s.flex).sum() }
    fn start(&self, k: usize) -> usize { self.seg[..k].iter().map(|s| s.row(s.layers() + 1)).sum() } pub fn rows(&self) -> usize { self.start(self.d()) + self.lb + 1 }
    fn pre(&self, k: usize, j: usize) -> usize { self.ao(k) + self.seg.get(k).map_or(0, |s| (2 * j).min(s.pure + s.flex)) }
    fn idx(&self, dg: &Dg) -> u128 { (0..self.d()).map(|k| (at(dg, self.ao(k), self.seg[k].h) as u128) << self.ao(k)).sum() }
    fn out(&self, pid: u128, k: usize, j: usize, idx: u128, v: u64, r: &Row) -> Blk { let a = idx & m128(self.pre(k, j)); let (t, w, u) = addr(self.am, pid, a, r.x[2]); xof(tw0(k, j) | v << TB | t, &[r.x[0], r.x[1], w, u], &r.b) }
    fn window(&self, dg: &Dg, i: usize) -> u64 { (0..i.min(self.w)).map(|t| at(dg, self.ao(self.d()) + 2 * (i - t - 1), 2) << (2 * t)).sum() }
    pub fn verify(&self, ak: &Desc, m: &Dg, s: &Sig) -> bool { if s.rows.len() != self.rows() || ak[3] & !mask(self.nb()) != self.word() { return false; } let dg = digest(&s.r, ak, m); let (idx, d) = (self.idx(&dg), self.d()); let (mut ok, mut y) = (dg[3] & !mask(64 - self.g0) == 0, [0; 8]);
        for j in (0..=self.lb).rev() { let r = &s.rows[self.start(d) + j]; if j < self.lb { let c = at(&dg, self.ao(d) + 2 * j, 2) as usize; ok &= r.b[2 * c..2 * c + 2] == y[..2]; } y = self.out(pid(ak), d, j, idx, self.window(&dg, j), r); }
        for k in (0..d).rev() { let (g, r) = (&self.seg[k], &s.rows[self.start(k)..]); let (dd, f) = g.digits((idx >> self.ao(k)) as u64, &y); if f != [true; 4] { return false; }
            for j in 1..=g.layers() { let up: Vec<Blk> = r[g.row(j - 1)..g.row(j)].iter().map(|r| r.b).collect();
                for (i, &v) in dd[j - 1].iter().enumerate() { let p = comb(&lag(if j > 1 { &dd[j - 2] } else { &[0] }, 16 + v / 4), &up); let c = v as usize % 4; ok &= p[2 * c..2 * c + 2] == self.out(pid(ak), k, j, idx, v, &r[g.row(j) + i])[..2]; } }
            y = self.out(pid(ak), k, 0, idx, 0, &r[0]); } ok && y[..2] == ak[..2] }
    pub fn verify_in(&self, c: &mut Cx, ak: &[Kv], m: &Dv, s: &Sig) { let (z, t, dr, d) = (Kv::default(), c.ck(9 << 54), Row::default(), self.d()); let row = |i: usize| s.rows.get(i).unwrap_or(&dr);
        let dg = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::New(s.r[i]) } else if i < 8 { In::Wire(&ak[i - 4]) } else { In::Wire(&m[i - 8]) })).1; let (a, mut q) = (self.ao(d), Pk(vec![])); let n = a + 2 * self.lb; assert!(n + if self.hid { 16 } else { self.g0 } <= 256);
        let p2 = if self.am > 0 { andc(c, &ak[3], mask(self.nb())) } else { z.clone() }; let mut pb = vec![]; let gm = if self.hid { let lo = andc(c, &ak[3], mask(48)); let ty = c.ck(7 << 44); pb = q.bits(c, &lo.xor(&ty), 38); ak[3].xor(&lo) } else { let pw = c.ck(self.word()); chk(c, "cl.set", |c| c.eqk(&ak[3].xor(&p2), &pw)); c.ck(!mask(64 - self.g0)) };
        let e = and(c, &dg[3], &gm); chk(c, "cl.grind0", |c| c.eqk(&e, &z)); let mut db = vec![];
        for w in 0..(n + 63) / 64 { let u = (n - 64 * w).min(64); let x = if self.hid && 64 * w < a { let mut mk = c.ck(!mask(a - 64 * w)); for k in 0..d { for t in self.ao(k)..self.ao(k + 1) { if t / 64 == w { mk.acc_bit(&pb[t - self.ao(k) + 16 * (k > 0) as usize], 1 << (t % 64)); } } } and(c, &dg[w], &mk) }
            else if u == 64 { dg[w].clone() } else { andc(c, &dg[w], mask(u)) }; db.extend(q.bits(c, &x, u)); }
        // address words, one committed pair per segment for the rows below the selector
        let adr = |c: &mut Cx, p: usize, keep: bool| { let (mut t, mut u) = (p2.clone(), if self.am > 0 { z.clone() } else { ak[2].clone() }); for b in 0..p { if self.am > 0 { if self.am == 1 || b < 56 { u.acc_bit(&db[b], 1 << b) } else { t.acc_bit(&db[b], 1 << (b - 31)) } } else if b < TB { t.acc_bit(&db[b], 1 << b) } else { u.acc_bit(&db[b], 1 << (b - TB)) } } if keep { let mut f = |x: Kv| { let w = c.word(x.v()); c.eqk(&w, &x); w }; t = f(t); if p > TB || self.am > 0 { u = f(u); } } (t, u) };
        let hash = |c: &mut Cx, t: &Kv, u: &Kv, r: &Row, sel: Option<(&Dv, &Kv, &Kv)>| { let key = [In::New(r.x[0]), In::New(r.x[1]), match self.am { 0 => In::New(r.x[2]), 1 => In::Wire(u), _ => In::New(r.x[2].rotate_left(56) ^ u.v()) }, In::Wire(if self.am > 0 { &ak[2] } else { u })];
            let o = match sel { Some((y, b0, b1)) if on("cl.link") => c.node4(t, key, &[y[0].clone(), y[1].clone()], b0, b1, &r.b), _ => { let mut k = key.into_iter(); c.h(t, &std::array::from_fn(|a| k.next().unwrap_or_else(|| In::New(r.b[a - 4])))) } }; if self.am == 2 { let e = andc(c, &o.0[2], mask(56)); chk(c, "cl.pin", |c| c.eqk(&e, u)); } o };
        let (t0, u0) = adr(c, a, true); let mut wm = z.clone(); if self.hid { for b in 0..2 * WM { wm.acc_bit(&pb[28 + b], 1 << (TB + b)); } let w = c.word(wm.v()); c.eqk(&w, &wm); wm = w; } let mut y: Option<Dv> = None;
        for j in (0..=self.lb).rev() { let mut v = z.clone(); for i in 0..j.min(if self.hid { WM } else { self.w }) { for b in 0..2 { v.acc_bit(&db[a + 2 * (j - i - 1) + b], 1 << (TB + 2 * i + b)); } } if self.hid && j > 1 { v = and(c, &v, &wm); }
            let t = c.ck(tw0(d, j)).xor(&t0).xor(&v); y = Some(hash(c, &t, &u0, row(self.start(d) + j), y.as_ref().map(|y| (y, &db[a + 2 * j], &db[a + 2 * j + 1]))).1); }
        let mut y = y.unwrap();
        for k in (0..d).rev() { let (g, st, ao) = (&self.seg[k], self.start(k), self.ao(k)); let ny = g.ny(); let mut bs: Vec<Kv> = db[ao..ao + g.pure].to_vec();
            for w in 0..(ny + 63) / 64 { let u = (ny - 64 * w).min(64); let x = if u == 64 { y[w].clone() } else { andc(c, &y[w], mask(u)) }; bs.extend(q.bits(c, &x, u)); }
            if g.g > 0 { let e = andc(c, &y[3], mask(g.g)); chk(c, "cl.grind", |c| c.eqk(&e, &z)); }
            if g.flex > 0 { let mut mk = z.clone(); for t in 0..g.flex { mk.acc_bit(&pb[g.pure + t + 16 * (k > 0) as usize], 1 << t); bs[g.pure + t] = bs[g.pure + t].xor(&db[ao + g.pure + t]); } let e = and(c, &y[0], &mk); chk(c, "cl.flex", |c| c.eqk(&e, &z)); }
            let full = adr(c, self.ao(k + 1), true); let nl = g.layers(); let mut kids: Vec<Dv> = vec![]; let dig = |j: usize, i: usize| &bs[g.off(j) + i * g.lw(j)..][..g.lw(j)];
            let pw = |b: &[Kv], e: usize| { let mut v = z.clone(); for (t, x) in b.iter().enumerate() { v.acc_bit(x, 1 << (e * t)); } v };
            for j in (0..=nl).rev() { let b = g.b(j); let (t0, u) = if self.pre(k, j) == self.ao(k + 1) { full.clone() } else { adr(c, self.pre(k, j), false) }; let al: Vec<Kv> = (0..b).map(|i| if j > 0 { pw(dig(j, i), 1) } else { z.clone() }).collect(); let one = b == 1 && kids.len() == 1;
                let (iv, o): (Vec<_>, Vec<_>) = (0..b).map(|i| { let t = c.ck(tw0(k, j)).xor(&t0).xor(&al[i].scale(1 << TB)); hash(c, &t, &u, row(st + g.row(j) + i), one.then(|| (&kids[0], &dig(j + 1, 0)[0], &dig(j + 1, 0)[1]))) }).unzip();
                if j == nl && b > 1 { let mut p: Option<Kv> = None; for i in 0..b { for l in 0..i { let e = al[i].xor(&al[l]); p = Some(match p { None => e, Some(p) => q.mul(c, &p, &e) }); } } let p = p.unwrap(); let (w, o) = (c.word(kinv(p.v())), c.ck(1)); chk(c, "cl.distinct", |c| c.enforce(p.f(), w.f(), o.f())); }
                if j < nl && !one { let pws: Vec<Fv> = (0..b).map(|i| if b == 4 { let s = pw(dig(j, i), 2); let cu = q.mul(c, &s, &al[i]); Fv::pack(&[al[i].clone(), s, cu]) } else { al[i].f().clone() }).collect(); let da: Vec<Fv> = (1..b).map(|i| pws[i].add(&pws[0])).collect();
                    // xs[i][e]: row 0's block (i = 0) or its difference with row i; e = slots 0, 0+1, 0+2, all
                    let sl = |i: usize, s: usize| Fv::pack(&[iv[i][4 + 2 * s].clone(), iv[i][5 + 2 * s].clone(), z.clone()]); let fm = |i: usize| [sl(i, 0), sl(i, 0).add(&sl(i, 1)), sl(i, 0).add(&sl(i, 2)), sl(i, 0).add(&sl(i, 1)).add(&sl(i, 2)).add(&sl(i, 3))];
                    let xs: Vec<[Fv; 4]> = (0..b).map(|i| if i == 0 { fm(0) } else { let (p, r) = (fm(0), fm(i)); std::array::from_fn(|e| p[e].add(&r[e])) }).collect(); let pts: Vec<u64> = al.iter().map(|x| x.v()).collect();
                    for (i, kid) in kids.iter().enumerate() { let e = dig(j + 1, i); let be = pw(&e[2..], 1).xor(&c.ck(16)); let yk = Fv::pack(&[kid[0].clone(), kid[1].clone(), z.clone()]); let ch = if CHEAT.get().0 == st + g.row(j + 1) + i { CHEAT.get().1 } else { 0 };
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
            y = kids.pop().unwrap(); }
        q.flush(c); chk(c, "cl.root", |c| for i in 0..2 { c.eqk(&y[i], &ak[i]); }); } }
/// Products of words, three to a dot gate (one per coordinate of F).
pub struct Pk(pub Vec<[Kv; 3]>);
impl Pk { pub fn put(&mut self, c: &mut Cx, a: &Kv, b: &Kv, o: &Kv) { self.0.push([a.clone(), b.clone(), o.clone()]); if self.0.len() == 3 { self.flush(c) } }
    pub fn flush(&mut self, c: &mut Cx) { if self.0.is_empty() { return; } let at = |i: usize, x: &Kv| { let mut v = [Kv::default(), Kv::default(), Kv::default()]; v[i] = x.clone(); Fv::pack(&v) }; let v = std::mem::take(&mut self.0);
        let b: Vec<Fv> = v.iter().enumerate().map(|(i, x)| at(i, &x[1])).collect(); let o = v.iter().enumerate().fold(Fv::default(), |s, (i, x)| s.add(&at(i, &x[2]))); c.dot_eq(&v.iter().zip(&b).map(|(x, b)| (x[0].f(), b)).collect::<Vec<_>>(), &o) }
    pub fn mul(&mut self, c: &mut Cx, a: &Kv, b: &Kv) -> Kv { let o = c.word(kmul(a.v(), b.v())); self.put(c, a, b, &o); o }
    pub fn bits(&mut self, c: &mut Cx, w: &Kv, n: usize) -> Vec<Kv> { let mut s = Kv::default(); let b = (0..n).map(|i| { let b = c.word(w.v() >> i & 1); self.put(c, &b, &b, &b); s.acc_bit(&b, 1 << i); b }).collect(); c.eqk(&s, w); b } }
pub struct Dev { s: Set, kx: Dg, kr: Dg, pid: u128, enc: Vec<Vec<Vec<u64>>>, pub want: [bool; 4] }
impl Dev { pub fn new(sk: &Dg, s: Set) -> Dev { let a = xof(12 << 54 | 80, sk, &[s.word(), s.rows() as u64, 0, 0, 0, 0, 0, 0]); let kr: Dg = a[4..].try_into().unwrap();
        let p = xof(12 << 54 | 81, &kr, &PB); let pid = p[0] as u128 | ((s.word() | p[1] & mask(s.nb())) as u128) << 64; Dev { s, kx: a[..4].try_into().unwrap(), kr, pid, enc: (0..5).map(|b| (0..16).map(|v| lag(&(16..16 + b).collect::<Vec<_>>(), v)).collect()).collect(), want: [true; 4] } }
    fn sec(&self, k: usize, idx: u128, n: &mut (u64, Blk)) -> [u64; 3] { let e = 3 + (self.s.am == 1) as u64; if n.0 % e == 0 { n.1 = xof(10 << 54 | (k as u64) << 40 | n.0 / e, &self.kx, &[idx as u64, (idx >> 64) as u64, PB[2], PB[3], PB[4], PB[5], PB[6], PB[7]]); } let q = (n.0 % e) as usize; n.0 += 1; [n.1[2 * q], n.1[2 * q + 1], n.1[6] >> (8 * q) & 255 | ((CHEAT.get().1 == 4) as u64) << 30] }
    /// one instance; returns its part of the block of row h / 2
    fn inst(&self, k: usize, idx: u128, mut path: Option<(&Vec<Vec<u64>>, &mut [Row])>) -> Blk { let g = &self.s.seg[k]; let (mut up, mut n) = (vec![PB; 1], (0, [0; 8])); let ix = (idx >> self.s.ao(k)) as u64; let idx = idx & m128(self.s.ao(k + 1));
        for j in (g.h / 2 + 1..=g.layers()).rev() { let fx = if j <= g.n1 { mask(g.h.max(g.pure).saturating_sub(2 * j - 2)) & 3 } else { 0 }; let mut l = vec![[0; 8]; g.b(j - 1)];
            for v in 0..1u64 << g.lw(j) { if fx > 0 && v & fx != (ix & mask(g.h)) >> (2 * j - 2) & fx { continue; } let r = Row { x: if fx == 3 { [0; 3] } else { self.sec(k, idx, &mut n) }, b: comb(&self.enc[up.len()][v as usize], &up) };
                if let Some((d, rows)) = &mut path { for (i, x) in d[j - 1].iter().enumerate() { if *x == v { rows[g.row(j) + i] = r; } } } let o = self.s.out(self.pid, k, j, idx, v, &r); l[v as usize / 4][2 * (v as usize % 4)..][..2].copy_from_slice(&o[..2]); }
            up = l; } up[0] }
    fn tree(&self, k: usize, idx: u128, mut path: Option<(&Vec<Vec<u64>>, &mut [Row])>) -> Vec<Blk> { let (o, h) = (self.s.ao(k), self.s.seg[k].h); let mut l = vec![[0; 8]; 1 << (h & !1)];
        for v in 0..1usize << h { let ix = idx & m128(o) | (v as u128) << o; let b = self.inst(k, ix, if ix == idx & m128(self.s.ao(k + 1)) { path.take() } else { None }); for a in 0..8 { l[v & mask(h & !1) as usize][a] ^= b[a]; } } l }
    fn top(s: &Set, pid: u128, k: usize, idx: u128, mut l: Vec<Blk>, rows: &mut [Row]) { let o = s.ao(k);
        for j in (0..=s.seg[k].h / 2).rev() { rows[j] = Row { x: [0; 3], b: l[(idx >> o) as usize & (l.len() - 1)] }; if j > 0 { let n = l.len() / 4; let mut p = vec![[0; 8]; n];
            for (v, b) in l.iter().enumerate() { let y = s.out(pid, k, j, idx & m128(o) | (v as u128) << o, (v / n) as u64, &Row { x: [0; 3], b: *b }); p[v % n][2 * (v / n)..][..2].copy_from_slice(&y[..2]); } l = p; } } }
    fn gen(&self) -> (Desc, Vec<Blk>) { let l = self.tree(0, 0, None); let mut r = vec![Row::default(); 9]; Dev::top(&self.s, self.pid, 0, 0, l.clone(), &mut r); let y = self.s.out(self.pid, 0, 0, 0, 0, &r[0]); ([y[0], y[1], self.pid as u64, (self.pid >> 64) as u64], l) }
    fn sign(&self, ak: &Desc, m: &Dg) -> Sig { let s = &self.s; let d = s.d(); let mut r = walk::hash::h3(12 << 54 | 82, &self.kr, ak, m); r[3] &= !0 << 32;
        let dg = loop { let x = digest(&r, ak, m); if x[3] & !mask(64 - s.g0) == 0 { break x; } r[3] += 1; }; let idx = s.idx(&dg); let mut rows = vec![Row::default(); s.rows()]; let (mut up, mut n): (Vec<[u64; 2]>, _) = (vec![], (0, [0; 8]));
        for i in (0..=s.lb).rev() { let want = s.window(&dg, i); up = (0..1usize << (2 * i.min(s.w))).map(|v| { let r = Row { x: if i > 0 { self.sec(d, idx, &mut n) } else { [0; 3] }, b: std::array::from_fn(|a| if up.is_empty() { PB[a] } else { up[(v << 2 | a / 2) & (up.len() - 1)][a % 2] }) };
            if want == v as u64 { rows[s.start(d) + i] = r; } let o = s.out(self.pid, d, i, idx, v as u64, &r); [o[0], o[1]] }).collect(); }
        for k in (0..d).rev() { let w = if k == d - 1 { self.want } else { [true; 4] }; let dd = loop { let r = &mut rows[s.start(k + 1)]; let y = s.out(self.pid, k + 1, 0, idx, 0, r);
                if (y[3] & mask(s.seg[k].g) == 0) == w[0] { let mut y2 = y; if !w[1] { y2[0] &= !mask(s.seg[k].h - s.seg[k].pure); } let (x, f) = (s.seg[k].digits((idx >> s.ao(k)) as u64, &y2).0, s.seg[k].digits(0, &y).1); if f == w { break x; } } r.x[0] += 1; };
            let seg = &mut rows[s.start(k)..]; if k == 0 { self.inst(0, idx, Some((&dd, seg))); } else { let l = self.tree(k, idx, Some((&dd, &mut *seg))); Dev::top(s, self.pid, k, idx, l, seg); } }
        Sig { r, rows } } }
pub struct Cl { pub dev: Dev, pub ak: Desc, cache: Vec<Blk>, pub policy: Policy, n: Mutex<Hashes> }
impl Cl { pub fn new(sk: Dg, s: Set) -> Cl { let dev = Dev::new(&sk, s); let ((ak, cache), g) = counted(|| dev.gen()); Cl { dev, ak, cache, policy: Policy::new(vec![Leaf::always(ak)], sk), n: Mutex::new(Hashes { gen: vec![g], sign: vec![] }) } }
    pub fn raw(&self, m: &Dg) -> Sig { let (mut s, n) = counted(|| self.dev.sign(&self.ak, m)); self.n.lock().unwrap().sign = vec![n]; let i = self.dev.s.idx(&digest(&s.r, &self.ak, m)); Dev::top(&self.dev.s, pid(&self.ak), 0, i, self.cache.clone(), &mut s.rows); s } }
impl Signer for Cl { fn pol(&self) -> Dg { self.policy.root() } fn hashes(&self) -> Hashes { self.n.lock().unwrap().clone() } fn sign(&self, m: &Dg) -> AuthWit { let s = self.raw(m); AuthWit::direct(&self.policy, 0, [s.clone(), s]) } }
#[cfg(test)] mod t { use super::*;
    fn inl(s: &Set, ak: &Desc, m: &Dg, g: &Sig) -> (bool, Count) { let mut c = Cx::native(); let (a, m) = (c.digest(ak), c.digest(m)); s.verify_in(&mut c, &a, &m, g); failed(); (c.ok, c.n) }
    /// forced proof: the prover runs on bad witnesses too, so only the verifier can reject
    fn real(s: &Set, ak: &Desc, m: &Dg, g: &Sig) -> bool { let sh = Shape::parse("10,50,1,1,8,0,256,6,10,57,10,4,10,32,10"); let f = |c: &mut Cx, g: &Sig| { let (a, x) = (c.digest(ak), c.digest(m)); s.verify_in(c, &a, &x, g); let d = c.hw(11 << 54, &[a, x].concat()); for i in 0..4 { c.public(1 + i, &d[i]); } };
        let mut c = Cx::new(Mode::Setup, &sh); f(&mut c, &Sig { r: Z, rows: vec![] }); let ci = c.finish().1.unwrap(); let mut x = [0; 8];
        let p = (0..9).find_map(|i| { let mut c = Cx::new(Mode::Witness, &sh); f(&mut c, g); let w = c.finish().0; x = w.x; prover::prove::prove_dbg(&ci, &ci.vk, w, &[i, 9, 9, 9], false, &mut Default::default()) }).expect("no proof"); failed();
        let ok = prover::verify::verify(&ci, &x, &p).0; assert_eq!(ok, inl(s, ak, m, g).0); ok }
    #[test] fn honest_and_flips() { for n in ["4,11,0,0,4,75,8,0/2,10,5,5,5,5,5,5,5,5,5,5", "4,10,0,0,4,66,10,0/2,10,6,6,6,6,6,6,5,5,5"] {
        let s = Set::parse(n); let k = Cl::new([3; 4], s.clone()); let mut v: Vec<u64> = (0..40).map(|i| { let g = k.raw(&[i; 4]); assert!(s.verify(&k.ak, &[i; 4], &g) && inl(&s, &k.ak, &[i; 4], &g).0 && !s.verify(&k.ak, &[i + 1; 4], &g) && !inl(&s, &k.ak, &[i + 1; 4], &g).0); k.hashes().sign[0] }).collect(); v.sort();
        let (g, mut r) = (k.raw(&Z), Rng::new(1)); for _ in 0..300 { let (mut f, mut a) = (g.clone(), k.ak); let (j, w, b) = (r.below(s.rows() as u64) as usize, r.below(19) as usize, 1 << r.below(64)); if w < 3 { f.rows[j].x[if s.am == 1 { w & 1 } else { w }] ^= b } else if w < 11 { f.rows[j].b[w - 3] ^= b } else if w < 15 { a[w - 11] ^= b } else { f.r[w - 15] ^= b } assert!(!s.verify(&a, &Z, &f) && !inl(&s, &a, &Z, &f).0); }
        assert!(real(&s, &k.ak, &Z, &g)); println!("{n} g {:?} bits {:.1} gen {} sign mean {} max {} {:?}", (s.seg[0].g, s.seg[1].g), s.seg[1].bits(), k.hashes().gen[0], v.iter().sum::<u64>() / 40, v[39], inl(&s, &k.ak, &Z, &g).1); } }
    #[test] fn pin() { let s = Set::parse("4,3,3,4,2,70,2,0/2"); CHEAT.set((!0, 4)); let mut k = Cl::new([4; 4], s.clone()); let g = k.raw(&Z); assert!(!real(&s, &k.ak, &Z, &g) && without(&["cl.pin"], || real(&s, &k.ak, &Z, &g))); CHEAT.set((!0, 0));
        k = Cl::new([4; 4], s.clone()); for (nm, w, b) in [("cl.set", 3, 50), ("cl.root", 0, 1)] { k.ak[w] ^= 1 << b; let g = k.raw(&Z); assert!(!real(&s, &k.ak, &Z, &g) && without(&[nm], || real(&s, &k.ak, &Z, &g))); k.ak[w] ^= 1 << b; } }
    #[test] fn one_circuit_all_heights() { let c = Set::parse("4,3,4,4,2,80,2,1"); for n in ["4,3,1,1,1,80,0,1", "4,3,9,3,3,80,3,1", "4,3,6,7,4,80,5,1"] { let k = Cl::new([5; 4], Set::parse(n)); assert!(real(&c, &k.ak, &Z, &k.raw(&Z))); } }
    #[test] fn attacks() { for n in ["2,2,3,3,2,70,2,0", "4,2,3,3,2,70,2,0", "2,2,3,3,2,70,2,1", "4,2,3,5,2,70,2,1", "4,2,3,3,2,70,2,0/1", "4,2,3,4,2,70,2,0/2", "2,2,3,4,2,70,2,0/2"] { let s = Set::parse(n); let mut k = Cl::new([4; 4], s.clone()); let ak = k.ak; let four = n.starts_with('4');
        let only = |nm: &str, g: &Sig, m: &Dg| { assert!(!s.verify(&ak, m, g) && !real(&s, &ak, m, g), "{n} {nm} accepted"); let o = without(&[nm], || real(&s, &ak, m, g)); println!("{n} {nm}: rejected; accepted without the check: {o}"); o };
        if s.seg[1].g > 0 { k.dev.want = [false, true, true, true]; assert!(only("cl.grind", &k.raw(&Z), &Z)); } if s.hid { k.dev.want = [true, false, true, true]; only("cl.flex", &k.raw(&Z), &Z); }
        k.dev.want = [true, true, true, false]; assert!(only("cl.distinct", &k.raw(&Z), &Z)); k.dev.want = [true, true, false, true]; assert!(!only("cl.distinct", &k.raw(&Z), &Z)); k.dev.want = [true; 4];
        let last = s.start(2) - 1; let mut hit = 0; for i in 0..10 { let (m, mut g) = ([i; 4], k.raw(&[i; 4])); let h = g.clone(); g.rows[last].x[0] ^= 1; if i == 0 { assert!(only("cl.label", &g, &m)); let mut f = h.clone(); f.rows[last - 5].b[3] ^= 1; only("cl.half", &f, &m);
                CHEAT.set((last, 1)); if four { assert!(only("cl.lambda", &g, &m)); CHEAT.set((last, 2)); assert!(only("cl.mu", &g, &m)); } else { assert!(!real(&s, &ak, &m, &h)); } }
            CHEAT.set((last, 3)); hit += only("cl.half", &g, &m) as u32; CHEAT.set((!0, 0)); } assert!(hit > 0); } } }
