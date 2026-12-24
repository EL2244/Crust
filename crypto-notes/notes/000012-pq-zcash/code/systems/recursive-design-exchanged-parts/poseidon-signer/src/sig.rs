//! KeyGen, Sign, Verify; the naive proof (Nv) and its short form.
use crate::*;
#[derive(Clone)] pub struct Op { pub j: usize, pub at: usize, pub tape: Dg, pub val: Vec<F>, pub path: Vec<Dg> }
#[derive(Clone)] pub struct Nv { pub ivy: Vec<F>, pub salt: Dg, pub root: Dg, /** coefficient-major */ pub r: Vec<EF>, pub q: Vec<EF>, pub v: [Vec<EF>; 2], pub vb: [Vec<EF>; 2], pub ctr: F, pub op: Vec<Op> }
/// tests: a cheat by name; fixed challenges (then no tree is built)
#[derive(Clone, Default)] pub struct Hook { pub cheat: &'static str, pub fix: Option<Dg> }
pub struct Prg(blake3::OutputReader);
impl Prg { pub fn new(seed: &[u8; 32], w: &[u32]) -> Self { let mut h = blake3::Hasher::new_keyed(seed); for x in w { h.update(&x.to_le_bytes()); } Prg(h.finalize_xof()) }
  fn u(&mut self) -> u32 { let mut b = [0; 4]; self.0.fill(&mut b); u32::from_le_bytes(b) }
  /// 9 x 30 bits from block t
  pub fn tape(&mut self, t: usize) -> Dg { self.0.set_position(64 * t as u64); core::array::from_fn(|_| f(self.u() & 0x3fffffff)) }
  /// n uniform elements from block t on
  pub fn els(&mut self, t: usize, n: usize) -> Vec<F> { self.0.set_position(64 * t as u64); (0..n).map(|_| loop { let x = self.u() & 0x7fffffff; if x < F::ORDER_U32 { break f(x) } }).collect() } }
pub fn ten(d: &[F]) -> Vec<F> { let mut v = d.to_vec(); v.resize(10, F::ZERO); v }
/// BLAKE3 of a code image; build(): of the running program
pub fn image(b: &[u8]) -> [u32; 8] { let h = blake3::hash(b); core::array::from_fn(|i| u32::from_le_bytes(h.as_bytes()[4 * i..4 * i + 4].try_into().unwrap())) }
pub fn build() -> [u32; 8] { static B: std::sync::OnceLock<[u32; 8]> = std::sync::OnceLock::new(); *B.get_or_init(|| image(&std::fs::read("/proc/self/exe").unwrap())) }
fn pmul(a: &[EF], b: &[EF]) -> Vec<EF> { let mut o = vec![EF::ZERO; a.len() + b.len() - 1]; for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { o[i + j] += *x * *y } } o }
pub fn interp(x: &[F], y: &[EF]) -> Vec<EF> { let mut c = y.to_vec(); for k in 1..x.len() { for i in (k..x.len()).rev() { c[i] = (c[i] - c[i - 1]) * (x[i] - x[i - k]).inverse() } }
  let mut p: Vec<EF> = vec![]; for i in (0..x.len()).rev() { p.insert(0, c[i]); for t in 0..p.len() - 1 { let u = p[t + 1] * x[i]; p[t] -= u } } p }
fn ints(y: &[EF]) -> Vec<EF> { let nw = newton(y.len()); let mut p: Vec<EF> = vec![]; for i in (0..y.len()).rev() { p.insert(0, nw[i].iter().zip(y).map(|(c, v)| *v * *c).sum()); for t in 0..p.len() - 1 { let u = p[t + 1] * f(i as u32); p[t] -= u } } p }
fn ev(p: &[EF], x: F) -> EF { p.iter().rev().fold(EF::ZERO, |a, c| a * x + *c) }
/// tests: the root of a line, or of a cubic that has just one
fn root(c: &[EF]) -> Option<EF> { if c[3].is_zero() { return Some(-c[0] / c[1]) } let rem = |mut a: Vec<EF>, m: &[EF]| { while a.len() >= m.len() { let (k, o) = (a.pop().unwrap() / m[m.len() - 1], a.len() + 1 - m.len()); for i in 0..m.len() - 1 { a[o + i] -= k * m[i] } } a };
  let mut y = vec![EF::ZERO, EF::ONE]; for _ in 0..D { let mut u = vec![EF::ONE]; for b in (0..31).rev() { u = rem(pmul(&u, &u), c); if F::ORDER_U32 >> b & 1 == 1 { u = rem(pmul(&u, &y), c) } } y = u } y[1] -= EF::ONE;
  if y[2].is_zero() { return None } let r = rem(c.to_vec(), &y); let t = -r[0] / r[1]; Nat.horner(c, t).is_zero().then_some(t) }
impl Set {
  /// seed: the caller's subkey for one account
  pub fn secret(&self, seed: &[u8; 32]) -> (Vec<F>, Vec<F>) { let x = Prg::new(seed, &[0x67697300, self.id()]).els(0, 16); let (y, w) = owf(x.clone().try_into().unwrap()); ([&x[..8], &y[..8]].concat(), w) }
  /// a 32-byte word: 8 x 29 + 24 low bits of the digest
  pub fn keyw(&self, ivy: &[F]) -> Vec<F> { ten(&sp(self.tag(0), &[ivy])[..9].iter().enumerate().map(|(i, x)| f(x.value() & (1 << if i < 8 { 29 } else { 24 }) - 1)).collect::<Vec<_>>()) }
  pub fn key(&self, seed: &[u8; 32]) -> Vec<F> { self.keyw(&self.secret(seed).0) }
  /// the LVCS encoding of a row and its mask
  pub fn enc(&self, v: &[EF], vb: &[EF]) -> Vec<EF> { let mut v = v.to_vec(); v.resize(self.n(), EF::ZERO); if self.pr { ints(&[&v, vb].concat()) } else { [vb, &v].concat() } }
  fn mix(&self, ga: &[EF], x: &[F]) -> Vec<EF> { let u: Vec<EF> = if self.pr { x[..self.nr()].iter().map(|y| (*y).into()).collect() } else { [words(&x[..self.s]), words(&x[self.s..self.nr()])].concat() };
    words(&x[self.nr()..]).into_iter().zip(ga.chunks(self.ng())).map(|(m, g)| Nat.dot(g, &u, Some(m))).collect() }
  fn maps(&self, l1: &[EF], pe: &[EF], x: &[F]) -> [EF; 2] { let w = words(&x[self.s..self.nr()]); [(0..self.s).map(|k| l1[k] * x[k]).sum::<EF>() + l1[self.s] * w[0], Nat.dot(pe, &w[1..], None)] }
  fn leaf(&self, mut s: [F; W], o: &Op) -> Dg { absorb(&mut s, &[&o.tape[..], &[f(o.j as u32)], &o.val].concat()); dg(&s) }
  fn h1(&self, k: &[F], m: &[F], n: &Nv) -> Dg { dg(&sp(self.tag(2), &[&[k, m, &n.salt[..]].concat(), &n.root])) }
  fn h4(&self, h3: &Dg, n: &Nv) -> Dg { dg(&sp(self.tag(5), &[h3, &flat(&[&n.v[0][..], &n.v[1], &n.vb[0], &n.vb[1]].concat())])) }
  /// indices; every element under 2^30; all distinct
  pub fn idx(&self, h4: &Dg, ctr: F) -> (Vec<usize>, Vec<bool>, bool) { let o = sp(self.tag(9), &[&[&h4[..], &[ctr]].concat()]).map(|x| x.value() as usize); let c = self.per();
    let i: Vec<usize> = (0..self.l).map(|t| o[t / c] >> (t % c * self.h) & (1 << self.h) - 1).collect(); let d = (0..self.l).all(|a| !i[..a].contains(&i[a])); (i, o[..self.ne()].iter().map(|x| x >> 30 == 0).collect(), d) }
  pub fn prg(&self, seed: &[u8; 32], build: &[u32; 8], k: &[F], m: &[F], rnd: &[u32; 8]) -> Prg { Prg::new(seed, &[&[0x67697301, self.id()][..], build, &k.iter().chain(m).map(|x| x.value()).collect::<Vec<_>>(), rnd].concat()) }
  /// coins from seed, set, build, key, message (and optional fresh randomness)
  pub fn sign(&self, seed: &[u8; 32], m: &[F], rnd: &[u32; 8]) -> Vec<u8> { self.sign_as(seed, &build(), m, rnd) }
  /// tests only: the bytes that another image must give
  pub fn sign_as(&self, seed: &[u8; 32], build: &[u32; 8], m: &[F], rnd: &[u32; 8]) -> Vec<u8> { assert!(m.len() == 10 && m[9].is_zero()); let (ivy, w) = self.secret(seed); let k = self.keyw(&ivy); let mut g = self.prg(seed, build, &k, m, rnd); let c = g.els((1 << self.h) + 1, self.coins());
    self.short(&k, m, &self.prove(&ivy, &w, &k, m, &c, &mut g, &Hook::default())) }
  pub fn prove(&self, ivy: &[F], wit: &[F], k: &[F], m: &[F], coins: &[F], g: &mut Prg, hk: &Hook) -> Nv { let (s, n, l, mu, nu, dq, nr, z) = (self.s, self.n(), self.l, self.mu(), self.nu(), self.dq(), self.nr(), EF::ZERO); let ch = |x: &str| hk.cheat == x;
    let mut at = 0; let mut take = |c: usize| { at += c; &coins[at - c..at] }; let (a, mut mq, rr) = (words(take(n * D)), [vec![z], words(take(dq * D))].concat(), words(take((nu - 1) * D)));
    let sm = sums(self); let tot = |q: &[EF]| q.iter().zip(&sm).map(|(x, c)| *x * *c).sum::<EF>() * sm[0].inverse(); mq[0] = -tot(&mq);
    let w = |i: usize, c: usize| { let x = wit.get((i >> self.pr as usize) * s + c).copied().unwrap_or(F::ZERO); if self.pr && i & 1 == 1 { x.cube() } else { x } };
    // columns of the LVCS matrix, then the l mask columns
    let mut col: Vec<Vec<F>> = (0..n).map(|c| { let o = if c + 1 == nu { self.dl() } else { 0 }; let mut u = vec![z; mu + 1];
      if c < nu { for t in o..mu + (c + 1 == nu) as usize { u[t] = mq[c * mu + t - o] } if c + 1 < nu { u[mu] = rr[c] } if c > 0 { u[o] -= rr[c - 1] } } (0..s).map(|t| w(c, t)).chain(flat(&[a[c]])).chain(flat(&u)).collect() }).collect();
    col.extend(take(nr * l).chunks(nr).map(|x| x.to_vec())); let cw: Vec<Vec<EF>> = col.iter().map(|c| words(c)).collect();
    let ps: Vec<Vec<EF>> = (0..cw[0].len()).map(|u| { let y: Vec<EF> = cw.iter().map(|c| c[u]).collect(); self.enc(&y[..n], &y[n..]) }).collect();
    let cf: Vec<Vec<F>> = take(self.ek * D * self.d1()).chunks(self.ek * D).enumerate().map(|(t, x)| [&flat(&ps.iter().map(|p| p[t]).collect::<Vec<_>>())[..nr], x].concat()).collect();
    let mut o = Nv { ivy: ivy.to_vec(), salt: g.tape(0), root: [F::ZERO; 9], r: vec![], q: vec![], v: [vec![], vec![]], vb: [vec![], vec![]], ctr: F::ZERO, op: vec![] };
    let mut open = |p: usize| { let (x, mut v) = (self.pt(p), vec![F::ZERO; self.nv()]); for c in cf.iter().rev() { v.iter_mut().zip(c).for_each(|(a, b)| *a = *a * x + *b) } Op { j: p ^ ch("pos") as usize, at: p, tape: g.tape(p + 1), val: v, path: vec![] } };
    let mut tree: Vec<Vec<Dg>> = vec![]; if hk.fix.is_none() { let s0 = sp(self.tag(1), &[&o.salt]); tree.push((0..1 << self.h).map(|p| self.leaf(s0, &open(p))).collect()); for i in 0..self.h { tree.push(tree[i].chunks(2).map(|x| node(&x[0], &x[1])).collect()) } o.root = tree[self.h][0] }
    let fx = |h: Dg| hk.fix.unwrap_or(h); let h1 = fx(self.h1(k, m, &o)); let ga = xof(self.tag(6), &h1, self.ek * self.ng()); o.r = cf.iter().flat_map(|c| self.mix(&ga, c)).collect(); if ch("decs") { o.r[self.ek * l] += EF::ONE }
    let h2 = fx(dg(&sp(self.tag(3), &[&h1, &flat(&o.r)]))); let gm = xof(self.tag(7), &h2, 1)[0]; let iw: Vec<EF> = ivy.iter().map(|x| (*x).into()).collect(); let (mut ca, mut cb, cg, t) = adjoint(&mut Nat, self, gm, &iw); ca.resize(self.n1() * s, z); cb.resize(ca.len(), z);
    o.q = mq; o.q[0] += t * sm[0].inverse(); let pp = |i: usize| ints(&(0..s).map(|t| w(i, t).into()).chain([a[i]]).collect::<Vec<EF>>());
    for i in 0..self.n1() { let (x, th) = (pp(i << self.pr as usize), |c: &[EF]| ints(&c[i * s..i * s + s])); let x3 = pmul(&pmul(&x, &x), &x); let mut add = |u: &[EF], v: &[EF], c: F| for (t, y) in pmul(u, v).into_iter().enumerate() { o.q[t] += y * c };
      add(&th(&ca), &x, F::ONE); if self.pr { let y = pp(2 * i + 1); add(&th(&cg), &y, F::ONE); add(&th(&cg), &x3, F::NEG_ONE); add(&th(&cb), &y, F::NEG_ONE) } else { add(&th(&cb), &x3, F::NEG_ONE) } }
    let lie = if ["piop", "lm", "lw", "path", "index"].contains(&hk.cheat) { -tot(&o.q) } else { z }; o.q[0] += lie;
    let h3 = fx(dg(&sp(self.tag(4), &[&h2, &flat(&o.q)]))); let e = xof(self.tag(8), &h3, 1)[0]; assert!(co(&e)[1..].iter().any(|x| !x.is_zero())); let (l1, pe) = (lag(&mut Nat, s + 1, e), e.powers(mu + 1));
    for (c, x) in col.iter().enumerate() { let u = self.maps(&l1, &pe, x); for i in 0..2 { if c >= n { o.vb[i].push(u[i]) } else if i == 0 || c < nu { o.v[i].push(u[i]) } } }
    if !ch("piop") && !ch("lw") { o.v[1][0] += lie }
    if ch("lw") { let (i, t) = (1..n).find_map(|i| { let mut v = o.v.clone(); root(&ints(&[0, 1, 2, 3].map(|t| { v[0][i] = f(t).into(); piop(&mut Nat, self, gm, e, &iw, &v).0 - Nat.horner(&o.q, e) }))).map(|t| (i, t)) }).unwrap(); o.v[0][i] = t }
    if ch("index") { let un = |i: usize| (0..l).map(|t| EF::from_bool(t == i)).collect::<Vec<_>>(); let b: Vec<_> = (0..l).map(|i| self.enc(&[], &un(i))).collect(); let d = self.enc(&[lie], &un(l));
      for (i, r) in inverse(&(0..l).map(|j| b.iter().map(|p| co(&ev(p, self.pt(j)))[0]).collect()).collect::<Vec<_>>()).iter().enumerate() { o.vb[1][i] -= (0..l).map(|j| ev(&d, self.pt(j)) * r[j]).sum::<EF>() } }
    let h4 = fx(self.h4(&h3, &o)); let mut ix = loop { let (i, a, d) = self.idx(&h4, o.ctr); if a[..a.len() - 1].iter().all(|x| *x) && a[a.len() - 1] != ch("grind") && d != ch("distinct") { break i } o.ctr += F::ONE }; if ch("index") { ix = (0..l).collect() }
    for j in ix { let mut x = open(j ^ ch("pos") as usize); x.path = tree.iter().take(self.h).enumerate().map(|(i, t)| t[x.at >> i ^ 1]).collect();
      if ch("path") { let (d, old) = (ev(&self.enc(&[lie], &vec![z; l]), self.pt(j)), self.mix(&ga, &x.val)); for t in 0..D { x.val[s + D + t] += co(&d)[t] } for (t, (a, b)) in flat(&old).into_iter().zip(flat(&self.mix(&ga, &x.val))).enumerate() { x.val[nr + t] += a - b } } o.op.push(x) } o }
  /// the naive verifier: names of failed checks, and h3
  pub fn check(&self, k: &[F], m: &[F], o: &Nv) -> (Vec<&'static str>, Dg) { let mut bad = vec![]; let mut t = |n, ok: bool| if !ok && !bad.contains(&n) { bad.push(n) };
    assert!(k.len() == 10 && m.len() == 10 && o.ivy.len() == 16 && o.r.len() == self.ek * self.d1() && o.q.len() == self.dq() + 1 && [o.v[0].len(), o.v[1].len(), o.vb[0].len(), o.vb[1].len(), o.op.len()] == [self.n(), self.nu(), self.l, self.l, self.l]);
    t("key", self.keyw(&o.ivy) == k); t("tenth", m[9].is_zero()); let h1 = self.h1(k, m, o); let h2 = dg(&sp(self.tag(3), &[&h1, &flat(&o.r)])); let h3 = dg(&sp(self.tag(4), &[&h2, &flat(&o.q)])); let (ga, gm, e) = (xof(self.tag(6), &h1, self.ek * self.ng()), xof(self.tag(7), &h2, 1)[0], xof(self.tag(8), &h3, 1)[0]);
    t("out", co(&e)[1..].iter().any(|x| !x.is_zero())); t("sum", o.q.iter().zip(sums(self)).map(|(x, c)| *x * c).sum::<EF>().is_zero());
    let (rhs, l1, pe) = piop(&mut Nat, self, gm, e, &o.ivy.iter().map(|x| (*x).into()).collect::<Vec<EF>>(), &o.v); t("piop", Nat.horner(&o.q, e) == rhs);
    let (ix, gr, _) = self.idx(&self.h4(&h3, o), o.ctr); t("grind", gr.iter().all(|x| *x)); t("distinct", (0..self.l).all(|a| o.op[..a].iter().all(|x| x.at != o.op[a].at))); let (s0, qs) = (sp(self.tag(1), &[&o.salt]), [0, 1].map(|i| self.enc(&o.v[i], &o.vb[i])));
    for (x, j) in o.op.iter().zip(ix) { assert!(x.val.len() == self.nv() && x.path.len() == self.h && x.at >> self.h == 0); t("index", x.j == j); t("pos", x.j == x.at); let (p, u) = (self.pt(x.at), self.maps(&l1, &pe, &x.val));
      t("path", x.path.iter().enumerate().fold(self.leaf(s0, x), |c, (i, y)| if x.at >> i & 1 == 1 { node(y, &c) } else { node(&c, y) }) == o.root); t("lw", ev(&qs[0], p) == u[0]); t("lm", ev(&qs[1], p) == u[1]);
      for (g, y) in self.mix(&ga, &x.val).into_iter().enumerate() { t("decs", ev(&o.r.iter().skip(g).step_by(self.ek).copied().collect::<Vec<_>>(), p) == y) } } (bad, h3) }
  /// siblings that the short form carries, level by level
  fn need(&self, ix: &[usize]) -> Vec<(usize, usize)> { (0..self.h).flat_map(|z| { let s: std::collections::BTreeSet<usize> = ix.iter().map(|j| j >> z).collect(); s.iter().map(|j| (z, j ^ 1)).filter(|x| !s.contains(&x.1)).collect::<Vec<_>>() }).collect() }
  pub fn view(&self, o: &Nv) -> Vec<F> { let mut e = flat(&[&o.r[self.ek * self.l..], &o.q[1..], &o.v[0], &o.v[1], &o.vb[0], &o.vb[1]].concat()); for x in &o.op { e.extend(&x.val[..self.s]); e.extend(&x.val[self.s + 2 * D..]) } e }
  pub fn short(&self, k: &[F], m: &[F], o: &Nv) -> Vec<u8> { let h2 = dg(&sp(self.tag(3), &[&self.h1(k, m, o), &flat(&o.r)])); let mut e = [&o.ivy[..], &o.salt, &sp(self.tag(4), &[&h2, &flat(&o.q)])[..9], &[o.ctr], &self.view(o)].concat();
    for x in &o.op { e.extend(x.tape) } for (z, j) in self.need(&o.op.iter().map(|x| x.at).collect::<Vec<_>>()) { e.extend(o.op.iter().find(|x| x.at >> z == j ^ 1).unwrap().path[z]) }
    let (mut b, mut a, mut c) = (vec![], 0u64, 0); for x in e { a |= (x.value() as u64) << c; c += 31; while c >= 8 { b.push(a as u8); a >>= 8; c -= 8 } } if c > 0 { b.push(a as u8) } b }
  /// short form to naive form and the h3 it carries; None on a bad length, a value >= p, stray bits, e in F, or repeated indices
  pub fn expand(&self, k: &[F], m: &[F], b: &[u8]) -> Option<(Nv, Dg)> { let (mut e, mut a, mut c) = (vec![], 0u64, 0); for x in b { a |= (*x as u64) << c; c += 8; if c >= 31 { let y = a as u32 & 0x7fffffff; if y >= F::ORDER_U32 { return None } e.push(f(y)); a >>= 31; c -= 31 } } if a != 0 || c >= 8 { return None }
    let mut at = 0; let mut take = |c: usize| { at += c; e.get(at - c..at) }; let (s, l, ek, z) = (self.s, self.l, self.ek, EF::ZERO); let (ivy, salt, h3, ctr) = (take(16)?.to_vec(), dg(take(9)?), dg(take(9)?), take(1)?[0]);
    let (rh, q) = (words(take(ek * self.n() * D)?), [vec![z], words(take(self.dq() * D)?)].concat()); let (v, vb) = ([words(take(self.n() * D)?), words(take(self.nu() * D)?)], [words(take(l * D)?), words(take(l * D)?)]);
    let mut o = Nv { ivy, salt, root: salt, r: [vec![z; ek * l], rh].concat(), q, v, vb, ctr, op: vec![] }; let x = xof(self.tag(8), &h3, 1)[0]; let (ix, _, d) = self.idx(&self.h4(&h3, &o), ctr); if !d || co(&x)[1..].iter().all(|y| y.is_zero()) { return None }
    let (l1, pe, qs) = (lag(&mut Nat, s + 1, x), x.powers(self.mu() + 1), [0, 1].map(|i| self.enc(&o.v[i], &o.vb[i]))); let li = l1[s].inverse();
    for &j in &ix { let mut val = [take(s)?, &[F::ZERO; 2 * D], take(self.nv() - s - 2 * D)?].concat(); let u = self.maps(&l1, &pe, &val); val[s..s + 2 * D].copy_from_slice(&flat(&[(ev(&qs[0], self.pt(j)) - u[0]) * li, ev(&qs[1], self.pt(j)) - u[1]])); o.op.push(Op { j, at: j, tape: salt, val, path: vec![] }) }
    let (s0, mut t) = (sp(self.tag(1), &[&salt]), std::collections::BTreeMap::new()); for y in &mut o.op { y.tape = dg(take(9)?); t.insert((0, y.j), self.leaf(s0, y)); } for p in self.need(&ix) { t.insert(p, dg(take(9)?)); } if take(1).is_some() { return None }
    for i in 0..self.h { for y in &mut o.op { let p = y.j >> i; y.path.push(t[&(i, p ^ 1)]); if !t.contains_key(&(i + 1, p >> 1)) { t.insert((i + 1, p >> 1), node(&t[&(i, p & !1)], &t[&(i, p | 1)])); } } } o.root = t[&(self.h, 0)];
    let h1 = self.h1(k, m, &o); let ga = xof(self.tag(6), &h1, ek * self.ng()); let (xs, ys): (Vec<F>, Vec<Vec<EF>>) = o.op.iter().map(|y| (self.pt(y.j), self.mix(&ga, &y.val))).unzip();
    for g in 0..ek { let hi: Vec<EF> = o.r.iter().skip(g).step_by(ek).copied().collect(); for (t, c) in interp(&xs, &(0..l).map(|j| ys[j][g] - ev(&hi, xs[j])).collect::<Vec<_>>()).into_iter().enumerate() { o.r[t * ek + g] = c } }
    let gm = xof(self.tag(7), &dg(&sp(self.tag(3), &[&h1, &flat(&o.r)])), 1)[0]; o.q[0] = piop(&mut Nat, self, gm, x, &o.ivy.iter().map(|y| (*y).into()).collect::<Vec<EF>>(), &o.v).0 - Nat.horner(&o.q, x); Some((o, h3)) }
  pub fn verify(&self, k: &[F], m: &[F], b: &[u8]) -> bool { self.expand(k, m, b).is_some_and(|(o, h)| self.check(k, m, &o) == (vec![], h)) } }
