//! A signer after CAPSS (2025/061) and SmallWood (2025/1085) on Poseidon2. K is the extension field, of degree D.
pub mod base; pub mod sig;
pub use base::*;
pub type Dg = [F; 9];
pub const NS: usize = 148;
/// pr: paired columns, a value beside its cube (after 2025/1085; set P, the other is the compact set C), with its DECS challenge and LVCS encoding. s columns, l openings, eta = ek D, N = 2^h
#[derive(Clone, Copy, Debug)] pub struct Set { pub pr: bool, pub s: usize, pub l: usize, pub ek: usize, pub h: usize }
pub const C: Set = if D == 5 { Set { pr: false, s: 5, l: 26, ek: 3, h: 10 } } else { Set { pr: false, s: 6, l: 25, ek: 2, h: 10 } };
pub const P: Set = if D == 5 { Set { pr: true, s: 10, l: 26, ek: 3, h: 10 } } else { Set { pr: true, s: 12, l: 25, ek: 2, h: 10 } };
pub const SH: u32 = 1000003;
impl Set {
  pub fn n1(&self) -> usize { NS.div_ceil(self.s) } pub fn n(&self) -> usize { self.n1() << self.pr as usize } pub fn d1(&self) -> usize { self.n() + self.l }
  pub fn dq(&self) -> usize { 4 * self.s - self.pr as usize } pub fn mu(&self) -> usize { self.dq().div_ceil(self.n()) } pub fn nu(&self) -> usize { self.dq().div_ceil(self.mu()) } pub fn dl(&self) -> usize { self.mu() * self.nu() - self.dq() }
  /// committed rows: s base rows, then mu + 2 words; the leaf adds ek words of masks
  pub fn nr(&self) -> usize { self.s + (self.mu() + 2) * D } pub fn nv(&self) -> usize { self.nr() + self.ek * D }
  pub fn ng(&self) -> usize { if self.pr { self.nr() } else { self.s.div_ceil(D) + self.mu() + 2 } } pub fn per(&self) -> usize { 30 / self.h } pub fn ne(&self) -> usize { self.l.div_ceil(self.per()) }
  /// every parameter, packed injectively (23 bits); it enters the secret, the key word, the coins and every tag
  pub fn id(&self) -> u32 { [(D, 4), (self.pr as usize, 1), (self.s, 5), (self.l, 6), (self.ek, 3), (self.h, 4)].iter().fold(0, |a, &(x, n)| { assert!(x >> n == 0); a << n | x as u32 }) }
  /// tags: 0 key, 1 leaf, 2..5 h1..h4, 6..9 challenges
  pub fn tag(&self, u: u32) -> F { f((1 << 28) + 16 * self.id() + u) }
  pub fn fac(&self, i: usize) -> F { root2(i + 1) }
  pub fn pt(&self, j: usize) -> F { (0..self.h).filter(|i| j >> i & 1 == 1).fold(f(SH), |a, i| a * self.fac(i)) }
  pub fn coins(&self) -> usize { (self.n() + self.dq() + self.nu() - 1) * D + self.nr() * self.l + self.ek * D * self.d1() }
  /// log2 of the four round errors, a query each
  pub fn bits(&self) -> [f64; 4] { let (p, n, d) = ((F::ORDER_U32 as f64).log2(), (1u32 << self.h) as f64, self.d1() - 1); let k = p * D as f64;
    [(0..d + 2).map(|i| ((n - i as f64) / (i + 1) as f64).log2()).sum::<f64>() - k * self.ek as f64, ((NS + self.pr as usize * self.n1() * self.s) as f64).log2() - k, (self.dq() as f64).log2() - k,
     (0..self.l).map(|i| ((d - i) as f64 / n).log2()).sum::<f64>() + (30. - p) * self.ne() as f64] }
  pub fn sane(&self) { assert!(self.nu() <= self.n() && self.mu() <= self.s && self.dl() < self.mu() && self.ne() <= R && self.d1() < 1 << self.h && (0..self.d1()).all(|x| f(x as u32).pow(1 << self.h) != f(SH).pow(1 << self.h))) } }
thread_local! { pub static CALLS: std::cell::Cell<usize> = Default::default(); }
pub fn pm(s: &mut [F; W]) { p24().run(s); CALLS.set(CALLS.get() + 1) }
/// overwrite sponge, rate 15; every part is zero padded to whole blocks
pub fn absorb(s: &mut [F; W], e: &[F]) { for c in e.chunks(R) { s[..R].fill(F::ZERO); s[..c.len()].copy_from_slice(c); pm(s) } }
pub fn sp(tag: F, parts: &[&[F]]) -> [F; W] { let mut s = [F::ZERO; W]; s[R] = tag; for e in parts { absorb(&mut s, e) } s }
pub fn dg(s: &[F]) -> Dg { s[..9].try_into().unwrap() }
pub fn xof(tag: F, h: &Dg, n: usize) -> Vec<EF> { let (mut s, mut o) = (sp(tag, &[h]), vec![]); loop { o.extend(s[..R / D * D].chunks(D).map(word)); if o.len() >= n { o.truncate(n); return o } pm(&mut s) } }
pub fn node(l: &Dg, r: &Dg) -> Dg { let mut s = [F::ZERO; W]; s[..9].copy_from_slice(l); s[9..18].copy_from_slice(r); pm(&mut s); dg(&s) }
pub fn flat(w: &[EF]) -> Vec<F> { w.iter().flat_map(|x| co(x).to_vec()).collect() }
// ---- arithmetic behind a trait
pub trait Al { type T: Copy; fn li(&mut self, t: &[(F, Self::T)], k: F) -> Self::T; /** a (b + k) + c */ fn ma(&mut self, a: Self::T, b: Self::T, k: F, c: Option<Self::T>) -> Self::T;
  fn horner(&mut self, c: &[Self::T], x: Self::T) -> Self::T { c.iter().rev().copied().reduce(|a, y| self.ma(a, x, F::ZERO, Some(y))).unwrap() }
  fn dot(&mut self, a: &[Self::T], b: &[Self::T], mut c: Option<Self::T>) -> Self::T { for (x, y) in a.iter().zip(b) { c = Some(self.ma(*x, *y, F::ZERO, c)) } c.unwrap() } }
pub struct Nat;
impl Al for Nat { type T = EF; fn li(&mut self, t: &[(F, EF)], k: F) -> EF { t.iter().map(|x| x.1 * x.0).sum::<EF>() + k } fn ma(&mut self, a: EF, b: EF, k: F, c: Option<EF>) -> EF { a * (b + k) + c.unwrap_or(EF::ZERO) } }
fn mat(g: fn(&mut [F; 16])) -> Vec<[F; 16]> { (0..16).map(|j| { let mut x = [F::ZERO; 16]; x[j] = F::ONE; g(&mut x); x }).collect() } // columns
pub fn ext(x: &mut [F; 16]) { p16().ext(x) } pub fn int(x: &mut [F; 16]) { p16().int(x) }
pub fn rounds() -> Vec<Vec<F>> { p16().rc.clone() }
/// the width-16 permutation: its output and its S-box inputs, last round first
pub fn owf(mut x: [F; 16]) -> ([F; 16], Vec<F>) { let mut w = vec![]; ext(&mut x);
  for c in rounds() { let u: Vec<F> = c.iter().zip(&x).map(|(a, b)| *a + *b).collect(); for (a, b) in x.iter_mut().zip(&u) { *a = b.cube() } if c.len() > 1 { ext(&mut x) } else { int(&mut x) } w.push(u) } w.reverse(); (x, w.concat()) }
pub fn inverse(m: &[Vec<F>]) -> Vec<Vec<F>> { let n = m.len(); let mut a: Vec<Vec<F>> = (0..n).map(|i| m[i].iter().copied().chain((0..n).map(|j| F::from_bool(i == j))).collect()).collect();
  for c in 0..n { let p = (c..n).find(|&r| !a[r][c].is_zero()).unwrap(); a.swap(c, p); let v = a[c][c].inverse(); a[c].iter_mut().for_each(|x| *x *= v); let t = a[c].clone();
    for r in 0..n { if r != c { let k = a[r][c]; a[r].iter_mut().zip(&t).for_each(|(x, y)| *x -= k * *y) } } } a.into_iter().map(|r| r[n..].to_vec()).collect() }
/// The 148 linear constraints summed with g^1..g^148: sum a x - sum b y + t = 0; then (if pr) the weights of y = x^3.
pub fn adjoint<A: Al>(z: &mut A, st: &Set, g: A::T, ivy: &[A::T]) -> (Vec<A::T>, Vec<A::T>, Vec<A::T>, A::T) { let (me, mi, rc, o) = (mat(ext), mat(int), rounds(), F::ONE);
  let mut pw = vec![g]; for _ in 1..NS + st.pr as usize * st.n1() * st.s { let x = z.ma(*pw.last().unwrap(), g, F::ZERO, None); pw.push(x) }
  let zero = z.li(&[], F::ZERO); let mut la = pw[..8].to_vec(); la.resize(16, zero); let (mut a, mut b, mut k) = (vec![], vec![], vec![]);
  for (r, c) in rc.iter().rev().enumerate() {
    if c.len() > 1 { let s: Vec<_> = (0..4).map(|i| z.li(&[(o, la[i]), (o, la[4 + i]), (o, la[8 + i]), (o, la[12 + i])], F::ZERO)).collect(); let u: Vec<_> = (0..16).map(|i| z.li(&[(o, la[i]), (o, s[i % 4])], F::ZERO)).collect();
      la = (0..16).map(|j| z.li(&(0..4).map(|i| (me[j % 4][4 + i], u[j / 4 * 4 + i])).collect::<Vec<_>>(), F::ZERO)).collect() }
    else { let s = z.li(&la.iter().map(|x| (o, *x)).collect::<Vec<_>>(), F::ZERO); la = (0..16).map(|i| z.li(&[(mi[i][i] - o, la[i]), (o, s)], F::ZERO)).collect() }
    let iv = (r == rc.len() - 1).then(|| inverse(&me.iter().map(|x| x.to_vec()).collect::<Vec<_>>()));
    for i in 0..c.len() { b.push(la[i]); la[i] = match &iv { None => pw[8 + a.len()], Some(m) => z.li(&(0..8).map(|j| (m[i][j], pw[140 + j])).collect::<Vec<_>>(), F::ZERO) }; a.push(la[i]); k.push((-c[i], la[i])) } }
  let u = z.dot(&pw[140..148], &ivy[..8], None); k.push((-o, u)); let u = z.li(&k, F::ZERO); let t = z.dot(&pw[..8], &ivy[8..], Some(u)); (a, b, pw[NS..].to_vec(), t) }
/// Lagrange weights of the points 0..n at e
pub fn lag<A: Al>(z: &mut A, n: usize, e: A::T) -> Vec<A::T> { let one = z.li(&[], F::ONE); let (mut p, mut q) = (vec![one], vec![one]);
  for i in 0..n - 1 { let x = z.ma(p[i], e, -f(i as u32), None); p.push(x); let y = z.ma(q[i], e, -f((n - 1 - i) as u32), None); q.push(y) }
  (0..n).map(|k| { let c = (0..n).filter(|&i| i != k).map(|i| f(k as u32) - f(i as u32)).product::<F>().inverse(); let x = z.ma(p[k], q[n - 1 - k], F::ZERO, None); z.li(&[(c, x)], F::ZERO) }).collect() }
/// the right side of the PIOP equation at e, from the opened columns; also the weights of the two linear maps
pub fn piop<A: Al>(z: &mut A, st: &Set, g: A::T, e: A::T, ivy: &[A::T], v: &[Vec<A::T>; 2]) -> (A::T, Vec<A::T>, Vec<A::T>) { let (a, b, ga, t) = adjoint(z, st, g, ivy); let (l0, l1, s, o) = (lag(z, st.s, e), lag(z, st.s + 1, e), st.s, F::ONE);
  let mut pe = vec![z.li(&[], o), e]; for i in 1..st.mu() { let x = z.ma(pe[i], e, F::ZERO, None); pe.push(x) } let (mu, nu) = (st.mu(), st.nu());
  let mut m = v[1][..nu - 1].to_vec(); m[nu - 2] = z.ma(v[1][nu - 1], pe[mu - st.dl()], F::ZERO, Some(m[nu - 2])); let m = z.horner(&m, pe[mu]); let (mut up, mut dn) = (z.li(&[(o, m), (f(s as u32).inverse(), t)], F::ZERO), None);
  for i in 0..st.n1() { let r = i * s..NS.min(i * s + s); let (ae, be) = (z.dot(&a[r.clone()], &l0, None), z.dot(&b[r], &l0, None)); let x = v[0][i << st.pr as usize]; let x2 = z.ma(x, x, F::ZERO, None); let x3 = z.ma(x2, x, F::ZERO, None); up = z.ma(ae, x, F::ZERO, Some(up));
    if st.pr { let (y, ge) = (v[0][2 * i + 1], z.dot(&ga[i * s..i * s + s], &l0, None)); up = z.ma(ge, y, F::ZERO, Some(up)); dn = Some(z.dot(&[ge, be], &[x3, y], dn)) } else { dn = Some(z.ma(be, x3, F::ZERO, dn)) } }
  (z.li(&[(o, up), (-o, dn.unwrap())], F::ZERO), l1, pe) }
/// sum over the s columns of X^t
pub fn sums(st: &Set) -> Vec<F> { (0..=st.dq()).map(|t| (0..st.s).map(|w| f(w as u32).pow(t as u64)).sum()).collect() }
/// Newton coefficients on 0..n: row i gives c_i from the values
pub fn newton(n: usize) -> Vec<Vec<F>> { (0..n).map(|i| (0..=i).map(|k| (0..=i).filter(|&j| j != k).map(|j| f(k as u32) - f(j as u32)).product::<F>().inverse()).collect()).collect() }
