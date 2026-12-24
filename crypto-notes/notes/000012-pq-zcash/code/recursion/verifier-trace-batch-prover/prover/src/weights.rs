//! The weights of the embedded round and their extensions (steps 3 to 7 and Lemma 12), for prover and verifier.
use crate::{bases::*, circuit::*, shape::*, *};
use std::cell::Cell;
thread_local!(/** products in F made through `m` */ pub static PRODUCTS: Cell<usize> = const { Cell::new(0) });
#[inline(always)] pub fn m(a: F, b: F) -> F { PRODUCTS.set(PRODUCTS.get() + 1); a * b }
pub fn prod(v: impl IntoIterator<Item = F>) -> F { let mut i = v.into_iter(); let a = i.next().unwrap_or(F::ONE); i.fold(a, m) }
pub fn eq_m(a: &[F], b: &[F]) -> F { prod(a.iter().zip(b).map(|(x, y)| eq1(*x, *y))) }
pub fn eq_tab(r: &[F]) -> Vec<F> { PRODUCTS.set(PRODUCTS.get() + (1 << r.len()) - 1); eq_table(r, F::ONE) }
pub fn dot_m(a: &[F], b: &[F]) -> F { PRODUCTS.set(PRODUCTS.get() + a.len().min(b.len())); dot(a, b) }
pub fn fold_m(t: &[F], r: &[F]) -> F { PRODUCTS.set(PRODUCTS.get() + t.len()); mle(t, r) }
pub fn sq_m(a: F, n: usize) -> Vec<F> { PRODUCTS.set(PRODUCTS.get() + n - 1); squares(a, n) }
pub fn pow_m(a: F, n: usize) -> Vec<F> { PRODUCTS.set(PRODUCTS.get() + n - 1); powers(a, n) }

/// Step 1 binds the variables 3, 4, ... and then 0, 1, 2.
pub fn order1(nw: usize) -> Vec<usize> { (3..nw).chain(0..3).collect() }
/// Step 3 is over the six bits of the word and then the bits of the block. It binds the copy bits, the high word bits, the other block bits and the low word bits.
pub fn order3(nu: usize, kb: usize) -> Vec<usize> { (6..6 + kb).chain(3..6).chain(6 + kb..6 + nu).chain(0..3).collect() }
/// The last 16 rounds of step 6 are over gate + 2^14 e_in, from the top variable down to 3, and then 0, 1, 2.
pub fn order6() -> Vec<usize> { (3..16).rev().chain(0..3).collect() }
pub fn scatter(order: &[usize], r: &[F]) -> Vec<F> { let mut o = vec![F::ZERO; r.len()]; for (i, x) in order.iter().zip(r) { o[*i] = *x; } o }

/// The factor of table t at place i' of a group, plain or dot: the power of alpha_1, eq(xi_{<3}, i'), and the division for a' and c'.
pub fn row_factors(r: &[F], xi: &[F], al: F) -> [[[F; 8]; 2]; 4] { let (e, d, p) = (eq_table(&xi[..3], F::ONE), eq_table(&r[..3], F::ONE), powers(al, 4));
    std::array::from_fn(|t| std::array::from_fn(|dot| std::array::from_fn(|i| p[[1, 2, 0, 3][t]] * e[i] * if dot == 1 && t % 2 == 0 { d[i].inv() } else { F::ONE }))) }
#[inline(always)] pub fn cmul(c: &F, a: &F) -> F { base::verify::cmul(c, a) }
/// The extension of Xi at s (word bits, then block bits), in time linear in the stored entries.
pub fn xi_at(c: &Circuit, r: &[F], xi: &[F], al: F, s: &[F]) -> F { let kb = c.kb; let fac = row_factors(r, xi, al);
    let (ew, ec, eb) = (eq_table(&s[..6], F::ONE), eq_table(&s[6..6 + kb], F::ONE), eq_table(&s[6 + kb..], F::ONE));
    let col: Vec<F> = eb.iter().flat_map(|b| ew[..WORDS].iter().map(move |w| *w * *b)).collect();
    let local = |v: u32| &col[(v as usize >> 6 >> kb) * WORDS + (v as usize & 63)]; let full = |v: u32| *local(v) * ec[v as usize >> 6 & ((1 << kb) - 1)];
    let (eh, same) = (eq_table(&xi[3 + kb..], F::ONE), eq_pt(&xi[3..3 + kb], &s[6..6 + kb])); let el = eq_table(&xi[3..3 + kb], F::ONE); let mut o = F::ZERO;
    for t in 0..4 { let mut acc = [[[Wide::zero(); 2]; 8]; 2];
        for row in c.rep.ent[t].chunk_by(|a, b| a.row == b.row) { let (q, i) = (row[0].row as usize >> 3, row[0].row as usize & 7); let (mut x, mut y) = (F::ZERO, F::ZERO);
            for e in row { if e.word as usize >> 6 >= c.tb { x += cmul(&e.coef, local(e.word)); } else { y += cmul(&e.coef, &full(e.word)); } }
            let a = &mut acc[c.rep.dots.contains(&q) as usize][i]; a[0].acc(x.wide(&eh[q])); if !y.is_zero() { a[1].acc(y.wide(&eh[q])); } }
        for row in c.top.ent[t].chunk_by(|a, b| a.row == b.row) { let (q, i) = (row[0].row as usize >> 3, row[0].row as usize & 7); let g = (c.rep.groups << kb) + q;
            let y = row.iter().fold(F::ZERO, |y, e| y + cmul(&e.coef, &full(e.word))); acc[c.top.dots.contains(&q) as usize][i][1].acc(y.wide(&(eh[g >> kb] * el[g & ((1 << kb) - 1)]))); }
        for d in 0..2 { for i in 0..8 { o += fac[t][d][i] * (acc[d][i][0].red() * same + acc[d][i][1].red()); } } }
    let e = eq_table(&xi[..3], al.sq().sq()); (0..8).fold(o, |o, j| o + e[j] * full(c.public[j])) }

/// The challenge after step 3, with the point s. Lists of squares are long enough for all eight conjugates.
pub struct Weights { pub tau: usize, pub eta: Vec<F>, pub theta: Vec<F>, pub rho: [Vec<u64>; 8], /** s[b][j] = s_b^(2^j) */ pub s: Vec<Vec<F>> }
impl Weights {
    pub fn new(sh: &Shape, (eta, theta, rho): (F, F, [u64; 8]), s: &[F]) -> Weights { let n = sh.tau() + 7 + 7;
        Weights { tau: sh.tau(), eta: sq_m(eta, 8), theta: sq_m(theta, 20), rho: rho.map(|r| (0..n).map(|b| ksq(r, b)).collect()), s: s.iter().map(|x| sq_m(*x, 8)).collect() } }
    /// the j-th conjugate of the coordinates a..b of s
    pub fn s_at(&self, j: usize, a: usize, b: usize) -> Vec<F> { self.s[a..b].iter().map(|x| x[j]).collect() }
    pub fn mu(&self, j: usize) -> Vec<F> { eq_tab(&self.theta[j..j + 3]) }
    /// pi_j and pi'_j are c L~(p), where L~ extends d -> L_d. Returns (c, p) for each.
    pub fn pi(&self, j: usize) -> [(F, Vec<F>); 2] { let l = |p: &[F]| eq_tab(p).iter().zip(bases().lambda).fold(F::ZERO, |s, (e, l)| s + e.mulk(l));
        [(l(&self.theta[j + 3..j + 5]), self.theta[j + 5..j + 13].to_vec()), (m(self.eta[j], l(&self.s_at(j, 6, 8))), self.s_at(j, 8, 16))] }
    /// gamma^j pi_j(z) and gamma^j pi'_j(z)
    pub fn at_z(&self, gamma: F, lz: &[F]) -> [[F; 8]; 2] { let g = pow_m(gamma, 8); let mut o = [[F::ZERO; 8]; 2];
        for j in 0..8 { for (k, (c, p)) in self.pi(j).iter().enumerate() { o[k][j] = prod([g[j], *c, fold_m(lz, p)]); } } o }
    /// The extension of Omega at the tile point et and the point g over (gate, e_in).
    pub fn omega_at(&self, gz: &[F; 8], et: &[F], g: &[F]) -> F { let pos: Vec<F> = [&g[6..7], &g[14..16], &g[10..14], et].concat(); let ei = eq_tab(&g[7..10]);
        (0..8).fold(F::ZERO, |o, j| { let mu = self.mu(j);
            // all: the key's table at pos; last: the part of it in group 15
            let (all, last): (Vec<F>, Vec<F>) = (0..8).map(|b| { let f = |s: usize| eq1(pos[s], F::k(self.rho[b][s + j])); let rest = m(mu[b], prod((0..3).chain(7..pos.len()).map(f)));
                (m(rest, prod((3..7).map(f))), m(rest, prod((3..7).map(|s| pos[s].mulk(self.rho[b][s + j]))))) }).unzip();
            let t = (0..6).fold(F::ZERO, |t, i| { let f = |b: usize| if i < 2 { all[b] } else { all[b] + last[b] }; t + m(ei[i], f(i) + f(6) + f(7).mulk(ksq(1 << (5 - i), j))) });
            o + prod([gz[j], t, x_powers(&g[..6], j)]) }) }
    /// The table over (slot sigma' < 20) of the factors of Omega'(et, e_in, sigma', half), less the power of X, at e_in = r_in and half = r_half.
    pub fn prime_at(&self, gz: &[F; 8], et: &[F], r_in: &[F], r_y: &[F]) -> F { let (t, es) = (self.tau, eq_tab(&r_y[7..14]));
        (0..8).fold(F::ZERO, |o, j| o + prod([gz[j], eq_m(&self.s_at(j, 16, 18 + t), &[et, r_in].concat()), dot_m(&eq_tab(&self.s_at(j, 1, 6))[..20], &es[WIRED..]), eq1(self.s[0][j], r_y[6]), x_powers(&r_y[..6], j)])) }
}
/// The extension of b -> X^(b 2^j) at r.
pub fn x_powers(r: &[F], j: usize) -> F { prod(r.iter().enumerate().map(|(b, x)| F::ONE + x.mulk(1 ^ ksq(2, b + j)))) }
