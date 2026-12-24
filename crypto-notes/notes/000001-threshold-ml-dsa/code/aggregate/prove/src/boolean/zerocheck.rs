//! The prover's zerocheck of the Boolean half, in specs/aggregate-inner-proof.md, section 8. It runs the
//! univariate skip, the slot rounds with the carried claims, then the step rounds and the rounds on `y`. The
//! verifier's items come from the circuits crate and are re-exported here.
pub use circuits::boolean::zerocheck::*;

use crate::boolean::circuit::*;
use crate::boolean::field::*;
use crate::boolean::keccak;
use crate::boolean::tail::Tail;
use crate::boolean::transcript::*;

use rayon::prelude::*;

use std::sync::LazyLock;

mod lanes;
#[cfg(test)]
mod reference;

pub mod skip;

pub mod inst;

pub mod table;

/// Draws the slot point of `n` coordinates, then the step point of `tl` coordinates with the fixed first
/// `r_t0()`.
fn sample_r(ch: &mut impl Challenger, n: usize, tl: usize) -> (Vec<E>, Vec<E>) {
    assert!(tl >= 1);
    let r_out = ch.challenges(n);
    let mut r_t = vec![r_t0()];
    r_t.extend(ch.challenges(tl - 1));
    (r_out, r_t)
}
/// The zerocheck's output, with the table that `table::zhat` builds at `rho_out`.
pub type Proved = (ZerocheckOut, crate::boolean::simd::Buf<E>);
/// Inverse Lagrange denominators of the points `f8(64..127)` among the points `f8(0..127)`.
static DEN: LazyLock<Vec<K>> = LazyLock::new(|| {
    (64..127u8)
        .map(|i| f8_to_k(f8_inv((0..127u8).filter(|k| *k != i).fold(1, |a, k| f8_mul(a, i ^ k)))))
        .collect()
});
/// The weights of `skip_eval`: G at `rho` is the sum of its values at `f8(64 + i)` times these.
fn lag_coset(rho: E) -> Vec<E> {
    let d = |i: usize| rho + E::from_f8(64 + i as u8);
    let mut o = vec![(0..64).map(|s| rho + E::from_f8(s)).product::<E>(); SKIP_POINTS];
    for i in 1..SKIP_POINTS {
        o[i] = o[i - 1] * d(i - 1);
    }
    let mut suf = E::ONE;
    for i in (0..SKIP_POINTS).rev() {
        o[i] *= suf * DEN[i];
        suf *= d(i);
    }
    o
}
/// Evaluates G at `rho` from its values `g` at `f8(64 + i)`, given that G is zero at `f8(0..64)`.
fn skip_eval(g: &[E], rho: E) -> E {
    let zs: E = (0..64).map(|s| rho + E::from_f8(s)).product();
    let (mut acc, mut pre) = (E::ZERO, E::ONE);
    for (i, v) in g.iter().enumerate() {
        let d = rho + E::from_f8(64 + i as u8);
        acc = acc * d + pre * (*v * DEN[i]);
        pre *= d;
    }
    acc * zs
}
/// The Lagrange weights at `rho` of the points `f8(0..64)`; all their denominators are equal.
fn lag_s(rho: E) -> [E; 64] {
    static C: LazyLock<K> = LazyLock::new(|| f8_to_k(f8_inv((1..64u8).fold(1, f8_mul))));
    let d: [E; 64] = crate::boolean::arr::from_fn(|s| rho + E::from_f8(s as u8));
    let mut o = [E::from(*C); 64];
    for s in 1..64 {
        o[s] = o[s - 1] * d[s - 1];
    }
    let mut suf = E::ONE;
    for s in (0..64).rev() {
        o[s] *= suf;
        suf *= d[s];
    }
    o
}
/// The table of `ext_table`, built once.
static EXT: LazyLock<Vec<[u8; 64]>> = LazyLock::new(ext_table);
/// Sends G at `f8(64 + i)`, grinds and draws `rho`.
/// The value at `f8(64 + i)` is `g[i]` plus the extension of `l` from the points `f8(0..64)`.
/// Returns `rho`, G at `rho` and the weights of `lag_s` at `rho`.
fn skip_send(tr: &mut Prover, skip_pow: u32, l: &[E; 64], g: &[E]) -> (E, E, [E; 64]) {
    let ext = &*EXT;
    let m: Vec<E> = (0..SKIP_POINTS)
        .map(|i| {
            let mut a = EAcc::default();
            for s in 0..64 {
                a.add_prod_k(l[s], f8_to_k(ext[i][s]));
            }
            g[i] + a.reduce()
        })
        .collect();
    tr.write_list(&m);
    tr.grind(skip_pow);
    let rho = tr.challenge();
    (rho, skip_eval(&m, rho), lag_s(rho))
}
/// Updates the claim after a round whose factor `eq` on coordinate `r` is split off; `d`, `b` are its
/// message.
#[inline]
fn gruen_next(claim: E, r: E, d: E, b: E, x: E) -> E {
    claim + r * d + x * (d + b + x * b)
}
/// Updates the claim after a round of degree 3 with message `c0, c2, c3`; `c1` follows from the claim.
#[inline]
fn cubic_next(claim: E, c: &[E], x: E) -> E {
    c[0] + x * (claim + c[1] + c[2] + x * (c[1] + x * c[2]))
}

/// The prover's state for the linear table and the carried claims, bound with the slot rounds.
pub(crate) struct Carry {
    /// The linear table, weighted by `eq` at `r`.
    lin: Vec<E>,
    /// The point of the linear table's `eq` factor.
    r: Vec<E>,
    /// The point of each carried claim.
    tau: Vec<Vec<E>>,
    /// The table of each carried claim.
    g: Vec<Vec<E>>,
    /// Each carried claim's weight: a drawn challenge times the `eq` factors of the bound coordinates.
    scale: Vec<E>,
    /// The count of unbound coordinates.
    top: usize,
}
impl Carry {
    /// An empty state, for rounds that carry nothing.
    fn none() -> Carry {
        Carry { lin: vec![], r: vec![], tau: vec![], g: vec![], scale: vec![], top: usize::MAX }
    }
    /// Draws one weight for each carried claim and starts with all `r.len()` coordinates unbound.
    fn new(tr: &mut Prover, links: &[Carried], g: Vec<Vec<E>>, lin: Vec<E>, r: &[E]) -> Carry {
        let n = r.len();
        assert!(links.len() == g.len() && g.iter().all(|v| v.len() == 1 << n));
        Carry {
            lin,
            r: r.to_vec(),
            scale: tr.challenges(links.len()),
            tau: links.iter().map(|l| l.tau.clone()).collect(),
            g,
            top: n,
        }
    }
    /// For top coordinate `k`, returns the sums over `eq(tau, .)` of `g` at 0 and of `g` at 0 plus `g` at 1.
    fn sums(tau: &[E], g: &[E], k: usize) -> (E, E) {
        let (h, lo) = (1usize << k, k.min(8));
        let (el, eh) = (eq_table(&tau[..lo]), eq_table(&tau[lo..k]));
        let f = |(i, e): (usize, &E)| {
            let (mut a, mut d) = (EAcc::default(), EAcc::default());
            for (j, w) in el.iter().enumerate() {
                let i = (i << lo) + j;
                a.add_prod(*w, g[i]);
                d.add_prod(*w, g[i] + g[i + h]);
            }
            (a.reduce() * *e, d.reduce() * *e)
        };
        let add = |x: (E, E), y: (E, E)| (x.0 + y.0, x.1 + y.1);
        if k < 12 {
            eh.iter().enumerate().map(f).fold((E::ZERO, E::ZERO), add)
        } else {
            eh.par_iter().enumerate().map(f).reduce(|| (E::ZERO, E::ZERO), add)
        }
    }
    /// The `sums` of the linear table, or zeros if there is none.
    fn lin_sums(&self) -> (E, E) {
        if self.lin.is_empty() { (E::ZERO, E::ZERO) } else { Self::sums(&self.r, &self.lin, self.top - 1) }
    }
    /// Writes the two values `h0`, `h2` of the carried claims for this round, if any are carried.
    fn send(&self, tr: &mut Prover) {
        if self.g.is_empty() {
            return;
        }
        let k = self.top - 1;
        let (mut h0, mut h2) = (E::ZERO, E::ZERO);
        for ((tau, g), s) in self.tau.iter().zip(&self.g).zip(&self.scale) {
            let (a, d) = Self::sums(tau, g, k);
            h0 += *s * (E::ONE + tau[k]) * a;
            h2 += *s * d;
        }
        tr.write(h0);
        tr.write(h2);
    }
    /// Binds the top coordinate at `x` in every table and folds its `eq` factor into the weights.
    fn bind(&mut self, x: E) {
        if self.lin.is_empty() {
            return;
        }
        self.top -= 1;
        let h = 1usize << self.top;
        for (tau, s) in self.tau.iter().zip(self.scale.iter_mut()) {
            *s *= eq1(tau[self.top], x);
        }
        for g in self.g.iter_mut().chain([&mut self.lin]) {
            let (a, b) = g.split_at_mut(h);
            let f = |(a, b): (&mut E, &E)| *a = *a + x * (*a + *b);
            if h < 4096 {
                a.iter_mut().zip(&b[..h]).for_each(f)
            } else {
                a.par_iter_mut().with_min_len(512).zip(&b[..h]).for_each(f)
            }
        }
    }
    /// Writes the linear table's value and each carried table's value at the bound point, and returns them.
    fn finish(self, tr: &mut Prover) -> (E, Vec<E>) {
        tr.write(self.lin[0]);
        let v: Vec<E> = self.g.iter().map(|g| g[0]).collect();
        tr.write_all(&v);
        (self.lin[0], v)
    }
}
/// Sends one round: `d`, `b`, then the carried values. Binds the challenge, updates the claim and
/// returns the challenge.
fn gruen_send(tr: &mut Prover, cy: &mut Carry, claim: &mut E, r: E, q0: E, q1: Option<E>, b: E) -> E {
    let (l0, ld) = cy.lin_sums();
    let d = match q1 {
        Some(q1) => q0 + q1 + ld,
        // Without `q1`, `d` follows from the claim: claim = q0 + l0 + r d.
        None => (*claim + q0 + l0) * r.inv(),
    };
    tr.write(d);
    tr.write(b);
    cy.send(tr);
    let x = tr.challenge();
    cy.bind(x);
    *claim = gruen_next(*claim, r, d, b, x);
    x
}
/// Runs the step rounds and the rounds on `y` on the tables `p[k][y * 2^tl + t]`, weighted by `kappa()`.
/// Returns `rho_t`, `rho_y` and the four final values, which it also writes.
fn row_rounds(tr: &mut Prover, mut claim: E, r_t: &[E], mut p: [Vec<E>; 4]) -> (Vec<E>, [E; Y_VARS], [E; 4]) {
    let kap = kappa();
    let tl = r_t.len();
    let mut rho_t = vec![E::ZERO; tl];
    let ys: Vec<usize> = (0..32).filter(|y| !kap[*y].is_zero()).collect();
    let stride = 1usize << tl;
    for k in (0..tl).rev() {
        let h = 1usize << k;
        let eq = eq_table(&r_t[..k]);
        let one = |y: usize| -> [E; 3] {
            let (mut a0, mut a1, mut ab) = (EAcc::default(), EAcc::default(), EAcc::default());
            for t in 0..h {
                let (i, j) = (y * stride + t, y * stride + t + h);
                a0.add_prod(eq[t], p[0][i] * p[1][i] + p[2][i] * p[3][i]);
                a1.add_prod(eq[t], p[0][j] * p[1][j] + p[2][j] * p[3][j]);
                ab.add_prod(
                    eq[t],
                    (p[0][i] + p[0][j]) * (p[1][i] + p[1][j]) + (p[2][i] + p[2][j]) * (p[3][i] + p[3][j]),
                );
            }
            [kap[y] * a0.reduce(), kap[y] * a1.reduce(), kap[y] * ab.reduce()]
        };
        let add = |a: [E; 3], b: [E; 3]| [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
        // Sums in E are exact, so a parallel reduction gives the same bits.
        let [q0, q1, b] = if h >= 64 && rayon::current_num_threads() > 1 {
            ys.par_iter().map(|&y| one(y)).reduce(|| [E::ZERO; 3], add)
        } else {
            ys.iter().map(|&y| one(y)).fold([E::ZERO; 3], add)
        };
        let x = gruen_send(tr, &mut Carry::none(), &mut claim, r_t[k], q0, Some(q1), b);
        rho_t[k] = x;
        let fold = |v: &mut [E]| {
            for t in 0..h {
                v[t] = v[t] + x * (v[t] + v[t + h]);
            }
        };
        if h >= 64 && rayon::current_num_threads() > 1 {
            p.par_iter_mut().for_each(|v| {
                v.par_chunks_mut(stride)
                    .enumerate()
                    .filter(|(y, _)| !kap[*y].is_zero())
                    .for_each(|(_, c)| fold(c))
            })
        } else {
            for v in p.iter_mut() {
                for &y in &ys {
                    fold(&mut v[y * stride..(y + 1) * stride])
                }
            }
        }
    }
    let mut f: Vec<Vec<E>> = p.iter().map(|v| (0..32).map(|y| v[y * stride]).collect()).collect();
    f.push(kap.to_vec());
    let mut rho_y = [E::ZERO; Y_VARS];
    for k in (0..Y_VARS).rev() {
        let h = 1usize << k;
        let mut c = [E::ZERO; 4];
        for i in 0..h {
            let l = |v: &Vec<E>| (v[i], v[i] + v[i + h]);
            let (w, a, bb, cc, d) = (l(&f[4]), l(&f[0]), l(&f[1]), l(&f[2]), l(&f[3]));
            let q = [
                a.0 * bb.0 + cc.0 * d.0,
                a.0 * bb.1 + a.1 * bb.0 + cc.0 * d.1 + cc.1 * d.0,
                a.1 * bb.1 + cc.1 * d.1,
            ];
            c[0] += w.0 * q[0];
            c[1] += w.0 * q[1] + w.1 * q[0];
            c[2] += w.0 * q[2] + w.1 * q[1];
            c[3] += w.1 * q[2];
        }
        let m = [c[0], c[2], c[3]];
        tr.write_all(&m);
        let x = tr.challenge();
        claim = cubic_next(claim, &m, x);
        rho_y[k] = x;
        for v in f.iter_mut() {
            for i in 0..h {
                v[i] = v[i] + x * (v[i] + v[i + h]);
            }
        }
    }
    let out = [f[0][0], f[1][0], f[2][0], f[3][0]];
    tr.write_all(&out);
    (rho_t, rho_y, out)
}

/// Returns `ext[l][s]`, the Lagrange weight of `f8(s)` among the points `f8(0..64)`, at `f8(64 + l)`.
pub fn ext_table() -> Vec<[u8; 64]> {
    let zs = (0..64u8).fold(1u8, |a, s| f8_mul(a, 64 ^ s));
    let dz = (1..64u8).fold(1u8, f8_mul);
    let c = f8_mul(zs, f8_inv(dz));
    (0..64u8).map(|l| crate::boolean::arr::from_fn(|s| f8_mul(c, f8_inv(64 ^ l ^ s as u8)))).collect()
}
/// Runs `rounds_tail`, then builds the table `table::zhat` at `rho_out`.
#[allow(clippy::too_many_arguments)]
pub fn prove_tail(
    c: &Circuit,
    w: &Witness,
    t: &Tail,
    skip_pow: u32,
    links: &[Carried],
    tables: Vec<Vec<E>>,
    tr: &mut Prover,
) -> Proved {
    let out = rounds_tail(c, w, t, skip_pow, links, tables, tr);
    let zhat = table::zhat(c, w, t, &out.rho_out);
    (out, zhat)
}
/// Runs the zerocheck on witness `w` with its tail `t`, carrying the claims `links` with their `tables`.
/// The order is the univariate skip, the slot rounds, the carried values, then the step and `y` rounds.
#[allow(clippy::too_many_arguments)]
pub fn rounds_tail(
    c: &Circuit,
    w: &Witness,
    t: &Tail,
    skip_pow: u32,
    links: &[Carried],
    tables: Vec<Vec<E>>,
    tr: &mut Prover,
) -> ZerocheckOut {
    let slots = lanes::Slots::new(c, w, t);
    let (r_out, r_t) = sample_r(tr, w.n, c.tl);
    let q = skip::Skip::new(&slots, &r_t);
    let (l, g) = q.over_instances(&r_out);
    let (rho, mut claim, lag) = skip_send(tr, skip_pow, &l, &g);
    let mut cy = Carry::new(tr, links, tables, q.over_bits(&lag), &r_out);
    let on = q.at(rho, &lag);
    drop(q);
    let (rho_out, steps) = inst::instance_rounds(&slots, tr, &mut cy, &mut claim, [&r_out, &r_t, &on], &lag);
    let (claim_b, carried) = cy.finish(tr);
    claim += claim_b;
    let (rho_t, rho_y, p) = steps.rounds(tr, claim, &r_t);
    ZerocheckOut { r_out, r_t, rho, lag, rho_out, rho_t, rho_y, p, claim_b, carried }
}

/// What the zerocheck leaves: its points, challenges and final values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZerocheckOut {
    /// The slot point `ro`.
    pub r_out: Vec<E>,
    /// The step point `rt`, whose first coordinate is fixed.
    pub r_t: Vec<E>,
    /// The challenge `z` of the univariate skip.
    pub rho: E,
    /// The Lagrange weights at `rho` of the points `f8(0..64)`.
    pub lag: [E; 64],
    /// The challenges `zo` of the slot rounds.
    pub rho_out: Vec<E>,
    /// The challenges `zt` of the step rounds.
    pub rho_t: Vec<E>,
    /// The challenges `zy` of the rounds on `y`.
    pub rho_y: [E; Y_VARS],
    /// The final values `p_0` to `p_3`.
    pub p: [E; 4],
    /// The linear table's value `cb` at `rho_out`.
    pub claim_b: E,
    /// Each carried table's value at `rho_out`.
    pub carried: Vec<E>,
}
