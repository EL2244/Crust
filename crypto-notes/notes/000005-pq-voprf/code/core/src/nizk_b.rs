//! Tail B: batched linear and quadratic constraints checked through the polynomials Q_j.
//! The caller runs the transcript and supplies the batched form.
use crate::halves::{dot_halves, split24, Halves};
use crate::nizk_decs::*;
use crate::nizk_vec::*;
use crate::ntt::Ntt;
use crate::xof::Digest;
use crate::zq::{AccVec, Zq};
use alloc::vec::Vec;

/// Rows W (m) | B (three per mask) | A (rho) | M (eta); k values per row, on the roots of X^k + 1.
/// Q_j has dq1 = 2 d1 + k - 2 <= nq coefficients. Term i of quad is the sum of P_u P_v over its pairs.
pub struct ParamsB {
    pub decs: Decs,
    pub k: usize,
    pub m: usize,
    pub rho: usize,
    pub dq1: usize,
    pub nq: usize,
    /// NTTs of sizes k and nq, and 1/k.
    pub tk: Ntt,
    pub tq: Ntt,
    pub kinv: u64,
    pub quad: Vec<Vec<(usize, usize)>>,
}

/// The number of blinding values the prover uses.
pub fn coins_b(p: &ParamsB) -> usize {
    p.m * (p.decs.ell + 1) + (4 * p.rho + p.decs.eta) * p.decs.d1
}

/// The polynomial of degree below k that takes the values v on the roots of X^k + 1.
fn interp(z: &Zq, tk: &Ntt, v: &[u64]) -> Vec<u64> {
    let mut a = v.to_vec();
    tk.inv(z, &mut a);
    a
}

/// The values of a on the roots of X^nq + 1.
fn spread(z: &Zq, p: &ParamsB, a: &[u64]) -> Vec<u64> {
    let mut b = placed(a, 0, p.nq);
    p.tq.fwd(z, &mut b);
    b
}

/// Row i is interp(w[ik..(i+1)k]) + (X^k + 1) b_i, with b_i taken from coins.
fn witness_rows(z: &Zq, p: &ParamsB, w: &[u64], coins: &[u64]) -> Vec<Vec<u64>> {
    let nb = p.decs.ell + 1;
    let d1 = p.decs.d1;
    let mut out = Vec::with_capacity(p.m);
    let mut i = 0;
    while i < p.m {
        let r = &coins[i * nb..(i + 1) * nb];
        let a = placed(&interp(z, &p.tk, &w[i * p.k..(i + 1) * p.k]), 0, d1);
        out.push(vadd(z, &vadd(z, &a, &placed(r, 0, d1)), &placed(r, p.k, d1)));
        i += 1;
    }
    out
}

/// T_j = A_j + X^k B_j0 + X^2k B_j1 + X^(dq1 - d1) B_j2.
fn mask_poly(z: &Zq, p: &ParamsB, rows: &[Vec<u64>], j: usize) -> Vec<u64> {
    let b = p.m + 3 * j;
    let t0 = vadd(z, &placed(&rows[p.decs.nopen + j], 0, p.dq1), &placed(&rows[b], p.k, p.dq1));
    let t1 = vadd(z, &placed(&rows[b + 1], 2 * p.k, p.dq1), &placed(&rows[b + 2], p.dq1 - p.decs.d1, p.dq1));
    vadd(z, &t0, &t1)
}

/// (1/k) times the sum of a over the roots of X^k + 1: a_0 - a_k + a_2k - ...
fn omega_mean(z: &Zq, k: usize, a: &[u64]) -> u64 {
    let mut s = 0;
    let mut plus = true;
    let mut i = 0;
    while i < a.len() {
        s = if plus { z.add(s, a[i]) } else { z.sub(s, a[i]) };
        plus = !plus;
        i += k;
    }
    s
}

/// Adjusts the constant term of each A_j so that T_j sums to zero over the roots of X^k + 1.
fn centre_masks(z: &Zq, p: &ParamsB, rows: &mut Vec<Vec<u64>>) {
    let mut j = 0;
    while j < p.rho {
        let s = omega_mean(z, p.k, &mask_poly(z, p, rows, j));
        let v = z.sub(rows[p.decs.nopen + j][0], s);
        rows[p.decs.nopen + j][0] = v;
        j += 1;
    }
}

/// All committed rows, from the m k values w and the blinding values.
pub fn rows_b(z: &Zq, p: &ParamsB, w: &[u64], coins: &[u64]) -> Vec<Vec<u64>> {
    let mut rows = witness_rows(z, p, w, coins);
    rows.extend_from_slice(&cut(coins, p.m * (p.decs.ell + 1), 4 * p.rho + p.decs.eta, p.decs.d1));
    centre_masks(z, p, &mut rows);
    rows
}

fn spread_rows(z: &Zq, p: &ParamsB, rows: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(p.m + p.quad.len());
    let mut i = 0;
    while i < p.m {
        out.push(spread(z, p, &rows[i]));
        i += 1;
    }
    out
}

fn pair_products(z: &Zq, pairs: &[(usize, usize)], ph: &[Vec<u64>], len: usize) -> Vec<u64> {
    let mut acc = AccVec::new(len);
    let mut i = 0;
    while i < pairs.len() {
        let (u, v) = pairs[i];
        acc.mac(z, &ph[u], &ph[v]);
        i += 1;
    }
    acc.finish(z)
}

/// Appends the quadratic terms to the values ph of the m witness rows, all of length len.
fn append_products(z: &Zq, p: &ParamsB, ph: &mut Vec<Vec<u64>>, len: usize) {
    let mut i = 0;
    while i < p.quad.len() {
        let x = pair_products(z, &p.quad[i], ph, len);
        ph.push(x);
        i += 1;
    }
}

/// sum_i interp(co[ik..(i+1)k]) * term_i, as dq1 coefficients.
fn q_sum(z: &Zq, p: &ParamsB, co: &[u64], terms: &[Vec<u64>]) -> Vec<u64> {
    let mut acc = AccVec::new(p.nq);
    let mut i = 0;
    while i < terms.len() {
        acc.mac(z, &spread(z, p, &interp(z, &p.tk, &co[i * p.k..(i + 1) * p.k])), &terms[i]);
        i += 1;
    }
    let mut a = acc.finish(z);
    p.tq.inv(z, &mut a);
    a[0..p.dq1].to_vec()
}

/// Q_j = T_j + sum_i co_ji P_i + sum_t co_j(m+t) (quadratic term t), one after another.
pub fn q_polys(z: &Zq, p: &ParamsB, rows: &[Vec<u64>], co: &[Vec<u64>]) -> Vec<u64> {
    let mut terms = spread_rows(z, p, rows);
    append_products(z, p, &mut terms, p.nq);
    let mut out = Vec::with_capacity(p.rho * p.dq1);
    let mut j = 0;
    while j < p.rho {
        out.extend_from_slice(&vadd(z, &mask_poly(z, p, rows, j), &q_sum(z, p, &co[j], &terms)));
        j += 1;
    }
    out
}

/// Whether Q_j sums to t_j over the roots of X^k + 1, for every j.
pub fn sums_ok(z: &Zq, p: &ParamsB, qs: &[Vec<u64>], t: &[u64]) -> bool {
    let mut ok = true;
    let mut j = 0;
    while j < p.rho {
        if z.mul(p.k as u64, omega_mean(z, p.k, &qs[j])) != t[j] {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// The Lagrange basis of the roots of X^k + 1 at the point with powers pw.
fn lagrange(z: &Zq, p: &ParamsB, pw: &[u64]) -> Vec<u64> {
    let mut a = vscale(z, &pw[0..p.k], p.kinv);
    p.tk.fwd(z, &mut a);
    reversed(&a)
}

/// The halves of a, or nothing if q < 2^32.
fn split(z: &Zq, a: &[u64]) -> Halves {
    if z.small { split24(a, 0) } else { split24(a, a.len()) }
}

fn split_all(z: &Zq, co: &[Vec<u64>]) -> Vec<Halves> {
    let mut out = Vec::with_capacity(co.len());
    let mut j = 0;
    while j < co.len() {
        out.push(split(z, &co[j]));
        j += 1;
    }
    out
}

fn row_value(z: &Zq, co: &[u64], ch: &Halves, o: usize, k: usize, lg: &[u64], lh: &Halves) -> u64 {
    if z.small { z.dot(&co[o..o + k], lg) } else { dot_halves(z, ch, o, lh, k) }
}

/// The value at the point of each interpolated row of co; ch and lh are split from co and lg.
fn row_values(z: &Zq, co: &[u64], ch: &Halves, n: usize, k: usize, lg: &[u64], lh: &Halves) -> Vec<u64> {
    let mut out = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        out.push(row_value(z, co, ch, i * k, k, lg, lh));
        i += 1;
    }
    out
}

fn pair_value(z: &Zq, pairs: &[(usize, usize)], col: &[u64]) -> u64 {
    let mut s = 0;
    let mut i = 0;
    while i < pairs.len() {
        let (u, v) = pairs[i];
        s = z.add(s, z.mul(col[u], col[v]));
        i += 1;
    }
    s
}

/// The m witness values followed by the quadratic terms.
fn term_values(z: &Zq, p: &ParamsB, col: &[u64]) -> Vec<u64> {
    let mut out = col[0..p.m].to_vec();
    let mut i = 0;
    while i < p.quad.len() {
        out.push(pair_value(z, &p.quad[i], col));
        i += 1;
    }
    out
}

/// The opened column followed by the values A_j(x) that Q_j(x) forces.
fn full_column(z: &Zq, p: &ParamsB, qs: &[Vec<u64>], co: &[Vec<u64>], ch: &[Halves], pw: &[u64], col: &[u64]) -> Vec<u64> {
    let lg = lagrange(z, p, pw);
    let lh = split(z, &lg);
    let tv = term_values(z, p, col);
    let sh = [pw[p.k], pw[2 * p.k], pw[p.dq1 - p.decs.d1]];
    let mut out = col.to_vec();
    let mut j = 0;
    while j < p.rho {
        let b = p.m + 3 * j;
        let s = z.dot(&row_values(z, &co[j], &ch[j], tv.len(), p.k, &lg, &lh), &tv);
        out.push(z.sub(z.sub(z.dot(&qs[j], pw), s), z.dot(&sh, &col[b..b + 3])));
        j += 1;
    }
    out
}

/// The leaf digests of the opened positions.
pub fn leaves_b(z: &Zq, p: &ParamsB, o: &Opened, qs: &[Vec<u64>], co: &[Vec<u64>]) -> Vec<Digest> {
    let ch = split_all(z, co);
    let mut out = Vec::with_capacity(o.pos.len());
    let mut i = 0;
    while i < o.pos.len() {
        let pw = point_powers(z, &p.decs, o.pos[i], p.dq1);
        let col = full_column(z, p, qs, co, &ch, &pw, &o.cols[i]);
        out.push(derive_leaf(z, &p.decs, o, o.pos[i], &pw[0..p.decs.d1], &col));
        i += 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lengths() {
        let z = Zq::new(crate::suites::P192T.q);
        let mut p = crate::nizk::params_pk(&crate::suites::P192T, &z, &crate::suites::COS_T).b;
        assert_eq!(split(&z, &[1, 2]).lo.len(), 0);
        assert_eq!(q_sum(&z, &p, &[], &[]).len(), p.dq1);
        let mut ph = alloc::vec![alloc::vec![2, 3], alloc::vec![5, 7]];
        p.quad = alloc::vec![alloc::vec![(0, 1), (1, 1)]];
        append_products(&z, &p, &mut ph, 2);
        assert_eq!(ph[2], [35, 70]);
    }
}
