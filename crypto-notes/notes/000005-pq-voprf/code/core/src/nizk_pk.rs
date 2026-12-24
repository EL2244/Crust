//! The key proof: U = A^T P_r + P_u, V = B^T P_r + P_v + t^-1 [k~_0 I | ..], k~_b in R_d, and the norm
//! certificate. Ring elements P_r | P_u | P_v | k~ are committed as NTT values.
use crate::nizk_b::*;
use crate::nizk_decs::*;
use crate::nizk_proj::*;
use crate::nizk_stmt::{intt_many, ntt_many};
use crate::nizk_vec::*;
use crate::ntt::Ntt;
use crate::pack::{packed_words, unpack};
use crate::params::{Group, HW};
use crate::tags::*;
use crate::xof::Digest;
use crate::zq::{AccVec, Zq};
use alloc::vec::Vec;
use sylvanite_ct::public_bool;

/// Ring degree deg, s = deg / d, rank n, m columns in each of tau blocks, nel ring elements.
/// Bits start at value bo; nc constraints are batched. cos[i][j] is the weight of G_j in embedding i,
/// and bd[g][i] the bound of group g at embedding i. hinv = 2 / deg.
pub struct ParamsPk {
    pub b: ParamsB,
    pub guard: Proj,
    pub deg: usize,
    pub s: usize,
    pub n: usize,
    pub m: usize,
    pub tau: usize,
    pub nel: usize,
    pub bo: usize,
    pub nc: usize,
    pub groups: Vec<Group>,
    pub cos: Vec<Vec<u64>>,
    pub bd: Vec<Vec<u64>>,
    pub hinv: u64,
}

/// The public key in NTT form, row-major: a is n x n, b is n x m, u is n x tau m, v is m x tau m.
pub struct PkStmt {
    pub a: Vec<Vec<u64>>,
    pub b: Vec<Vec<u64>>,
    pub u: Vec<Vec<u64>>,
    pub v: Vec<Vec<u64>>,
    pub tinv: Vec<u64>,
}

/// Appends slots 0..N/2 and then slots N-1 down to N/2, so that conjugate slots are N/2 apart.
pub fn push_folded(v: &[u64], out: &mut Vec<u64>) {
    let h = v.len() / 2;
    out.extend_from_slice(&v[0..h]);
    out.extend_from_slice(&reversed(&v[h..v.len()]));
}

fn folded(xs: &[Vec<u64>]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut e = 0;
    while e < xs.len() {
        push_folded(&xs[e], &mut out);
        e += 1;
    }
    out
}

/// The coefficients of sum_e P_e conj(P_e) over the group; xs holds the NTTs.
fn gram(z: &Zq, t: &Ntt, g: &Group, xs: &[Vec<u64>], deg: usize) -> Vec<u64> {
    let mut acc = AccVec::new(deg);
    let mut e = g.first;
    while e < g.first + g.count {
        acc.mac(z, &xs[e], &reversed(&xs[e]));
        e += 1;
    }
    let mut a = acc.finish(z);
    t.inv(z, &mut a);
    a
}

/// Appends the low nb bits of v and returns v >> nb.
fn push_bits(v: u64, nb: usize, out: &mut Vec<u64>) -> u64 {
    let mut x = v;
    let mut i = 0;
    while i < nb {
        out.push(x & 1);
        x >>= 1;
        i += 1;
    }
    x
}

/// Appends the bits of bd[i] - <cos[i], g> for every embedding; the result is nonzero if one does not fit.
fn embedding_bits(z: &Zq, cos: &[Vec<u64>], bd: &[u64], nb: usize, g: &[u64], out: &mut Vec<u64>) -> u64 {
    let mut bad = 0;
    let mut i = 0;
    while i < cos.len() {
        bad |= push_bits(z.sub(bd[i], z.dot(&cos[i], g)), nb, out);
        i += 1;
    }
    bad
}

/// The committed values for the NTTs xs and the guard mask y, or None if a range test fails.
pub fn pk_witness(z: &Zq, t: &Ntt, p: &ParamsPk, xs: &[Vec<u64>], y: &[u64]) -> Option<Vec<u64>> {
    let h = p.deg / 2;
    let mut w = folded(xs);
    let mut bits = Vec::new();
    let mut bad = 0;
    let mut i = 0;
    while i < p.groups.len() {
        let g = &p.groups[i];
        let a = gram(z, t, g, xs, p.deg);
        bad |= push_bits(z.sub(g.f2, a[0]), g.fb, &mut bits);
        if g.spectral {
            w.extend_from_slice(&a[0..h]);
            bad |= embedding_bits(z, &p.cos, &p.bd[i], g.nb, &a[0..h], &mut bits);
        }
        i += 1;
    }
    w.extend_from_slice(y);
    w.resize(p.bo, 0);
    w.extend_from_slice(&bits);
    w.resize(p.b.m * p.b.k, 0);
    // A rejection decision.
    if public_bool(bad == 0) {
        Some(w)
    } else {
        None
    }
}

/// Adds x, in order, to the entries g[off + j], j < len, with s not dividing j.
fn add_off_subring(z: &Zq, g: &mut [u64], off: usize, len: usize, s: usize, x: &[u64]) {
    let mut o = 0;
    let mut j = 0;
    while j < len {
        if j % s != 0 {
            g[off + j] = z.add(g[off + j], x[o]);
            o += 1;
        }
        j += 1;
    }
}

/// sum_i mat[l * w + i] * x[i * cols + j] over i < w, added to acc.
fn mac_column(z: &Zq, acc: &mut AccVec, mat: &[Vec<u64>], l: usize, w: usize, x: &[Vec<u64>], cols: usize, j: usize) {
    let mut i = 0;
    while i < w {
        acc.mac(z, &mat[l * w + i], &x[i * cols + j]);
        i += 1;
    }
}

/// The weights that the U and V equations put on P_r.
fn link_r(z: &Zq, p: &ParamsPk, st: &PkStmt, xu: &[Vec<u64>], xv: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let cols = p.tau * p.m;
    let mut out = Vec::with_capacity(p.nel);
    let mut e = 0;
    while e < p.n * cols {
        let mut acc = AccVec::new(p.deg);
        mac_column(z, &mut acc, &st.a, e / cols, p.n, xu, cols, e % cols);
        mac_column(z, &mut acc, &st.b, e / cols, p.m, xv, cols, e % cols);
        out.push(acc.finish(z));
        e += 1;
    }
    out
}

/// The weight that the V equations put on k~_b.
fn link_k(z: &Zq, p: &ParamsPk, tinv: &[u64], xv: &[Vec<u64>], b: usize) -> Vec<u64> {
    let mut acc = AccVec::new(p.deg);
    let mut i = 0;
    while i < p.m {
        acc.mac(z, tinv, &xv[i * (p.tau * p.m) + b * p.m + i]);
        i += 1;
    }
    acc.finish(z)
}

/// The weights of the U and V equations on every ring element, slot by slot.
fn link(z: &Zq, p: &ParamsPk, st: &PkStmt, xu: &[Vec<u64>], xv: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let mut out = link_r(z, p, st, xu, xv);
    out.extend_from_slice(xu);
    out.extend_from_slice(xv);
    let mut b = 0;
    while b < p.tau {
        out.push(link_k(z, p, &st.tinv, xv, b));
        b += 1;
    }
    out
}

/// Weights on the committed slots: gh holds the NTTs of conj(g / N), so gh[e][c] weighs slot c.
fn element_weights(z: &Zq, gh: &[Vec<u64>], lk: &[Vec<u64>]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut e = 0;
    while e < gh.len() {
        push_folded(&vadd(z, &gh[e], &lk[e]), &mut out);
        e += 1;
    }
    out
}

fn dot_all(z: &Zq, x: &[Vec<u64>], v: &[Vec<u64>]) -> u64 {
    let mut s = 0;
    let mut i = 0;
    while i < x.len() {
        s = z.add(s, z.dot(&x[i], &v[i]));
        i += 1;
    }
    s
}

/// Appends x, 2x, ..., 2^(nb-1) x.
fn push_doubles(z: &Zq, x: u64, nb: usize, out: &mut Vec<u64>) {
    let mut v = x;
    let mut i = 0;
    while i < nb {
        out.push(v);
        v = z.add(v, v);
        i += 1;
    }
}

fn push_all_doubles(z: &Zq, xs: &[u64], nb: usize, out: &mut Vec<u64>) {
    let mut i = 0;
    while i < xs.len() {
        push_doubles(z, xs[i], nb, out);
        i += 1;
    }
}

/// The weights on G_0..G_(N/2-1) of sum_c al[c] G^[c], where G = G_0 + sum_j G_j (X^j + X^-j).
fn gram_weights(z: &Zq, t: &Ntt, al: &[u64]) -> Vec<u64> {
    let h = al.len();
    let mut b = al.to_vec();
    b.extend_from_slice(&reversed(al));
    t.inv(z, &mut b);
    let mut out = vscale(z, &b[0..h], 2 * h as u64);
    out[0] = z.mul(b[0], h as u64);
    out
}

/// The parts of one batched form that come from the norm groups.
struct GroupForm {
    gram: Vec<u64>,
    bits: Vec<u64>,
    quad: Vec<u64>,
    t: u64,
    used: usize,
}

fn group_forms(z: &Zq, t: &Ntt, p: &ParamsPk, x: &[u64], first: usize) -> GroupForm {
    let h = p.deg / 2;
    let mut f = GroupForm { gram: Vec::new(), bits: Vec::new(), quad: Vec::new(), t: 0, used: first };
    let mut i = 0;
    while i < p.groups.len() {
        let g = &p.groups[i];
        let o = f.used;
        if g.spectral {
            let al = &x[o..o + h];
            let xf = x[o + h];
            let xe = &x[o + h + 1..o + 2 * h + 1];
            let mut a = vsub(z, &lincomb(z, xe, &p.cos, h), &gram_weights(z, t, al));
            a[0] = z.add(a[0], xf);
            f.gram.extend_from_slice(&a);
            f.quad.extend_from_slice(al);
            push_doubles(z, xf, g.fb, &mut f.bits);
            push_all_doubles(z, xe, g.nb, &mut f.bits);
            f.t = z.add(f.t, z.add(z.mul(xf, g.f2), z.dot(xe, &p.bd[i])));
            f.used = o + 2 * h + 1;
        } else {
            let xf = x[o];
            // Not vec![x; h], which tests whether x is zero.
            f.quad.resize(f.quad.len() + h, z.mul(xf, p.hinv));
            push_doubles(z, xf, g.fb, &mut f.bits);
            f.t = z.add(f.t, z.mul(xf, g.f2));
            f.used = o + 1;
        }
        i += 1;
    }
    f
}

/// One batched form: the weights on the m k committed values followed by the weights on the
/// quadratic terms, and the target. x holds one value per constraint; g0 = x[0..jg]^T R.
fn pk_form(z: &Zq, t: &Ntt, p: &ParamsPk, st: &PkStmt, x: &[u64], g0: &[u64], zv: &[u64]) -> (Vec<u64>, u64) {
    let jg = p.guard.rows;
    let cols = p.tau * p.m;
    let ou = jg + p.tau * (p.deg - p.deg / p.s);
    let ov = ou + p.n * cols * p.deg;
    let og = ov + p.m * cols * p.deg;
    let mut g = g0.to_vec();
    add_off_subring(z, &mut g, (p.nel - p.tau) * p.deg, p.tau * p.deg, p.s, &x[jg..ou]);
    let gh = ntt_many(z, t, &vscale(z, &g, z.mul(p.hinv, (z.q + 1) / 2)), p.deg, p.nel, true);
    let xu = cut(x, ou, p.n * cols, p.deg);
    let xv = cut(x, ov, p.m * cols, p.deg);
    let f = group_forms(z, t, p, x, og);
    let dl = &x[f.used..p.nc];
    let mut co = element_weights(z, &gh, &link(z, p, st, &xu, &xv));
    co.extend_from_slice(&f.gram);
    co.extend_from_slice(&x[0..jg]);
    co.resize(p.bo, 0);
    co.extend_from_slice(&vsub(z, &placed(&f.bits, 0, dl.len()), dl));
    co.extend_from_slice(&f.quad);
    co.extend_from_slice(dl);
    let tl = z.add(dot_all(z, &xu, &st.u), dot_all(z, &xv, &st.v));
    (co, z.add(z.add(z.dot(&x[0..jg], zv), tl), f.t))
}

/// The rho batched forms for the challenge derived from h.
pub fn pk_forms(z: &Zq, t: &Ntt, p: &ParamsPk, st: &PkStmt, h: &Digest, r: &[u64], zv: &[u64]) -> Option<(Vec<Vec<u64>>, Vec<u64>)> {
    let Some(v) = uniform_vec(z, dtag(&p.b.decs, N_CHAL, 2), h, p.b.rho * p.nc) else { return None };
    let xs = cut(&v, 0, p.b.rho, p.nc);
    let g0 = transposed(z, &p.guard, r, &xs, 0);
    let mut co = Vec::with_capacity(p.b.rho);
    let mut ts = Vec::with_capacity(p.b.rho);
    let mut j = 0;
    while j < p.b.rho {
        let (c, tj) = pk_form(z, t, p, st, &xs[j], &g0[j], zv);
        co.push(c);
        ts.push(tj);
        j += 1;
    }
    Some((co, ts))
}

/// The proof for committed values w. s holds the coefficients of the ring elements, y the guard mask.
pub fn prove_b(z: &Zq, t: &Ntt, roots: &[u64], p: &ParamsPk, st: &PkStmt, h0: &Digest, w: &[u64], s: &[u64], y: &[u64], coins: &[u64]) -> Option<Vec<u64>> {
    let d = &p.b.decs;
    let rows = rows_b(z, &p.b, w, coins);
    let Some((tree, mut out, h2)) = start(z, d, roots, h0, &rows) else { return None };
    let r = expand_r(d, &h2, 0, &p.guard);
    let Some(u) = masked(z, &p.guard, &r, s, y) else { return None };
    let zw = packed(p.guard.zb, &u);
    out.extend_from_slice(&zw);
    let h3 = absorb(d, 1, &h2, &zw);
    let Some((co, _)) = pk_forms(z, t, p, st, &h3, &r, &z_unshift(z, p.guard.zb, &u)) else { return None };
    let qw = packed(z.bits, &q_polys(z, &p.b, &rows, &co));
    out.extend_from_slice(&qw);
    let h4 = absorb(d, 2, &h3, &qw);
    finish(z, d, &h4, &rows, &tree, out)
}

/// The proof for the ring elements with NTTs xs. None means: restart key generation.
pub fn prove_pk(z: &Zq, t: &Ntt, roots: &[u64], p: &ParamsPk, st: &PkStmt, h0: &Digest, xs: &[Vec<u64>], y: &[u64], coins: &[u64]) -> Option<Vec<u64>> {
    let Some(w) = pk_witness(z, t, p, xs, y) else { return None };
    let s = intt_many(z, t, &concat(xs), p.deg, p.nel, false);
    prove_b(z, t, roots, p, st, h0, &w, &s, y, coins)
}

/// Checks a key proof. h0 must bind the parameters and all of st.
pub fn verify_pk(z: &Zq, t: &Ntt, p: &ParamsPk, st: &PkStmt, h0: &Digest, pf: &[u64]) -> bool {
    let d = &p.b.decs;
    let oc = HW;
    let oz = oc + packed_words(z.bits, d.eta * d.d1);
    let oq = oz + packed_words(p.guard.zb, p.guard.rows);
    let on = oq + packed_words(z.bits, p.b.rho * p.b.dq1);
    let osib = on + 1 + packed_words(z.bits, d.ell * d.nopen);
    if pf.len() < osib {
        return false;
    }
    let Some(zv) = read_z(z, &p.guard, pf, oz) else { return false };
    let h1 = absorb_root(d, h0, pf);
    let h2 = absorb(d, 0, &h1, &pf[oc..oz]);
    let h3 = absorb(d, 1, &h2, &pf[oz..oq]);
    let h4 = absorb(d, 2, &h3, &pf[oq..on]);
    let Some(o) = read_opened(z, d, pf, on, &h1, &h4) else { return false };
    let Some(qf) = unpack(z.bits, p.b.rho * p.b.dq1, z.q, pf, oq) else { return false };
    let r = expand_r(d, &h2, 0, &p.guard);
    let Some((co, ts)) = pk_forms(z, t, p, st, &h3, &r, &zv) else { return false };
    let qs = cut(&qf, 0, p.b.rho, p.b.dq1);
    sums_ok(z, &p.b, &qs, &ts) && root_ok(d, &o.pos, &leaves_b(z, &p.b, &o, &qs, &co), pf, osib)
}

#[cfg(test)]
mod tests {
    use super::*;

    use alloc::vec;

    #[test]
    fn off_subring_ends_at_len() {
        let mut g = [1; 7];
        add_off_subring(&Zq::new(1073479681), &mut g, 1, 5, 3, &[10, 20, 30, 40]);
        assert_eq!(g, [1, 1, 11, 21, 1, 31, 1]);
    }

    #[test]
    fn weights_are_ring_elements() {
        let s = crate::suites::P192T;
        let z = Zq::new(s.q);
        let (p, t) = (crate::nizk::params_pk(&s, &z, &crate::suites::COS_T), Ntt::new(&z, 8, z.pow(s.prim, (z.q - 1) >> 9)));
        let x = vec![vec![1; p.deg]; p.nel];
        let st = PkStmt { a: vec![vec![1; p.deg]; p.n * p.n], b: x.clone(), u: vec![], v: vec![], tinv: vec![1; p.deg] };
        let cols = p.tau * p.m;
        let w = link(&z, &p, &st, &x[..p.n * cols], &x[..p.m * cols]);
        assert!(w.len() == p.nel && w.iter().all(|v| v.len() == p.deg));
        assert_eq!(gram(&z, &t, &p.groups[1], &x, p.deg), placed(&[p.groups[1].count as u64], 0, p.deg));
    }
}
