//! Entry points of the two proofs for a suite (SPEC.md sections 7 and 8). The verifier of the key proof is in nizk_pk.rs.
use crate::nizk_a::*;
use crate::nizk_b::*;
use crate::nizk_decs::*;
use crate::nizk_pk::*;
use crate::nizk_proj::*;
use crate::nizk_stmt::*;
use crate::nizk_vec::*;
use crate::ext::Ext;
use crate::ntt::{roots, Ntt};
use crate::params::{Group, Suite};
use crate::tags::*;
use crate::xof::Digest;
use crate::zq::Zq;
use alloc::vec;
use alloc::vec::Vec;
use sylvanite_ct::public_bool;

/// The least b with 2^b >= n.
fn log2_ceil(n: usize) -> usize {
    let mut b = 0;
    while (1usize << b) < n {
        b += 1;
    }
    b
}

/// gen^((q-1) / 2^(b+1)), a root of X^(2^b) + 1.
fn root(z: &Zq, generator: u64, b: usize) -> u64 {
    z.pow(generator, (z.q - 1) >> (b + 1))
}

fn seg(off: usize, len: usize, weight: u64) -> Seg {
    Seg { off, len, weight }
}

/// The parameters of the client proof.
pub fn params_a(s: &Suite, z: &Zq) -> ParamsA {
    let c = &s.client;
    let d1 = c.k + c.ell + 1;
    let nx = (s.tau - 1) * s.m;
    let lr = s.cts * s.n * s.deg;
    let lb = s.cts * s.tau * s.m * s.deg;
    let lw = s.cts * s.m * s.deg;
    let lx = s.cts * nx * s.deg;
    let nw = lr + lb;
    let mut s1 = Vec::new();
    s1.push(seg(0, lr, 1));
    s1.push(seg(nw, lr, 1));
    s1.push(seg(lr, lb, 1));
    s1.push(seg(lr, lb, s.weight));
    s1.push(seg(nw + lr + lw, lx, 1));
    let mut s2 = Vec::new();
    s2.push(seg(nw + lr, lw, 1));
    ParamsA {
        decs: Decs {
            suite: s.id,
            sys: SYS_CLIENT,
            psi: root(z, s.prim, c.log_d),
            logn: c.log_d as u32,
            lc: log2_ceil(d1),
            d1,
            nopen: c.rows + s.e,
            nr: c.rows + 2 * s.e,
            eta: c.eta,
            ell: c.ell,
            grind: c.grind,
        },
        k: c.k,
        m: c.rows,
        mu: c.mu as u32,
        e: s.e,
        beta: s.beta,
        ext: Ext::new(z, s.e, s.beta),
        nw,
        ne: lr + lw + lx,
        p1: Proj { rows: s.j1, cols: 2 * lr + 2 * lb + lx, zb: s.zb1 as u32, zsq: s.t1_sq, segs: s1 },
        p2: Proj { rows: s.j2, cols: lw, zb: s.zb2 as u32, zsq: s.t2_sq, segs: s2 },
        shape: Shape { deg: s.deg, copies: s.cts, n: s.n, m: s.m, nb: s.tau * s.m, nx },
    }
}

pub fn pointwise(z: &Zq, a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len());
    let mut c = 0;
    while c < a.len() {
        out.push(z.mul(a[c], b[c]));
        c += 1;
    }
    out
}

/// f * (column i of the n x w matrix x, then row i of the matrix y with nb columns).
fn key_row(z: &Zq, n: usize, nb: usize, x: &[Vec<u64>], w: usize, y: &[Vec<u64>], i: usize, f: &[u64]) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(n + nb);
    let mut j = 0;
    while j < n + nb {
        if j < n {
            out.push(pointwise(z, f, &x[j * w + i]));
        } else {
            out.push(pointwise(z, f, &y[i * nb + (j - n)]));
        }
        j += 1;
    }
    out
}

/// The key matrix [[A^T, U], [t B^T, t V]] in NTT form; th is the NTT of t.
pub fn key_matrix(z: &Zq, s: &Shape, pk: &PkStmt, th: &[u64]) -> Vec<Vec<Vec<u64>>> {
    let one = vec![1u64; s.deg];
    let mut out = Vec::with_capacity(s.n + s.m);
    let mut i = 0;
    while i < s.n + s.m {
        if i < s.n {
            out.push(key_row(z, s.n, s.nb, &pk.a, s.n, &pk.u, i, &one));
        } else {
            out.push(key_row(z, s.n, s.nb, &pk.b, s.m, &pk.v, i - s.n, th));
        }
        i += 1;
    }
    out
}

fn times_all(z: &Zq, f: &[u64], xs: &[Vec<u64>]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        out.extend_from_slice(&pointwise(z, f, &xs[i]));
        i += 1;
    }
    out
}

/// ct = u | t v | 0.
pub fn offsets(z: &Zq, t: &Ntt, p: &ParamsA, th: &[u64], u: &[u64], v: &[u64]) -> Vec<u64> {
    let s = &p.shape;
    let w = s.copies * s.m;
    let tv = times_all(z, th, &ntt_many(z, t, v, s.deg, w, false));
    let mut ct = u.to_vec();
    ct.extend_from_slice(&intt_many(z, t, &tv, s.deg, w, false));
    ct.resize(p.ne, 0);
    ct
}

/// Whether the centred entries of v have squared norm at most bound.
fn short(z: &Zq, v: &[u64], bound: u128) -> bool {
    let h = z.q / 2;
    let mut s = 0u128;
    let mut i = 0;
    while i < v.len() {
        let x = z.add(v[i], h);
        s += (x as u128) * (x as u128) + (h as u128) * (h as u128) - 2 * (x as u128) * (h as u128);
        i += 1;
    }
    exceeds(s, bound) == 0
}

/// The client's proof for (u, v) with witness w = r | beta and masks y = y1 | y2, all mod q.
/// th, tinv, hh are the NTTs of t, t^-1 and the tag lift (in untagged suites hh needs deg entries, of any value).
/// None means: restart. That includes a projected vector with squared norm above b1 or b2.
pub fn client_prove(z: &Zq, t: &Ntt, p: &ParamsA, key: &[Vec<Vec<u64>>], th: &[u64], tinv: &[u64], hh: &[u64], h0: &Digest, u: &[u64], v: &[u64], w: &[u64], y: &[u64], b1: u128, b2: u128, seed: &Digest) -> Option<Vec<u64>> {
    let x0 = pointwise(z, hh, tinv);
    let x1 = vscale(z, tinv, z.q - 1);
    let ct = offsets(z, t, p, th, u, v);
    let ev = vsub(z, &ct, &forward(z, t, &p.shape, key, &x0, &x1, w));
    let mut s = w.to_vec();
    s.extend_from_slice(&ev);
    let Some(coins) = uniform_vec(z, dtag(&p.decs, N_COINS, 0), seed, coins_a(p)) else { return None };
    let rt = roots(z, p.decs.logn as usize, p.decs.psi);
    let st = Stmt { x0, x1, ct };
    let Some(pf) = prove_a(z, t, &rt, p, key, &st, h0, w, &ev, y, &coins) else { return None };
    let ok1 = short(z, &gather(z, &p.p1.segs, &s), b1);
    let ok2 = short(z, &gather(z, &p.p2.segs, &s), b2);
    // A rejection decision.
    if public_bool(ok1 & ok2) {
        Some(pf)
    } else {
        None
    }
}

/// Checks the client's proof. h0 must bind the key, the tag, u and v.
pub fn client_verify(z: &Zq, t: &Ntt, p: &ParamsA, key: &[Vec<Vec<u64>>], th: &[u64], tinv: &[u64], hh: &[u64], h0: &Digest, u: &[u64], v: &[u64], pf: &[u64]) -> bool {
    let x0 = pointwise(z, hh, tinv);
    let x1 = vscale(z, tinv, z.q - 1);
    let ct = offsets(z, t, p, th, u, v);
    let st = Stmt { x0, x1, ct };
    verify_a(z, t, p, key, &st, h0, pf)
}

/// T(u) mod q (SPEC.md 4.5) for the angle pi v / 512, v < 1024.
fn cos_at(z: &Zq, cos: &[i32; 257], v: usize) -> u64 {
    let a = if v > 512 { 1024 - v } else { v };
    if a <= 256 {
        cos[a] as u64
    } else {
        z.neg(cos[512 - a] as u64)
    }
}

/// The weights of G_0..G_(N/2-1) in embedding i, scaled by 2^KAPPA = 256.
fn cos_row(z: &Zq, cos: &[i32; 257], deg: usize, i: usize) -> Vec<u64> {
    let step = (512 / deg) * (2 * i + 1);
    let mut out = Vec::with_capacity(deg / 2);
    out.push(256);
    let mut j = 1;
    while j < deg / 2 {
        out.push(cos_at(z, cos, (j * step) % 1024));
        j += 1;
    }
    out
}

fn cos_rows(z: &Zq, cos: &[i32; 257], deg: usize) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(deg / 2);
    let mut i = 0;
    while i < deg / 2 {
        out.push(cos_row(z, cos, deg, i));
        i += 1;
    }
    out
}

/// The bound of each embedding, from its class.
fn bounds(g: &Group, deg: usize, d: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(deg / 2);
    let mut i = 0;
    while i < deg / 2 {
        let c = i % d;
        out.push(g.bd[if c >= d / 2 { d - 1 - c } else { c }] as u64);
        i += 1;
    }
    out
}

/// The row pairs (slots, conjugate slots) of block b of every element of the group; r rows per element.
fn block_pairs(g: &Group, r: usize, b: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity(g.count);
    let mut e = g.first;
    while e < g.first + g.count {
        out.push((e * r + b, e * r + r / 2 + b));
        e += 1;
    }
    out
}

fn push_group_terms(g: &Group, r: usize, out: &mut Vec<Vec<(usize, usize)>>) {
    let mut b = 0;
    while b < r / 2 {
        out.push(block_pairs(g, r, b));
        b += 1;
    }
}

fn push_bit_terms(first: usize, m: usize, out: &mut Vec<Vec<(usize, usize)>>) {
    let mut r = first;
    while r < m {
        out.push(vec![(r, r); 1]);
        r += 1;
    }
}

fn spectral_len(g: &Group, h: usize) -> usize {
    if g.spectral { h } else { 0 }
}

/// The parameters of the key proof.
pub fn params_pk(s: &Suite, z: &Zq, cos: &[i32; 257]) -> ParamsPk {
    let c = &s.pk;
    let d1 = c.k + c.ell + 1;
    let dq1 = 2 * d1 + c.k - 2;
    let lq = log2_ceil(dq1);
    let lk = log2_ceil(c.k);
    let h = s.deg / 2;
    let cols = s.tau * s.m;
    let nel = (2 * s.n + s.m) * cols + s.tau;
    let ng = spectral_len(&c.groups[0], h) + spectral_len(&c.groups[1], h) + spectral_len(&c.groups[2], h);
    let bo = (nel * s.deg + ng + c.jg + c.k - 1) / c.k * c.k;
    let mut quad = Vec::new();
    push_group_terms(&c.groups[0], s.deg / c.k, &mut quad);
    push_group_terms(&c.groups[1], s.deg / c.k, &mut quad);
    push_group_terms(&c.groups[2], s.deg / c.k, &mut quad);
    push_bit_terms(bo / c.k, c.rows, &mut quad);
    let mut groups = Vec::new();
    groups.push(c.groups[0]);
    groups.push(c.groups[1]);
    groups.push(c.groups[2]);
    let mut bd = Vec::new();
    bd.push(bounds(&c.groups[0], s.deg, s.d));
    bd.push(bounds(&c.groups[1], s.deg, s.d));
    bd.push(bounds(&c.groups[2], s.deg, s.d));
    ParamsPk {
        b: ParamsB {
            decs: Decs {
                suite: s.id,
                sys: SYS_PK,
                psi: root(z, s.prim, c.log_d),
                logn: c.log_d as u32,
                lc: log2_ceil(d1),
                d1,
                nopen: c.rows + 3 * c.rho,
                nr: c.rows + 4 * c.rho,
                eta: c.eta,
                ell: c.ell,
                grind: c.grind,
            },
            k: c.k,
            m: c.rows,
            rho: c.rho,
            dq1,
            nq: 1usize << lq,
            tk: Ntt::new(z, lk, root(z, s.prim, lk)),
            tq: Ntt::new(z, lq, root(z, s.prim, lq)),
            kinv: z.inv(c.k as u64),
            quad,
        },
        guard: Proj { rows: c.jg, cols: nel * s.deg, zb: c.zbg as u32, zsq: c.tg2, segs: Vec::new() },
        deg: s.deg,
        s: s.s,
        n: s.n,
        m: s.m,
        tau: s.tau,
        nel,
        bo,
        nc: c.jg + s.tau * (s.deg - s.d) + (s.n + s.m) * cols * s.deg + 2 * ng + 3 + c.rows * c.k - bo,
        groups,
        cos: cos_rows(z, cos, s.deg),
        bd,
        hinv: z.inv(h as u64),
    }
}

/// The key proof for P_r | P_u | P_v | k~ (NTT form) and the guard mask y. None means: restart.
pub fn pk_prove(z: &Zq, t: &Ntt, p: &ParamsPk, st: &PkStmt, h0: &Digest, xs: &[Vec<u64>], y: &[u64], seed: &Digest) -> Option<Vec<u64>> {
    let Some(coins) = uniform_vec(z, dtag(&p.b.decs, N_COINS, 0), seed, coins_b(&p.b)) else { return None };
    let rt = roots(z, p.b.decs.logn as usize, p.b.decs.psi);
    prove_pk(z, t, &rt, p, st, h0, xs, y, &coins)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn least_power_of_two() {
        assert_eq!([1, 2, 3, 4, 5, 64, 65].map(log2_ceil), [0, 1, 2, 2, 3, 6, 7]);
    }

    #[test]
    fn short_at_the_bound() {
        let z = Zq::new(2146959361);
        let h = (z.q / 2) as i64;
        for v in [[3, 0, 0], [0, -3, 0], [0, 0, 4], [1, -1, 1], [h, 0, 0], [0, -h, 0]] {
            let n = v.iter().map(|x| (x * x) as u128).sum();
            assert!(short(&z, &z.vfrom_i64(&v), n) && !short(&z, &z.vfrom_i64(&v), n - 1));
        }
    }

    #[test]
    fn roots_of_every_order() {
        let z = Zq::new(2146959361);
        assert!((0..17).all(|b| z.pow(root(&z, 19, b), 1 << b) == z.q - 1));
    }
}
