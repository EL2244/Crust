//! Tail A, the client's proof: a batched linear claim, a sumcheck over the rows and one opened row.
use crate::ext::Ext;
use crate::nizk_decs::*;
use crate::nizk_proj::*;
use crate::nizk_stmt::*;
use crate::nizk_vec::*;
use crate::ntt::Ntt;
use crate::pack::{pack, packed_words, unpack};
use crate::params::HW;
use crate::tags::*;
use crate::xof::Digest;
use crate::zq::{AccVec, Zq};
use alloc::vec;
use alloc::vec::Vec;
use sylvanite_ct::public_bool;

/// Rows W (m) | U1 (e) | U0 (e) | M (eta); k values per row; mu sumcheck rounds; K = F[Y]/(Y^e - beta).
/// nw committed and ne derived values.
pub struct ParamsA {
    pub decs: Decs,
    pub k: usize,
    pub m: usize,
    pub mu: u32,
    pub e: usize,
    pub beta: u64,
    pub ext: Ext,
    pub nw: usize,
    pub ne: usize,
    pub p1: Proj,
    pub p2: Proj,
    pub shape: Shape,
}

/// The public statement apart from the key matrix: tag entries and ct.
pub struct Stmt {
    pub x0: Vec<u64>,
    pub x1: Vec<u64>,
    pub ct: Vec<u64>,
}

/// The number of blinding values the prover uses.
pub fn coins_a(p: &ParamsA) -> usize {
    p.m * (p.decs.ell + 1) + (2 * p.e + p.decs.eta) * p.decs.d1
}

/// Row i holds wy[ik..(i+1)k] followed by nb blinding values.
fn witness_rows(wy: &[u64], m: usize, k: usize, coins: &[u64], nb: usize) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(m);
    let mut i = 0;
    while i < m {
        let mut row = wy[i * k..(i + 1) * k].to_vec();
        row.extend_from_slice(&coins[i * nb..(i + 1) * nb]);
        out.push(row);
        i += 1;
    }
    out
}

/// Sets U0[0] = -U1[1].
fn link_masks(z: &Zq, rows: &mut Vec<Vec<u64>>, u1: usize, e: usize) {
    let mut c = 0;
    while c < e {
        let v = z.neg(rows[u1 + c][1]);
        rows[u1 + e + c][0] = v;
        c += 1;
    }
}

/// All committed rows, from the values w | y1 | y2 and the blinding values.
pub fn rows_a(z: &Zq, p: &ParamsA, w: &[u64], y: &[u64], coins: &[u64]) -> Vec<Vec<u64>> {
    let mut wy = w.to_vec();
    wy.extend_from_slice(y);
    wy.resize(p.m * p.k, 0);
    let nb = p.decs.ell + 1;
    let mut rows = witness_rows(&wy, p.m, p.k, coins, nb);
    rows.extend_from_slice(&cut(coins, p.m * nb, 2 * p.e + p.decs.eta, p.decs.d1));
    link_masks(z, &mut rows, p.m, p.e);
    rows
}

/// One plane of gamma^T R on the values w | e.
fn spread(z: &Zq, p: &ParamsA, x1: &[u64], x2: &[u64]) -> Vec<u64> {
    let mut g = vec![0u64; p.nw + p.ne];
    scatter(z, &p.p1.segs, x1, &mut g);
    scatter(z, &p.p2.segs, x2, &mut g);
    g
}

/// The planes of gamma^T R on w | e.
pub fn pull_back(z: &Zq, p: &ParamsA, r1: &[u64], r2: &[u64], gam: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let x1 = transposed(z, &p.p1, r1, gam, 0);
    let x2 = transposed(z, &p.p2, r2, gam, p.p1.rows);
    let mut out = Vec::with_capacity(p.e);
    let mut c = 0;
    while c < p.e {
        out.push(spread(z, p, &x1[c], &x2[c]));
        c += 1;
    }
    out
}

/// The coefficient vector a of the batched claim <a, w | y | 0> = t.
pub fn form(z: &Zq, t: &Ntt, p: &ParamsA, key: &[Vec<Vec<u64>>], st: &Stmt, g: &[Vec<u64>], gam: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(p.e);
    let mut c = 0;
    while c < p.e {
        let ad = adjoint(z, t, &p.shape, key, &st.x0, &st.x1, &g[c][p.nw..p.nw + p.ne]);
        let mut a = vsub(z, &g[c][0..p.nw], &ad);
        a.extend_from_slice(&gam[c]);
        a.resize(p.m * p.k, 0);
        out.push(a);
        c += 1;
    }
    out
}

/// The target t = <gamma, z> - <g on e, ct>.
pub fn target(z: &Zq, p: &ParamsA, ct: &[u64], g: &[Vec<u64>], gam: &[Vec<u64>], zv: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(p.e);
    let mut c = 0;
    while c < p.e {
        out.push(z.sub(z.dot(&gam[c], zv), z.dot(&g[c][p.nw..p.nw + p.ne], ct)));
        c += 1;
    }
    out
}

/// The unit-vector column of a reserved cube point, or 2 mu if the point is free.
pub fn reserved(mu: u32, i: usize) -> usize {
    let f = (1usize << mu) - 1;
    if i == 0 {
        return 0;
    }
    if i == f {
        return 1;
    }
    let mut out = 2 * mu as usize;
    let mut j = 1;
    while j < mu {
        let u = 1usize << (mu - j);
        if i == u {
            out = 2 * j as usize;
        } else if i == f - u {
            out = 2 * j as usize + 1;
        }
        j += 1;
    }
    out
}

/// The first m free cube points.
pub fn slots(mu: u32, m: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(m);
    let mut i = 0;
    while i < 1usize << mu {
        if out.len() < m && reserved(mu, i) == 2 * mu as usize {
            out.push(i);
        }
        i += 1;
    }
    out
}

/// Unit vectors on the reserved points, zero elsewhere.
fn cube_units(mu: u32, k: usize) -> Vec<Vec<Vec<u64>>> {
    let mut out = Vec::with_capacity(1usize << mu);
    let mut i = 0;
    while i < 1usize << mu {
        let c = reserved(mu, i);
        if c < 2 * mu as usize {
            out.push(kv_unit(k, c));
        } else {
            out.push(Vec::new());
        }
        i += 1;
    }
    out
}

/// The coefficient vectors on the cube.
pub fn cube_a(p: &ParamsA, sl: &[usize], a: &[Vec<u64>]) -> Vec<Vec<Vec<u64>>> {
    let mut out = cube_units(p.mu, p.k);
    let mut i = 0;
    while i < p.m {
        out[sl[i]] = window(a, i * p.k, (i + 1) * p.k);
        i += 1;
    }
    out
}

/// The low parts of the committed rows on the cube.
pub fn cube_w(p: &ParamsA, sl: &[usize], rows: &[Vec<u64>]) -> Vec<Vec<Vec<u64>>> {
    let n = 1usize << p.mu;
    let mut out = vec![Vec::new(); n];
    out[0] = window(&rows[p.m + p.e..p.m + 2 * p.e], 0, p.k);
    out[n - 1] = window(&rows[p.m..p.m + p.e], 0, p.k);
    let mut i = 0;
    while i < p.m {
        out[sl[i]] = window(&rows[i..i + 1], 0, p.k);
        i += 1;
    }
    out
}

/// v[n + i] - v[i] for i < n.
fn diffs(z: &Zq, v: &[Vec<Vec<u64>>], n: usize) -> Vec<Vec<Vec<u64>>> {
    let mut out = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        out.push(kv_sub(z, &v[n + i], &v[i]));
        i += 1;
    }
    out
}

/// sum_{i < n} <a[i], b[i]> over K.
fn cube_dot(z: &Zq, p: &ParamsA, a: &[Vec<Vec<u64>>], b: &[Vec<Vec<u64>>], n: usize) -> Vec<u64> {
    let mut acc = kacc_new(p.e, p.k);
    let mut i = 0;
    while i < n {
        kacc_mac(z, &mut acc, &a[i], &b[i]);
        i += 1;
    }
    kv_sum(z, &kacc_finish(z, p.e, p.beta, &acc))
}

/// v[i] + r d[i] for each i; mr = kmat(r).
fn folds(z: &Zq, mr: &[Vec<u64>], v: &[Vec<Vec<u64>>], d: &[Vec<Vec<u64>>], len: usize) -> Vec<Vec<Vec<u64>>> {
    let mut out = Vec::with_capacity(d.len());
    let mut i = 0;
    while i < d.len() {
        out.push(kv_fold(z, mr, &v[i], &d[i], len));
        i += 1;
    }
    out
}

/// The sumcheck challenge of the given round; 0 and 1 are refused.
pub fn challenge(z: &Zq, p: &ParamsA, round: usize, h: &Digest) -> Option<Vec<u64>> {
    let Some(r) = uniform_vec(z, dtag(&p.decs, N_CHAL, round), h, p.e) else { return None };
    // A test on a challenge.
    if public_bool((r[0] <= 1) & all_zero(&r[1..p.e])) {
        return None;
    }
    Some(r)
}

fn all_zero(v: &[u64]) -> bool {
    let mut s = 0;
    let mut i = 0;
    while i < v.len() {
        s |= v[i];
        i += 1;
    }
    s == 0
}

/// Runs the sumcheck from hash state h0, appending its messages to out. Returns the challenges and
/// the hash state that produced the last one.
fn sumcheck(z: &Zq, p: &ParamsA, h0: &Digest, a0: Vec<Vec<Vec<u64>>>, w0: Vec<Vec<Vec<u64>>>, out: &mut Vec<u64>) -> Option<(Vec<Vec<u64>>, Digest)> {
    let mut h = *h0;
    let mut av = a0;
    let mut wv = w0;
    let mut rs = Vec::with_capacity(p.mu as usize);
    let mut ok = true;
    let mut j = 0;
    while j < p.mu && ok {
        let n = 1usize << (p.mu - 1 - j);
        let da = diffs(z, &av, n);
        let dw = diffs(z, &wv, n);
        let mut msg = cube_dot(z, p, &av, &wv, n);
        msg.extend_from_slice(&cube_dot(z, p, &da, &dw, n));
        let mw = packed(z.bits, &msg);
        out.extend_from_slice(&mw);
        h = absorb(&p.decs, 2 + j as usize, &h, &mw);
        match challenge(z, p, 3 + j as usize, &h) {
            Some(r) => {
                let mr = kmat(z, &p.ext, &r);
                av = folds(z, &mr, &av, &da, p.k);
                wv = folds(z, &mr, &wv, &dw, p.k);
                rs.push(r);
            }
            None => ok = false,
        }
        j += 1;
    }
    if ok {
        Some((rs, h))
    } else {
        None
    }
}

/// (t - r t) followed by r t, plane by plane.
fn eq_step(z: &Zq, mr: &[Vec<u64>], t: &[Vec<u64>], n: usize) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(mr.len());
    let mut c = 0;
    while c < mr.len() {
        let hi = lincomb(z, &mr[c], t, n);
        let mut v = vsub(z, &t[c], &hi);
        v.extend_from_slice(&hi);
        out.push(v);
        c += 1;
    }
    out
}

/// eq(r, i) for every cube point i, the first challenge on the top bit.
pub fn eq_table(z: &Zq, p: &ParamsA, rs: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let mut t = vec![vec![0u64; 1]; p.e];
    t[0][0] = 1;
    let mut n = 1;
    let mut j = rs.len();
    while j > 0 {
        j -= 1;
        t = eq_step(z, &kmat(z, &p.ext, &rs[j]), &t, n);
        n *= 2;
    }
    t
}

fn pick(v: &[u64], sl: &[usize]) -> Vec<u64> {
    let mut out = Vec::with_capacity(sl.len());
    let mut i = 0;
    while i < sl.len() {
        out.push(v[sl[i]]);
        i += 1;
    }
    out
}

/// The entries of every plane at the given points.
pub fn picks(v: &[Vec<u64>], sl: &[usize]) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(v.len());
    let mut c = 0;
    while c < v.len() {
        out.push(pick(&v[c], sl));
        c += 1;
    }
    out
}

/// The matrix taking the column W | U1 | U0 to the planes of V: eq at the slots, then the
/// multiplication matrices of eq at the last and first cube points.
pub fn v_matrix(z: &Zq, p: &ParamsA, eq: &[Vec<u64>], sl: &[usize]) -> Vec<Vec<u64>> {
    let m1 = kmat(z, &p.ext, &column(eq, (1usize << p.mu) - 1));
    let m0 = kmat(z, &p.ext, &column(eq, 0));
    let mut out = Vec::with_capacity(p.e);
    let mut c = 0;
    while c < p.e {
        let mut v = pick(&eq[c], sl);
        v.extend_from_slice(&m1[c]);
        v.extend_from_slice(&m0[c]);
        out.push(v);
        c += 1;
    }
    out
}

/// V = sum_i eq(r, slot i) W_i + eq(r, 1..1) U1 + eq(r, 0..0) U0, plane after plane.
fn combine(z: &Zq, vm: &[Vec<u64>], rows: &[Vec<u64>], d1: usize) -> Vec<u64> {
    let mut out = Vec::new();
    let mut c = 0;
    while c < vm.len() {
        out.extend_from_slice(&lincomb(z, &vm[c], rows, d1));
        c += 1;
    }
    out
}

/// gamma, e planes of one value per projection row.
pub fn batching(z: &Zq, p: &ParamsA, h: &Digest) -> Option<Vec<Vec<u64>>> {
    let n = p.p1.rows + p.p2.rows;
    let Some(v) = uniform_vec(z, dtag(&p.decs, N_CHAL, 2), h, p.e * n) else { return None };
    Some(cut(&v, 0, p.e, n))
}

/// The two z sections, if both pass their norm tests. s = w | ev.
fn z_words(z: &Zq, p: &ParamsA, r1: &[u64], r2: &[u64], s: &[u64], y: &[u64]) -> Option<Vec<u64>> {
    let Some(u1) = masked(z, &p.p1, r1, &gather(z, &p.p1.segs, s), &y[0..p.p1.rows]) else { return None };
    let Some(u2) = masked(z, &p.p2, r2, &gather(z, &p.p2.segs, s), &y[p.p1.rows..p.p1.rows + p.p2.rows]) else { return None };
    let mut zw = packed(p.p1.zb, &u1);
    pack(p.p2.zb, &u2, &mut zw);
    Some(zw)
}

/// The sumcheck and V for the form a, appended to out; returns the last hash state.
fn rounds(z: &Zq, p: &ParamsA, h3: &Digest, a: &[Vec<u64>], rows: &[Vec<u64>], out: &mut Vec<u64>) -> Option<Digest> {
    let sl = slots(p.mu, p.m);
    let Some((rs, h4)) = sumcheck(z, p, h3, cube_a(p, &sl, a), cube_w(p, &sl, rows), out) else { return None };
    let vm = v_matrix(z, p, &eq_table(z, p, &rs), &sl);
    let vw = packed(z.bits, &combine(z, &vm, rows, p.decs.d1));
    out.extend_from_slice(&vw);
    Some(absorb(&p.decs, 2 + p.mu as usize, &h4, &vw))
}

/// The proof for w with derived values ev = ct - M w, masks y = y1 | y2 and blinding values coins.
/// None means: restart with fresh w, ct, y and coins.
pub fn prove_a(z: &Zq, t: &Ntt, roots: &[u64], p: &ParamsA, key: &[Vec<Vec<u64>>], st: &Stmt, h0: &Digest, w: &[u64], ev: &[u64], y: &[u64], coins: &[u64]) -> Option<Vec<u64>> {
    let d = &p.decs;
    let rows = rows_a(z, p, w, y, coins);
    let Some((tree, mut out, h2)) = start(z, d, roots, h0, &rows) else { return None };
    let r1 = expand_r(d, &h2, 0, &p.p1);
    let r2 = expand_r(d, &h2, 1, &p.p2);
    let mut s = w.to_vec();
    s.extend_from_slice(ev);
    let Some(zw) = z_words(z, p, &r1, &r2, &s, y) else { return None };
    out.extend_from_slice(&zw);
    let h3 = absorb(d, 1, &h2, &zw);
    let Some(gam) = batching(z, p, &h3) else { return None };
    let a = form(z, t, p, key, st, &pull_back(z, p, &r1, &r2, &gam), &gam);
    let Some(h5) = rounds(z, p, &h3, &a, &rows, &mut out) else { return None };
    finish(z, d, &h5, &rows, &tree, out)
}

/// Reads the sumcheck messages from word off; returns messages, challenges and the last hash state.
fn read_rounds(z: &Zq, p: &ParamsA, pf: &[u64], off: usize, h0: &Digest) -> Option<(Vec<Vec<u64>>, Vec<Vec<u64>>, Digest)> {
    let mw = packed_words(z.bits, 2 * p.e);
    let mut h = *h0;
    let mut ms = Vec::with_capacity(p.mu as usize);
    let mut rs = Vec::with_capacity(p.mu as usize);
    let mut o = off;
    let mut ok = true;
    let mut j = 0;
    while j < p.mu && ok {
        match unpack(z.bits, 2 * p.e, z.q, pf, o) {
            Some(m) => {
                h = absorb(&p.decs, 2 + j as usize, &h, &pf[o..o + mw]);
                ms.push(m);
                match challenge(z, p, 3 + j as usize, &h) {
                    Some(r) => rs.push(r),
                    None => ok = false,
                }
            }
            None => ok = false,
        }
        o += mw;
        j += 1;
    }
    if ok {
        Some((ms, rs, h))
    } else {
        None
    }
}

/// The leaf digests of the opened positions; mi = kmat(1 / eq(r, 0..0)).
fn leaves_a(z: &Zq, p: &ParamsA, o: &Opened, v: &[Vec<u64>], vo: &[Vec<u64>], mi: &[Vec<u64>]) -> Vec<Digest> {
    let mut out = Vec::with_capacity(o.pos.len());
    let mut i = 0;
    while i < o.pos.len() {
        let pw = point_powers(z, &p.decs, o.pos[i], p.decs.d1);
        let rest = vsub(z, &dots(z, v, p.e, &pw), &dots(z, vo, p.e, &o.cols[i]));
        let mut col = o.cols[i].clone();
        col.extend_from_slice(&dots(z, mi, p.e, &rest));
        out.push(derive_leaf(z, &p.decs, o, o.pos[i], &pw, &col));
        i += 1;
    }
    out
}

/// Whether the opened columns, completed from V and C, hash to the root.
fn openings_ok(z: &Zq, p: &ParamsA, o: &Opened, eq: &[Vec<u64>], sl: &[usize], v: &[Vec<u64>], pf: &[u64], osib: usize) -> bool {
    let vo = window(&v_matrix(z, p, eq, sl), 0, p.decs.nopen);
    let mi = kmat(z, &p.ext, &kinv(z, &p.ext, &column(eq, 0)));
    root_ok(&p.decs, &o.pos, &leaves_a(z, p, o, v, &vo, &mi), pf, osib)
}

/// The claim after all rounds: c <- s(r), where s(0) = m0, s(0) + s(1) = c, and m2 is the X^2 coefficient.
fn chain(z: &Zq, p: &ParamsA, t: Vec<u64>, ms: &[Vec<u64>], rs: &[Vec<u64>]) -> Vec<u64> {
    let mut c = t;
    let mut j = 0;
    while j < ms.len() {
        let m0 = &ms[j][0..p.e];
        let m2 = &ms[j][p.e..2 * p.e];
        let mr = kmat(z, &p.ext, &rs[j]);
        let m1 = vsub(z, &vsub(z, &vsub(z, &c, m0), m0), m2);
        let inner = vadd(z, &m1, &dots(z, &mr, p.e, m2));
        c = vadd(z, m0, &dots(z, &mr, p.e, &inner));
        j += 1;
    }
    c
}

/// acc += sum_i x[i] * a[ik..(i+1)k].
fn axpy_rows(z: &Zq, acc: &mut AccVec, x: &[u64], a: &[u64], k: usize) {
    let mut i = 0;
    while i < x.len() {
        acc.axpy(z, x[i], &a[i * k..(i + 1) * k]);
        i += 1;
    }
}

fn axpy_planes(z: &Zq, acc: &mut Vec<AccVec>, c: usize, x: &[u64], a: &[Vec<u64>], k: usize) {
    let mut j = 0;
    while j < a.len() {
        axpy_rows(z, &mut acc[c + j], x, &a[j], k);
        j += 1;
    }
}

/// sum_i es[i] a_i over K, where a_i is row i of a.
fn mix_rows(z: &Zq, p: &ParamsA, es: &[Vec<u64>], a: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let mut acc = kacc_new(p.e, p.k);
    let mut c = 0;
    while c < p.e {
        axpy_planes(z, &mut acc, c, &es[c], a, p.k);
        c += 1;
    }
    kacc_finish(z, p.e, p.beta, &acc)
}

/// The reserved cube points in the order of their columns.
pub fn reserved_points(mu: u32) -> Vec<usize> {
    let f = (1usize << mu) - 1;
    let mut out = Vec::with_capacity(2 * mu as usize);
    out.push(0);
    out.push(f);
    let mut j = 1;
    while j < mu {
        let u = 1usize << (mu - j);
        out.push(u);
        out.push(f - u);
        j += 1;
    }
    out
}

/// <a, b> over K on the first len entries.
fn kv_dot(z: &Zq, p: &ParamsA, a: &[Vec<u64>], b: &[Vec<u64>], len: usize) -> Vec<u64> {
    let mut acc = kacc_new(p.e, len);
    kacc_mac(z, &mut acc, a, &window(b, 0, len));
    kv_sum(z, &kacc_finish(z, p.e, p.beta, &acc))
}

/// <a(r), V_low>.
fn final_value(z: &Zq, p: &ParamsA, eq: &[Vec<u64>], sl: &[usize], a: &[Vec<u64>], v: &[Vec<u64>]) -> Vec<u64> {
    let rows = kv_dot(z, p, &mix_rows(z, p, &picks(eq, sl), a), v, p.k);
    let units = kv_dot(z, p, &picks(eq, &reserved_points(p.mu)), v, 2 * p.mu as usize);
    vadd(z, &rows, &units)
}

/// The form a and the target for the challenges of rounds 1 and 2.
fn claim(z: &Zq, t: &Ntt, p: &ParamsA, key: &[Vec<Vec<u64>>], st: &Stmt, h2: &Digest, h3: &Digest, zv: &[u64]) -> Option<(Vec<Vec<u64>>, Vec<u64>)> {
    let Some(gam) = batching(z, p, h3) else { return None };
    let r1 = expand_r(&p.decs, h2, 0, &p.p1);
    let r2 = expand_r(&p.decs, h2, 1, &p.p2);
    let g = pull_back(z, p, &r1, &r2, &gam);
    Some((form(z, t, p, key, st, &g, &gam), target(z, p, &st.ct, &g, &gam, zv)))
}

/// Word offsets of the sections after C.
pub struct Layout {
    pub z1: usize,
    pub z2: usize,
    pub s: usize,
    pub v: usize,
    pub nonce: usize,
    pub sibs: usize,
}

pub fn layout(z: &Zq, p: &ParamsA) -> Layout {
    let d = &p.decs;
    let z1 = HW + packed_words(z.bits, d.eta * d.d1);
    let z2 = z1 + packed_words(p.p1.zb, p.p1.rows);
    let s = z2 + packed_words(p.p2.zb, p.p2.rows);
    let v = s + p.mu as usize * packed_words(z.bits, 2 * p.e);
    let nonce = v + packed_words(z.bits, p.e * d.d1);
    Layout { z1, z2, s, v, nonce, sibs: nonce + 1 + packed_words(z.bits, d.ell * d.nopen) }
}

fn read_zs(z: &Zq, p: &ParamsA, pf: &[u64], l: &Layout) -> Option<Vec<u64>> {
    let Some(mut zv) = read_z(z, &p.p1, pf, l.z1) else { return None };
    let Some(z2) = read_z(z, &p.p2, pf, l.z2) else { return None };
    zv.extend_from_slice(&z2);
    Some(zv)
}

/// Checks a proof. Cheap tests come first; R is expanded only after the openings match the root.
pub fn verify_a(z: &Zq, t: &Ntt, p: &ParamsA, key: &[Vec<Vec<u64>>], st: &Stmt, h0: &Digest, pf: &[u64]) -> bool {
    let d = &p.decs;
    let l = layout(z, p);
    if pf.len() < l.sibs {
        return false;
    }
    let Some(zv) = read_zs(z, p, pf, &l) else { return false };
    let h1 = absorb_root(d, h0, pf);
    let h2 = absorb(d, 0, &h1, &pf[HW..l.z1]);
    let h3 = absorb(d, 1, &h2, &pf[l.z1..l.s]);
    let Some((ms, rs, h4)) = read_rounds(z, p, pf, l.s, &h3) else { return false };
    let h5 = absorb(d, 2 + p.mu as usize, &h4, &pf[l.v..l.nonce]);
    let Some(o) = read_opened(z, d, pf, l.nonce, &h1, &h5) else { return false };
    let Some(vf) = unpack(z.bits, p.e * d.d1, z.q, pf, l.v) else { return false };
    let v = cut(&vf, 0, p.e, d.d1);
    let sl = slots(p.mu, p.m);
    let eq = eq_table(z, p, &rs);
    if !openings_ok(z, p, &o, &eq, &sl, &v, pf, l.sibs) {
        return false;
    }
    let Some((a, tv)) = claim(z, t, p, key, st, &h2, &h3, &zv) else { return false };
    same(&final_value(z, p, &eq, &sl, &a, &v), &chain(z, p, tv, &ms, &rs))
}
