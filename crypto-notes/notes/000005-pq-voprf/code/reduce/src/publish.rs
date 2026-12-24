//! A public key with a simulated proof, and the hash values that make it verify.

use sylvanite_core::params::HW;
use crate::draw::{gauss, gauss_words, uniform, WIDE};
use crate::keys::Start;
use crate::table::Block;
use alloc::vec::Vec;
use sylvanite_core::keygen::{attempt, cut_key, expand_key, Key};
use sylvanite_core::nizk::params_pk;
use sylvanite_core::nizk_b::{coins_b, q_polys, rows_b, ParamsB};
use sylvanite_core::nizk_decs::{degree_test, dtag, expand_r, finish, gamma_rows, point_powers, Decs};
use sylvanite_core::nizk_pk::{pk_forms, ParamsPk, PkStmt};
use sylvanite_core::nizk_proj::{z_ok, z_shift, z_unshift};
use sylvanite_core::nizk_vec::{dots, packed};
use sylvanite_core::pack::words_to_bytes;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::phash::{key_id, proof_digest};
use sylvanite_core::suites::COS_T;
use sylvanite_core::tags::{tag, N_ABSORB, N_COINS, N_INIT, N_LEAF, N_NODE, N_QUERY, N_ROOT, SYS_PK, X_A};
use sylvanite_core::transcript::{queries, TRIES};
use sylvanite_core::wire::{digest_at, header, put_body, Body};
use sylvanite_core::xof::{hash2, hash_block, Digest, Stream, Xof};
use sylvanite_core::zq::Zq;

/// A string and the hash value that it is given.
pub type Entry = (Vec<u8>, Block);

pub struct Published {
    pub pk: Vec<u8>,
    pub key: Key,
    pub entries: Vec<Entry>,
}

/// Whether a KeyGen attempt from the HW words of seed succeeds.
pub fn try_key(cx: &Ctx, seed: &[u64]) -> bool {
    match attempt(cx, &digest_at(seed), 0) {
        Some(_) => true,
        None => false,
    }
}

/// Whether an attempt's hash of b goes to the public table: the streams of A, and the calls of the key proof but for its coins.
pub fn is_public(b: &[u8]) -> bool {
    b.len() > 4 && (b[4] == X_A || (b[4] >= SYS_PK && b[4] != (SYS_PK | N_COINS)))
}

fn block_at(c: &[u64], o: usize) -> Block {
    let mut b = [0u64; 17];
    let mut i = 0;
    while i < 17 {
        b[i] = c[o + i];
        i += 1;
    }
    b
}

/// The bytes of tag | x | y.
fn string(tg: u64, x: &[u64], y: &[u64]) -> Vec<u8> {
    let mut out = Vec::new();
    words_to_bytes(&[tg], &mut out);
    words_to_bytes(x, &mut out);
    words_to_bytes(y, &mut out);
    out
}

/// The string tag | x | y with the digest dg in place of the first HW words of its hash.
fn entry(tg: u64, x: &[u64], y: &[u64], dg: &Digest) -> Entry {
    let mut v = hash_block(tg, x, y);
    v[0..HW].copy_from_slice(dg);
    (string(tg, x, y), v)
}

fn complete(x: &mut Stream, out: &mut Vec<u64>) {
    while out.len() % 17 != 0 {
        out.push(x.word());
    }
}

/// The blocks of stream e at rho that the uniform sampler reads, with the accepted values replaced by a.
fn replace(cx: &Ctx, rho: &Digest, e: usize, a: &[u64]) -> Vec<u64> {
    let mask = (1u64 << cx.rg.zq.bits) - 1;
    let mut x = Stream::new(tag(cx.s.id, X_A, 0), rho, e as u64);
    let mut out = Vec::new();
    let mut i = 0;
    let mut t = 0;
    while i < a.len() && t < TRIES {
        let w = x.word();
        let low = w & mask;
        if low < cx.s.q {
            out.push(w - low + a[i]);
            i += 1;
            t = 0;
        } else {
            out.push(w);
            t += 1;
        }
    }
    complete(&mut x, &mut out);
    out
}

fn push_blocks(cx: &Ctx, rho: &Digest, e: usize, w: &[u64], out: &mut Vec<Entry>) {
    let mut j = 0;
    while j < w.len() / 17 {
        out.push((string(tag(cx.s.id, X_A, 0), rho, &[e as u64, j as u64]), block_at(w, 17 * j)));
        j += 1;
    }
}

fn push_entry(cx: &Ctx, rho: &Digest, a: &[u64], e: usize, out: &mut Vec<Entry>) {
    let w = replace(cx, rho, e, &a[e * cx.s.deg..(e + 1) * cx.s.deg]);
    push_blocks(cx, rho, e, &w, out);
}

/// Blocks of the streams at rho that expand to a.
fn resample(cx: &Ctx, rho: &Digest, a: &[u64]) -> Vec<Entry> {
    let n = cx.a_entries();
    let mut out = Vec::new();
    let mut e = 0;
    while e < n {
        push_entry(cx, rho, a, e, &mut out);
        e += 1;
    }
    out
}

fn digests(n: usize, c: &[u64]) -> Vec<Digest> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        out.push(digest_at(&c[HW * i..HW * i + HW]));
        i += 1;
    }
    out
}

fn push_nodes(d: &Decs, tree: &[Digest], out: &mut Vec<Entry>) {
    let mut i = 1;
    while i < tree.len() / 2 {
        out.push(entry(dtag(d, N_NODE, i), &tree[2 * i], &tree[2 * i + 1], &tree[i]));
        i += 1;
    }
}

fn push_leaves(z: &Zq, d: &Decs, rows: &[Vec<u64>], pos: &[usize], tree: &[Digest], out: &mut Vec<Entry>) {
    let mut i = 0;
    while i < pos.len() {
        let x = (1usize << d.logn) + pos[i];
        let v = dots(z, rows, rows.len(), &point_powers(z, d, pos[i], d.d1));
        out.push(entry(dtag(d, N_LEAF, x), &packed(z.bits, &v), &[], &tree[x]));
        i += 1;
    }
}

/// The rows of the zero witness, with mask j summing to ts[j].
fn fake_rows(z: &Zq, p: &ParamsB, ts: &[u64], coins: &[u64]) -> Vec<Vec<u64>> {
    let mut rows = rows_b(z, p, &alloc::vec![0u64; p.m * p.k], coins);
    let mut j = 0;
    while j < p.rho {
        let v = z.add(rows[p.decs.nopen + j][0], z.mul(p.kinv, ts[j]));
        rows[p.decs.nopen + j][0] = v;
        j += 1;
    }
    rows
}

/// The simulated key proof for the tree digests and the chain values hs. u is z + 2^(zb-1).
fn simulate(cx: &Ctx, p: &ParamsPk, st: &PkStmt, h0: &Digest, u: &[u64], coins: &[u64], tree: &[Digest], hs: &[Digest], out: &mut Vec<Entry>) -> Option<Vec<u64>> {
    let z = &cx.rg.zq;
    let d = &p.b.decs;
    let Some(gm) = gamma_rows(z, d, &hs[0]) else { return None };
    if !z_ok(p.guard.zb, p.guard.zsq, u) {
        return None;
    }
    let r = expand_r(d, &hs[1], 0, &p.guard);
    let Some((co, ts)) = pk_forms(z, &cx.rg.ntt, p, st, &hs[2], &r, &z_unshift(z, p.guard.zb, u)) else { return None };
    let rows = fake_rows(z, &p.b, &ts, coins);
    let cw = packed(z.bits, &degree_test(z, d, &gm, &rows));
    let zw = packed(p.guard.zb, u);
    let qw = packed(z.bits, &q_polys(z, &p.b, &rows, &co));
    let mut head = tree[1].to_vec();
    head.extend_from_slice(&cw);
    head.extend_from_slice(&zw);
    head.extend_from_slice(&qw);
    let on = head.len();
    let Some(pf) = finish(z, d, &hs[3], &rows, tree, head) else { return None };
    let Some(pos) = queries(dtag(d, N_QUERY, 0), &hs[3], pf[on], d.grind, d.logn, d.ell) else { return None };
    out.push(entry(dtag(d, N_ROOT, 0), h0, &tree[1], &hs[0]));
    out.push(entry(dtag(d, N_ABSORB, 0), &hs[0], &cw, &hs[1]));
    out.push(entry(dtag(d, N_ABSORB, 1), &hs[1], &zw, &hs[2]));
    out.push(entry(dtag(d, N_ABSORB, 2), &hs[2], &qw, &hs[3]));
    push_nodes(d, tree, out);
    push_leaves(z, d, &rows, &pos, tree, out);
    Some(pf)
}

/// The lengths of the five lists of coins.
pub fn words(cx: &Ctx, cs: &[u64]) -> [usize; 5] {
    let p = params_pk(&cx.s, &cx.rg.zq, &COS_T);
    [HW, gauss_words(cs, cx.s.pk.jg), WIDE * coins_b(&p.b), 2 * HW * (1usize << p.b.decs.logn), 4 * HW]
}

/// Coins: the seed of A, the Gaussian's, the prover's, the tree digests by heap index, the four chain values.
pub fn publish(cx: &Ctx, st: &Start, cs: &[u64], b: u32, c0: &[u64], c1: &[u64], c2: &[u64], c3: &[u64], c4: &[u64]) -> Option<Published> {
    let z = &cx.rg.zq;
    let p = params_pk(&cx.s, z, &COS_T);
    let rho = digest_at(c0);
    let body = Body { rho, b: st.b.clone(), u: st.u.clone(), v: st.v.clone() };
    let w = put_body(cx, &body);
    let h0 = hash2(tag(cx.s.id, SYS_PK | N_INIT, 0), &cx.s.pd, &w);
    let u = z_shift(z, p.guard.zb, &z.vfrom_i64(&gauss(cs, b, cx.s.pk.jg, c1)));
    let coins = uniform(z.q, coins_b(&p.b), c2, 0);
    let tree = digests(2 * (1usize << p.b.decs.logn), c3);
    let mut entries = resample(cx, &rho, &st.a);
    let Some(pf) = simulate(cx, &p, &cut_key(cx, &st.a, &body), &h0, &u, &coins, &tree, &digests(4, c4), &mut entries) else { return None };
    let mut pk = header(cx);
    words_to_bytes(&w, &mut pk);
    words_to_bytes(&pf, &mut pk);
    let kid = key_id(cx, &w, &proof_digest(cx, &pf));
    Some(Published { pk, key: expand_key(cx, &kid, st.a.clone(), body), entries })
}

#[cfg(test)]
mod tests {
    use super::*;
    use sylvanite_core::keygen::{attempt_seed, draw, k2};
    use sylvanite_core::suites::P192T;

    /// One word in TRIES is accepted, so that runs of refusals end around the limit.
    #[test]
    fn the_stream_ends_after_so_many_refusals_in_a_row() {
        let mut cx = Ctx::new(&P192T);
        (cx.s.q, cx.rg.zq.bits) = (1, TRIES.ilog2());
        for e in 0..40 * TRIES {
            let mut x = Stream::new(tag(cx.s.id, X_A, 0), &[0; HW], e as u64);
            let (mut want, mut taken, mut last) = (Vec::new(), 0, 0);
            while taken < 2 && want.len() - last < TRIES || want.len() % 17 != 0 {
                let w = x.word();
                let take = taken < 2 && want.len() - last < TRIES && w % TRIES as u64 == 0;
                want.push(w + take as u64);
                (taken, last) = if take { (taken + 1, want.len()) } else { (taken, last) };
            }
            assert!(replace(&cx, &[0; HW], e, &[1, 1]) == want);
        }
    }

    #[test]
    fn the_blocks_expand_to_the_matrix() {
        let mut cx = Ctx::new(&P192T);
        cx.s.n = 2;
        let (a, mask): (Vec<u64>, _) = ((0..4 * cx.s.deg as u64).collect(), (1 << cx.rg.zq.bits) - 1);
        let entries = resample(&cx, &[0; HW], &a);
        for (e, want) in a.chunks(cx.s.deg).enumerate() {
            let blocks = entries.iter().filter(|x| x.0[8 + 8 * HW] == e as u8).flat_map(|x| x.1);
            assert!(blocks.map(|w| w & mask).filter(|&w| w < cx.s.q).take(cx.s.deg).eq(want.iter().copied()));
        }
    }

    #[test]
    fn the_first_attempt_is_tried() {
        let mut cx = Ctx::new(&P192T);
        let pair = |seed| [0, 1].map(|a| draw(&cx, &attempt_seed(&cx, &[seed; HW], a)).unwrap());
        let draws = [pair(1), pair(2), pair(3), pair(4)];
        let parted = |cx: &Ctx| draws.iter().position(|d| !k2(cx, &d[0]) && k2(cx, &d[1]));
        while parted(&cx).is_none() {
            cx.s.lc_sq -= cx.s.lc_sq / 500;
        }
        let seed = [1 + parted(&cx).unwrap() as u64; HW];
        assert!(!try_key(&cx, &seed) && attempt(&cx, &seed, 1).is_some());
    }
}
