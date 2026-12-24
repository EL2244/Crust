//! The server without its secret key. A symbol oracle maps enc(x) to enc(chi(k_0 + x)).

use crate::extract::{extract, note, Index};
use crate::table::Block;
use crate::trie::{get, set, Trie};
use alloc::vec::Vec;
use sylvanite_core::keygen::Key;
use sylvanite_core::nizk::{offsets, pointwise};
use sylvanite_core::nizk_decs::{absorb_root, gamma_rows};
use sylvanite_core::nizk_stmt::forward;
use sylvanite_core::nizk_vec::{cut, vscale, vsub};
use sylvanite_core::pack::{bytes_to_words, unpack, words_to_bytes};
use sylvanite_core::params::MAX_INPUT_LEN;
use sylvanite_core::params::HW;
use sylvanite_core::params_ctx::{Ctx, F};
use sylvanite_core::phash::{check, output, point, statement, tweak, Tweak};
use sylvanite_core::server::verify_request;
use sylvanite_core::wire::{ct_words, digest_at, digest_eq, get_fps, put_fp, put_fps};
use sylvanite_core::xof::Digest;

/// The multipliers and offsets of the slots of a request.
pub struct Slots {
    pub mu: Vec<F>,
    pub gamma: Vec<F>,
}

pub struct State {
    pub key: Key,
    pub k1: F,
    pub index: Index,
    /// By ct | tag.
    pub seen: Trie<Slots>,
    /// Answered requests, by tag.
    pub cnt: Trie<u128>,
}

pub fn begin(key: Key, k1: &F) -> State {
    State { key, k1: *k1, index: Trie::Empty, seen: Trie::Empty, cnt: Trie::Empty }
}

/// After a hash call of the adversary.
pub fn hashed(cx: &Ctx, s: State, b: &[u8], v: &Block) -> State {
    State { key: s.key, k1: s.k1, index: note(&cx.rg.zq, &cx.pa.decs, s.index, b, v), seen: s.seen, cnt: s.cnt }
}

/// The first block of beta, ciphertext by ciphertext.
fn first_blocks(cx: &Ctx, w: &[u64]) -> Vec<u64> {
    let o = cx.s.cts * cx.len_n();
    let lb = cx.len_beta();
    let lm = cx.len_m();
    let mut out = Vec::new();
    let mut g = 0;
    while g < cx.s.cts {
        let at = o + g * lb;
        out.extend_from_slice(&w[at..at + lm]);
        g += 1;
    }
    out
}

/// The slots that the witness w gives for the ciphertext (u, v).
pub fn slots_of(cx: &Ctx, key: &Key, tw: &Tweak, u: &[u64], v: &[u64], w: &[u64]) -> Slots {
    let z = &cx.rg.zq;
    let p = &cx.pa;
    let x0 = pointwise(z, &tw.hh, &cx.tinv);
    let x1 = vscale(z, &cx.tinv, z.q - 1);
    let ct = offsets(z, &cx.rg.ntt, p, &cx.th, u, v);
    let ev = vsub(z, &ct, &forward(z, &cx.rg.ntt, &p.shape, &key.mx, &x0, &x1, w));
    let lr = cx.s.cts * cx.len_n();
    let lw = cx.s.cts * cx.len_m();
    Slots { mu: cx.slots(&z.vcentre(&first_blocks(cx, w))), gamma: cx.slots(&z.vcentre(&ev[lr..lr + lw])) }
}

/// Extraction from an accepted request.
fn witness(cx: &Ctx, s: &State, info: &[u8], tw: &Tweak, req: &[u8], u: &[u64], v: &[u64]) -> Option<Slots> {
    let z = &cx.rg.zq;
    let d = &cx.pa.decs;
    let nw = ct_words(cx);
    let Some(pf) = bytes_to_words(&req[8 * nw..req.len()]) else { return None };
    let h0 = statement(cx, &s.key.kid, info, tw, &req[0..8 * nw]);
    let Some(gm) = gamma_rows(z, d, &absorb_root(d, &h0, &pf)) else { return None };
    let Some(c) = unpack(z.bits, d.eta * d.d1, z.q, &pf, HW) else { return None };
    let w = extract(z, &cx.pa, &s.index, &digest_at(&pf), &gm, &cut(&c, 0, d.eta, d.d1));
    Some(slots_of(cx, &s.key, tw, u, v, &w[0..cx.pa.nw]))
}

pub fn seen_key(cx: &Ctx, info: &[u8], req: &[u8]) -> Vec<u8> {
    let mut k = req[0..8 * ct_words(cx)].to_vec();
    k.extend_from_slice(info);
    k
}

fn encoded(cx: &Ctx, x: &F) -> Vec<u8> {
    let mut out = Vec::new();
    put_fp(cx, x, &mut out);
    out
}

/// enc(gamma_j / mu_j + shift) for every slot, with x / 0 = 0.
pub fn points(cx: &Ctx, sl: &Slots, shift: &F) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut j = 0;
    while j < sl.mu.len() {
        out.push(encoded(cx, &cx.fc.add(&cx.fc.mul(&sl.gamma[j], &cx.fc.inv(&sl.mu[j])), shift)));
        j += 1;
    }
    out
}

/// First half of a blind evaluation: the slots, and the points at which to ask the symbol oracle. None: refused.
pub fn open(cx: &Ctx, s: &State, info: &[u8], req: &[u8]) -> Option<(Slots, Vec<Vec<u8>>)> {
    if info.len() >= MAX_INPUT_LEN {
        return None;
    }
    let Some((u, v)) = verify_request(cx, &s.key, info, req) else { return None };
    let Ok(tw) = tweak(cx, &s.key.kid, info) else { return None };
    let shift = cx.fc.mul(&tw.h, &s.k1);
    match get(&s.seen, &seen_key(cx, info, req)) {
        Some(sl) => {
            let pts = points(cx, sl, &shift);
            Some((Slots { mu: sl.mu.clone(), gamma: sl.gamma.clone() }, pts))
        }
        None => {
            let Some(sl) = witness(cx, s, info, &tw, req, &u, &v) else { return None };
            let pts = points(cx, &sl, &shift);
            Some((sl, pts))
        }
    }
}

/// chi(gamma_j) if mu_j = 0, else chi(mu_j) a_j.
fn symbols(cx: &Ctx, sl: &Slots, a: &[F]) -> Vec<F> {
    let mut out = Vec::new();
    let mut j = 0;
    while j < a.len() {
        if cx.fc.is_zero(&sl.mu[j]) == 1 {
            out.push(cx.chi(&sl.gamma[j]));
        } else {
            out.push(cx.fc.mul(&cx.chi(&sl.mu[j]), &a[j]));
        }
        j += 1;
    }
    out
}

fn reply(cx: &Ctx, kid: &Digest, info: &[u8], ct: &[u8], c: &[F]) -> Vec<u8> {
    let mut y = Vec::new();
    put_fps(cx, &c[0..cx.s.n_main], &mut y);
    if cx.s.slots > cx.s.n_main {
        let mut yz = y.clone();
        put_fps(cx, &cx.folds(c), &mut yz);
        words_to_bytes(&check(cx, kid, info, ct, &yz), &mut y);
    }
    y
}

fn count(cnt: &Trie<u128>, info: &[u8]) -> u128 {
    match get(cnt, info) {
        Some(n) => *n,
        None => 0,
    }
}

/// Second half: the reply, from the oracle's answers one after another.
pub fn close(cx: &Ctx, s: State, info: &[u8], req: &[u8], sl: Slots, ans: &[u8]) -> (State, Vec<u8>) {
    if info.len() >= MAX_INPUT_LEN {
        return (s, Vec::new());
    }
    let Some(a) = get_fps(cx, ans, cx.s.slots) else { return (s, Vec::new()) };
    let y = reply(cx, &s.key.kid, info, &req[0..8 * ct_words(cx)], &symbols(cx, &sl, &a));
    let n = count(&s.cnt, info) + 1;
    let seen = set(s.seen, seen_key(cx, info, req), sl);
    (State { key: s.key, k1: s.k1, index: s.index, seen, cnt: set(s.cnt, info.to_vec(), n) }, y)
}

/// First half of a test: the point at which to ask the symbol oracle. None: the test fails.
pub fn probe(cx: &Ctx, s: &State, info: &[u8], input: &[u8]) -> Option<Vec<u8>> {
    if info.len() >= MAX_INPUT_LEN || input.len() >= MAX_INPUT_LEN {
        return None;
    }
    let Ok(tw) = tweak(cx, &s.key.kid, info) else { return None };
    let Ok(x) = point(cx, &s.key.kid, info, input) else { return None };
    Some(encoded(cx, &cx.fc.add(&x, &cx.fc.mul(&tw.h, &s.k1))))
}

/// Second half: whether out is the output, given the oracle's answer.
pub fn judge(cx: &Ctx, s: &State, info: &[u8], input: &[u8], ans: &[u8], out: &Digest) -> bool {
    let Some(f) = cx.fc.from_bytes(ans) else { return false };
    cx.fc.is_zero(&f) == 0 && digest_eq(&output(cx, &s.key.kid, info, input, &f), out)
}

/// The test that a forgery has one more distinct input than the answered requests allow.
pub struct Tally {
    pub ok: bool,
    pub left: u128,
    pub inputs: Trie<bool>,
}

pub fn tally(cx: &Ctx, s: &State, info: &[u8]) -> Tally {
    if info.len() >= MAX_INPUT_LEN {
        return Tally { ok: false, left: 0, inputs: Trie::Empty };
    }
    Tally { ok: true, left: count(&s.cnt, info) * (cx.s.n_main as u128) + 1, inputs: Trie::Empty }
}

/// Counts one input.
pub fn enter(t: Tally, input: &[u8]) -> Tally {
    if !t.ok || t.left == 0 || input.len() >= MAX_INPUT_LEN {
        return Tally { ok: false, left: t.left, inputs: t.inputs };
    }
    match get(&t.inputs, input) {
        Some(_) => Tally { ok: false, left: t.left, inputs: t.inputs },
        None => Tally { ok: true, left: t.left - 1, inputs: set(t.inputs, input.to_vec(), true) },
    }
}

pub fn full(t: &Tally) -> bool {
    t.ok && t.left == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use sylvanite_core::nizk_decs::{commit, degree_test, dtag, point_powers};
    use sylvanite_core::nizk_vec::{dots, packed};
    use sylvanite_core::tags::{N_LEAF, N_NODE};
    use sylvanite_core::{keygen, ntt::roots, suites};

    #[test]
    fn the_first_block_of_each_ciphertext() {
        let mut cx = Ctx::new(&suites::V192T);
        cx.s.cts = 3;
        let (n, m) = (cx.len_n() as u64, cx.len_m() as u64);
        let w: Vec<u64> = (0..3 * n + 6 * m).collect();
        let want: Vec<u64> = (0..3).flat_map(|g| 3 * n + 2 * g * m..3 * n + (2 * g + 1) * m).collect();
        assert_eq!(first_blocks(&cx, &w), want);
    }

    /// The rows that were committed, and that pass the degree test under the challenge of this request, are extracted.
    #[test]
    fn the_committed_witness_is_extracted() {
        let cx = Ctx::new(&suites::P192T);
        let (z, d, p) = (&cx.rg.zq, &cx.pa.decs, &cx.pa);
        let pk = keygen::generate(&cx, &[1; HW]).ok().unwrap().0;
        let mut s = begin(keygen::load_short(&cx, &keygen::shorten(&cx, &pk).ok().unwrap()).ok().unwrap(), &cx.fc.zero());
        let rows: Vec<Vec<u64>> = (0..d.nr + d.eta).map(|i| (0..d.d1).map(|j| ((i + j) % 3) as u64).collect()).collect();
        let (tree, n) = (commit(z, d, &roots(z, d.logn as usize, d.psi), &rows), 1 << d.logn);
        for i in 1..n + d.d1 {
            let (mut call, mut answer) = (Vec::new(), [0; 17]);
            if i < n {
                words_to_bytes(&[&[dtag(d, N_NODE, i)], &tree[2 * i][..], &tree[2 * i + 1]].concat(), &mut call);
            } else {
                words_to_bytes(&[vec![dtag(d, N_LEAF, i)], packed(z.bits, &dots(z, &rows, rows.len(), &point_powers(z, d, i - n, d.d1)))].concat(), &mut call);
            }
            answer[..HW].copy_from_slice(&tree[i]);
            s = hashed(&cx, s, &call, &answer);
        }
        let (tw, mut req) = (tweak(&cx, &s.key.kid, b"t").ok().unwrap(), vec![7; 8 * ct_words(&cx)]);
        let gm = gamma_rows(z, d, &absorb_root(d, &statement(&cx, &s.key.kid, b"t", &tw, &req), &tree[1])).unwrap();
        words_to_bytes(&[&tree[1][..], &packed(z.bits, &degree_test(z, d, &gm, &rows))].concat(), &mut req);
        let (u, v) = (vec![0; cx.len_n()], vec![0; cx.len_m()]);
        let w: Vec<u64> = rows[..p.m].iter().flat_map(|r| r[..p.k].to_vec()).collect();
        let (got, want) = (witness(&cx, &s, b"t", &tw, &req, &u, &v).unwrap(), slots_of(&cx, &s.key, &tw, &u, &v, &w[..p.nw]));
        assert!(cx.fc.eq(&got.mu[0], &want.mu[0]) & cx.fc.eq(&got.gamma[0], &want.gamma[0]) == 1 && cx.fc.is_zero(&got.mu[0]) == 0);
    }
}
