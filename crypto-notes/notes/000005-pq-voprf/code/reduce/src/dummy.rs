//! Clients that hold no input, and the server's answers to them, computed from public values.

use alloc::vec::Vec;
use sylvanite_core::client::{attempt, finalize, gaussian_blocks, sources, State};
use sylvanite_core::keygen::{expand_key, load_short, validate, Key};
use sylvanite_core::pack::{bytes_to_words, words_to_bytes};
use sylvanite_core::params::MAX_INPUT_LEN;
use sylvanite_core::params::{HW, REF_LEN};
use sylvanite_core::params_ctx::{Ctx, F};
use sylvanite_core::phash::{tweak, Tweak};
use sylvanite_core::server::{respond, verify_request};
use sylvanite_core::tags::X_W;
use sylvanite_core::wire::{digest_at, Body};
use sylvanite_core::xof::Digest;

/// Keys and requests of so many bytes or more are refused.
pub const CUT: usize = 1048576;

/// A session: the slot values z are those that the server decrypts.
pub struct Dummy {
    pub kid: Digest,
    pub info: Vec<u8>,
    pub ct: Vec<u8>,
    pub z: Vec<F>,
}

pub fn load(cx: &Ctx, pk: &[u8]) -> Option<Key> {
    if pk.len() >= CUT {
        return None;
    }
    match validate(cx, pk) {
        Ok(k) => Some(k),
        Err(_) => None,
    }
}

pub fn reference(cx: &Ctx, kid: &Digest) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(cx.s.id);
    words_to_bytes(kid, &mut out);
    out
}

/// The key, if it is valid and has the reference r.
pub fn vet(cx: &Ctx, pk: &[u8], r: &[u8]) -> Option<Key> {
    let Some(k) = load(cx, pk) else { return None };
    if crate::trie::same(&reference(cx, &k.kid), r) { Some(k) } else { None }
}

/// The key of a short form, if it has the reference r. No proof is checked.
pub fn stored(cx: &Ctx, sh: &[u8], r: &[u8]) -> Option<Key> {
    match load_short(cx, sh) {
        Ok(k) => {
            if crate::trie::same(&reference(cx, &k.kid), r) { Some(k) } else { None }
        }
        Err(_) => None,
    }
}

pub fn short(m: &[Vec<u8>], o: usize) -> bool {
    let mut ok = true;
    let mut i = o;
    while i < m.len() {
        if m[i].len() >= MAX_INPUT_LEN {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// What Blind checks before its first attempt. Only the lengths of the inputs m[o..] are read.
pub fn prepare(cx: &Ctx, key: &Key, info: &[u8], m: &[Vec<u8>], o: usize) -> Option<Tweak> {
    if m.len() - o != cx.s.n_main || !short(m, o) {
        return None;
    }
    match tweak(cx, &key.kid, info) {
        Ok(tw) => Some(tw),
        Err(_) => None,
    }
}

/// A copy of the key.
pub fn renew(cx: &Ctx, key: &Key) -> Key {
    let body = Body { rho: key.body.rho, b: key.body.b.clone(), u: key.body.u.clone(), v: key.body.v.clone() };
    expand_key(cx, &key.kid, key.a.clone(), body)
}

/// One attempt of Blind with a dummy in every slot. Its seed is zero, so the caller answers its streams from a private table.
pub fn blind(cx: &Ctx, key: &Key, info: &[u8], tw: &Tweak) -> Option<(Vec<u8>, Dummy)> {
    let sigma = [0u64; HW];
    let k = renew(cx, key);
    let xinv = alloc::vec![cx.fc.zero(); cx.s.n_main];
    let Some(x) = attempt(cx, &k, info, tw, &xinv, &sigma) else { return None };
    let z = cx.slots(&gaussian_blocks(cx, &cx.s.lad_w, X_W, &sigma, cx.len_m()));
    let mut req = x.ct.clone();
    words_to_bytes(&x.proof, &mut req);
    Some((req, Dummy { kid: key.kid, info: info.to_vec(), ct: x.ct, z }))
}

/// The server's response.
pub fn answer(cx: &Ctx, d: &Dummy) -> Vec<u8> {
    respond(cx, &d.kid, &d.info, &d.ct, &d.z)
}

/// A selector for the check slots. Its seed is zero, so the caller answers its stream from a private table.
pub fn pick(cx: &Ctx) -> Vec<u32> {
    sources(cx, &[0u64; HW])
}

/// The client's verdict for the selector src.
pub fn accepts(cx: &Ctx, d: &Dummy, src: Vec<u32>, resp: &[u8]) -> bool {
    let inputs = alloc::vec![Vec::new(); cx.s.n_main];
    let st = State { kid: d.kid, info: d.info.clone(), inputs, src, blind: d.z.clone(), ct: d.ct.clone() };
    match finalize(cx, &st, resp) {
        Ok(_) => true,
        Err(_) => false,
    }
}

/// The server's verdict on a request.
pub fn verified(cx: &Ctx, key: &Key, info: &[u8], req: &[u8]) -> bool {
    if req.len() >= CUT {
        return false;
    }
    match verify_request(cx, key, info, req) {
        Some(_) => true,
        None => false,
    }
}

/// The same from the public key.
pub fn again(cx: &Ctx, pk: &[u8], info: &[u8], req: &[u8]) -> bool {
    match load(cx, pk) {
        Some(k) => verified(cx, &k, info, req),
        None => false,
    }
}

/// Whether a direct evaluation under the reference r takes this tag and an input of len bytes.
pub fn permit(cx: &Ctx, r: &[u8], info: &[u8], len: usize) -> bool {
    if r.len() != REF_LEN || r[0] != cx.s.id || len >= MAX_INPUT_LEN {
        return false;
    }
    let Some(w) = bytes_to_words(&r[1..REF_LEN]) else { return false };
    match tweak(cx, &digest_at(&w), info) {
        Ok(_) => true,
        Err(_) => false,
    }
}
