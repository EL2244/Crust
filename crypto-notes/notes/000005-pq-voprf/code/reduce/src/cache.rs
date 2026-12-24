//! From the one-key game, where a repeated ciphertext counts once, to the game in which every answer counts.

use sylvanite_core::params::DIGEST_BYTES;
use crate::act::{Act, Msg};
use crate::layer::{down, reply};
use crate::trie::{get, set, Trie};
use alloc::vec::Vec;
use sylvanite_core::keygen::{load_short, shorten, Key};
use sylvanite_core::pack::words_to_bytes;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::server::verify_request;
use sylvanite_core::wire::ct_words;

pub struct Held {
    pub key: Key,
    pub pk: Vec<u8>,
    /// The responses given so far, by ct | tag.
    pub seen: Trie<Vec<u8>>,
}

pub enum CachePhase {
    Fresh,
    Ready(Held),
    Waiting(Held, Vec<u8>),
    Checking(Held),
    Dead,
}

fn answer(a: Option<Vec<u8>>, b: Option<Vec<u8>>, ok: bool) -> Act {
    let mut leak = Vec::new();
    leak.push(0);
    Act::Return(reply(leak, a, b, ok))
}

/// The key as a client holds it; its proof is not checked.
fn load(cx: &Ctx, pk: &[u8]) -> Option<Key> {
    let Ok(short) = shorten(cx, pk) else { return None };
    let Ok(key) = load_short(cx, &short) else { return None };
    Some(key)
}

fn start(cx: &Ctx, pk: &[u8]) -> (CachePhase, Act) {
    let Some(key) = load(cx, pk) else { return (CachePhase::Dead, answer(None, None, false)) };
    let mut kref = Vec::new();
    kref.push(cx.s.id);
    words_to_bytes(&key.kid, &mut kref);
    let a = answer(Some(pk.to_vec()), Some(kref), false);
    (CachePhase::Ready(Held { key, pk: pk.to_vec(), seen: Trie::Empty }), a)
}

/// The known response, if the request is accepted.
fn again(cx: &Ctx, h: &Held, y: &Vec<u8>, info: &[u8], req: &[u8]) -> Act {
    match verify_request(cx, &h.key, info, req) {
        Some(_) => answer(Some(y.clone()), None, false),
        None => answer(None, None, false),
    }
}

fn on_eval(cx: &Ctx, h: Held, msg: &Msg) -> (CachePhase, Act) {
    let n = 8 * ct_words(cx);
    if msg[1].len() < n || msg[1].len() >= 1048576 {
        return (CachePhase::Ready(h), answer(None, None, false));
    }
    let mut k = msg[1][0..n].to_vec();
    k.extend_from_slice(&msg[0]);
    match get(&h.seen, &k) {
        Some(y) => {
            let a = again(cx, &h, y, &msg[0], &msg[1]);
            (CachePhase::Ready(h), a)
        }
        None => (CachePhase::Waiting(h, k), Act::Ask(down(2, msg, 0))),
    }
}

/// Calls: 5 blind evaluation, 7 test, else upkeep.
fn ready(cx: &Ctx, h: Held, op: u8, msg: &Msg) -> (CachePhase, Act) {
    if op == 5 {
        on_eval(cx, h, msg)
    } else if op == 7 {
        if msg[2].len() == DIGEST_BYTES {
            (CachePhase::Checking(h), Act::Ask(down(3, msg, 0)))
        } else {
            (CachePhase::Ready(h), answer(None, None, false))
        }
    } else {
        let a = answer(Some(h.pk.clone()), None, false);
        (CachePhase::Ready(h), a)
    }
}

fn answered(h: Held, k: Vec<u8>, msg: &Msg) -> (CachePhase, Act) {
    if msg.len() == 0 {
        (CachePhase::Ready(h), answer(None, None, false))
    } else {
        let seen = set(h.seen, k, msg[0].clone());
        (CachePhase::Ready(Held { key: h.key, pk: h.pk, seen }), answer(Some(msg[0].clone()), None, false))
    }
}

fn advance(cx: &Ctx, s: CachePhase, op: u8, msg: Msg) -> (CachePhase, Act) {
    match s {
        CachePhase::Fresh => start(cx, &msg[0]),
        CachePhase::Ready(h) => ready(cx, h, op, &msg),
        CachePhase::Waiting(h, k) => answered(h, k, &msg),
        CachePhase::Checking(h) => (CachePhase::Ready(h), answer(None, None, msg.len() > 0)),
        CachePhase::Dead => (CachePhase::Dead, answer(None, None, false)),
    }
}

/// One step. The first input is the public key. The parts of the forgery (8) are returned as they are.
pub fn step(cx: &Ctx, s: CachePhase, op: u8, msg: Msg, _w: Vec<u64>) -> (CachePhase, Act) {
    if op == 255 {
        (s, Act::Return(Vec::new()))
    } else if op == 8 {
        (s, Act::Return(msg))
    } else {
        advance(cx, s, op, msg)
    }
}

/// No string is private.
pub fn shared(_b: &[u8]) -> bool {
    true
}
