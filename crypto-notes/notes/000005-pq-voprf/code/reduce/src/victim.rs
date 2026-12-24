//! The victim of password guessing, with clients that know only the length of the password.

use crate::act::{Act, Msg};
use crate::books::member;
use crate::dummy::{accepts, blind, load, pick, prepare, reference, stored, vet, Dummy};
use crate::layer::{down, not_coins, num, reply, with_outs};
use crate::trie::{get, set, Trie};
use alloc::vec::Vec;
use sylvanite_core::keygen::Key;
use sylvanite_core::params::MAX_BLIND_ATTEMPTS;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::phash::Tweak;

pub struct Held {
    pub pw: Option<Vec<u8>>,
    /// Client keys by the number of the call that loaded them, the number of such calls (refused ones too), and the references that were validated.
    pub keys: Trie<Key>,
    pub loads: u128,
    pub valid: Trie<bool>,
    /// Sessions by number; None after Finalize.
    pub sessions: Trie<Option<Dummy>>,
    pub starts: u128,
}

pub enum VictimPhase {
    Fresh,
    Ready(Held),
    Called(Held, u8, Msg),
    Passing(Held),
    /// The call, the tag value and the number of failed attempts.
    Trying(Held, Msg, Tweak, u32),
    Picked(Held, Msg, Vec<u32>),
}

/// False for the strings of Blind's coin streams and for calls of H2.
pub fn shared(b: &[u8]) -> bool {
    not_coins(b) && !(b.len() >= 8 && b.len() < 0x8000_0000 && b[4] == 2)
}

pub fn byte(x: u8) -> Vec<u8> {
    let mut l = Vec::new();
    l.push(x);
    l
}

fn nothing(s: Held) -> (VictimPhase, Act) {
    (VictimPhase::Ready(s), Act::Return(reply(Vec::new(), None, None, false)))
}

/// m, then n copies of x.
fn copies(m0: Msg, x: &[u8], n: usize) -> Msg {
    let mut m = m0;
    let mut i = 0;
    while i < n {
        m.push(x.to_vec());
        i += 1;
    }
    m
}

/// The call of the servers for steal (12), watch (13) or start (14).
pub fn on_password(cx: &Ctx, op: u8, msg: &Msg, x: &[u8]) -> Msg {
    if op == 12 {
        copies(down(6, msg, 0), x, 1)
    } else if op == 13 {
        let mut m = down(8, msg, 0);
        m.push(byte(0));
        copies(m, x, cx.s.n_main)
    } else {
        copies(down(9, msg, 0), x, cx.s.n_main)
    }
}

fn uses(cx: &Ctx, s: Held, op: u8, msg: &Msg) -> (VictimPhase, Act) {
    match &s.pw {
        Some(x) => {
            let m = on_password(cx, op, msg, x);
            (VictimPhase::Passing(s), Act::Ask(m))
        }
        None => nothing(s),
    }
}

fn enrol(s: Held, msg: &Msg) -> (VictimPhase, Act) {
    if s.pw.is_some() {
        nothing(s)
    } else {
        let pw = Some(msg[0].clone());
        nothing(Held { pw, keys: s.keys, loads: s.loads, valid: s.valid, sessions: s.sessions, starts: s.starts })
    }
}

fn refused(s: Held, leak: Vec<u8>) -> (VictimPhase, Act) {
    let t = Held { pw: s.pw, keys: s.keys, loads: s.loads + 1, valid: s.valid, sessions: s.sessions, starts: s.starts };
    (VictimPhase::Ready(t), Act::Return(reply(leak, None, None, false)))
}

/// Keeps the key. Its reference is valid: it was checked now or before.
fn loaded(cx: &Ctx, s: Held, k: Option<Key>) -> (VictimPhase, Act) {
    match k {
        Some(key) => {
            let r = reference(cx, &key.kid);
            let valid = set(s.valid, r.clone(), true);
            let keys = set(s.keys, num(s.loads), key);
            let t = Held { pw: s.pw, keys, loads: s.loads + 1, valid, sessions: s.sessions, starts: s.starts };
            (VictimPhase::Ready(t), Act::Return(reply(byte(0), Some(r), None, false)))
        }
        None => refused(s, byte(0)),
    }
}

fn full(cx: &Ctx, msg: &Msg) -> Option<Key> {
    if msg.len() < 2 { load(cx, &msg[0]) } else { vet(cx, &msg[0], &msg[1]) }
}

fn short(cx: &Ctx, s: Held, msg: &Msg) -> (VictimPhase, Act) {
    if member(&s.valid, &msg[1]) {
        let k = stored(cx, &msg[0], &msg[1]);
        loaded(cx, s, k)
    } else {
        refused(s, Vec::new())
    }
}

fn unstarted(s: Held, leak: Vec<u8>) -> (VictimPhase, Act) {
    let t = Held { pw: s.pw, keys: s.keys, loads: s.loads, valid: s.valid, sessions: s.sessions, starts: s.starts + 1 };
    (VictimPhase::Ready(t), Act::Return(reply(leak, None, None, false)))
}

pub fn inputs(cx: &Ctx, pw: &Option<Vec<u8>>) -> Msg {
    match pw {
        Some(x) => copies(Vec::new(), x, cx.s.n_main),
        None => copies(Vec::new(), &[], cx.s.n_main),
    }
}

/// None: no such key. Else the tag value, if Blind goes on.
fn prepared(cx: &Ctx, s: &Held, msg: &Msg) -> Option<Option<Tweak>> {
    match get(&s.keys, &msg[0]) {
        Some(k) => Some(prepare(cx, k, &msg[1], &inputs(cx, &s.pw), 0)),
        None => None,
    }
}

fn start(cx: &Ctx, s: Held, msg: Msg) -> (VictimPhase, Act) {
    match prepared(cx, &s, &msg) {
        Some(Some(tw)) => (VictimPhase::Trying(s, msg, tw, 0), Act::Draw(0, true)),
        Some(None) => unstarted(s, byte(0)),
        None => unstarted(s, Vec::new()),
    }
}

fn attempt(cx: &Ctx, s: &Held, msg: &Msg, tw: &Tweak) -> Option<(Vec<u8>, Dummy)> {
    match get(&s.keys, &msg[0]) {
        Some(k) => blind(cx, k, &msg[1], tw),
        None => None,
    }
}

fn trying(cx: &Ctx, s: Held, msg: Msg, tw: Tweak, a: u32) -> (VictimPhase, Act) {
    match attempt(cx, &s, &msg, &tw) {
        Some((req, d)) => {
            let sessions = set(s.sessions, num(s.starts), Some(d));
            let t = Held { pw: s.pw, keys: s.keys, loads: s.loads, valid: s.valid, sessions, starts: s.starts + 1 };
            (VictimPhase::Ready(t), Act::Return(reply(byte((a + 1) as u8), Some(req), None, false)))
        }
        None => {
            if a + 1 < MAX_BLIND_ATTEMPTS {
                (VictimPhase::Trying(s, msg, tw, a + 1), Act::Draw(0, true))
            } else {
                unstarted(s, byte((a + 1) as u8))
            }
        }
    }
}

/// 0: no such session. 1: it is spent. 2: it is open.
fn status(s: &Held, j: &[u8]) -> u8 {
    match get(&s.sessions, j) {
        Some(o) => {
            if o.is_some() { 2 } else { 1 }
        }
        None => 0,
    }
}

fn finish(cx: &Ctx, s: Held, msg: Msg) -> (VictimPhase, Act) {
    let x = status(&s, &msg[0]);
    if x == 0 {
        nothing(s)
    } else if x == 1 {
        (VictimPhase::Ready(s), Act::Return(reply(byte(0), None, None, false)))
    } else {
        (VictimPhase::Picked(s, msg, pick(cx)), Act::Draw(0, true))
    }
}

fn verdict(cx: &Ctx, s: &Held, msg: &Msg, src: Vec<u32>) -> bool {
    match get(&s.sessions, &msg[0]) {
        Some(Some(d)) => accepts(cx, d, src, &msg[1]),
        _ => false,
    }
}

fn picked(cx: &Ctx, s: Held, msg: Msg, src: Vec<u32>) -> (VictimPhase, Act) {
    let ok = verdict(cx, &s, &msg, src);
    let sessions = set(s.sessions, msg[0].clone(), None);
    let t = Held { pw: s.pw, keys: s.keys, loads: s.loads, valid: s.valid, sessions, starts: s.starts };
    let m = reply(byte(0), None, None, false);
    if ok { (VictimPhase::Ready(t), Act::Return(with_outs(m, &[]))) } else { (VictimPhase::Ready(t), Act::Return(m)) }
}

/// Calls: up to 10 those of the servers, 11 enrol, 12 to 14 on the password, 15 and 16 load, 17 start, 18 finish.
fn ready(cx: &Ctx, s: Held, op: u8, msg: Msg) -> (VictimPhase, Act) {
    if op <= 10 {
        (VictimPhase::Passing(s), Act::Ask(down(op, &msg, 0)))
    } else if op == 11 {
        enrol(s, &msg)
    } else if op <= 14 {
        uses(cx, s, op, &msg)
    } else if op == 15 {
        let k = full(cx, &msg);
        loaded(cx, s, k)
    } else if op == 16 {
        short(cx, s, &msg)
    } else if op == 17 {
        start(cx, s, msg)
    } else if op == 18 {
        finish(cx, s, msg)
    } else {
        (VictimPhase::Ready(s), Act::Return(Vec::new()))
    }
}

/// Every step that hashes is routed.
pub fn step(cx: &Ctx, p: VictimPhase, op: u8, msg: Msg, _w: Vec<u64>) -> (VictimPhase, Act) {
    match p {
        VictimPhase::Fresh => {
            let s = Held { pw: None, keys: Trie::Empty, loads: 0, valid: Trie::Empty, sessions: Trie::Empty, starts: 0 };
            (VictimPhase::Ready(s), Act::Return(Vec::new()))
        }
        VictimPhase::Ready(s) => (VictimPhase::Called(s, op, msg), Act::Draw(0, true)),
        VictimPhase::Called(s, o, m) => ready(cx, s, o, m),
        VictimPhase::Passing(s) => (VictimPhase::Ready(s), Act::Return(msg)),
        VictimPhase::Trying(s, m, tw, a) => trying(cx, s, m, tw, a),
        VictimPhase::Picked(s, m, src) => picked(cx, s, m, src),
    }
}
