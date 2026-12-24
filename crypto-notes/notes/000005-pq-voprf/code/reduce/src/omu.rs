//! The three reductions of one-more unforgeability as one state machine.

use crate::act::{Act, Msg};
use crate::keys::{key_b, key_prf, key_uv, symbol, words_b, words_prf, words_uv, Start};
use crate::publish::{publish, try_key, words, Published};
use crate::serve::{begin, close, enter, full, hashed, judge, open, probe, tally, Slots, State, Tally};
use crate::trie::Trie;
use alloc::vec::Vec;
use sylvanite_core::pack::{bytes_to_words, words_to_bytes};
use sylvanite_core::params::MAX_KEYGEN_ATTEMPTS;
use sylvanite_core::params::HW;
use sylvanite_core::params_ctx::{Ctx, F};
use sylvanite_core::wire::digest_at;
use sylvanite_core::xof::{Digest, Shake256};

/// Kind 0: the challenge is A and column col of B. Kind 1: [A^T; B^T] and column col of [U; V - t^-1 k~]. Else: the PRF.
pub struct Conf {
    pub kind: u8,
    pub col: usize,
    /// The constants of the Gaussian sampler.
    pub cs: Vec<u64>,
    pub bits: u32,
}

pub struct Server {
    pub k0: F,
    pub s: State,
    /// The forgery so far: its tag, the count of its inputs, and whether all outputs were right.
    pub tag: Vec<u8>,
    pub count: Tally,
    pub right: bool,
}

pub enum Phase {
    Fresh,
    Given(Vec<u64>),
    Marked(Start, u32),
    Seeded(Start, u32),
    Undone(Start),
    Coins(Start, Vec<Vec<u64>>),
    Putting(Start, Published, usize),
    Ready(Server),
    Asking(Server, Msg, Slots, Msg, Vec<u8>, usize),
    Judging(Server, Vec<u8>, Vec<u8>, Digest, bool),
    Dead,
}

fn one(x: Vec<u8>) -> Msg {
    let mut m = Vec::new();
    m.push(x);
    m
}

/// False is the empty message.
fn verdict(b: bool) -> Act {
    if b { Act::Return(one(Vec::new())) } else { Act::Return(Vec::new()) }
}

fn key_words(cf: &Conf, cx: &Ctx) -> usize {
    if cf.kind == 0 {
        words_b(cx)
    } else if cf.kind == 1 {
        words_uv(cx)
    } else {
        words_prf(cx)
    }
}

fn key(cf: &Conf, cx: &Ctx, x: &[u64], c: &[u64]) -> Start {
    if cf.kind == 0 {
        let o = cx.s.n * cx.s.n * cx.s.deg;
        key_b(cx, &x[0..o], &x[o..x.len()], cf.col, c)
    } else if cf.kind == 1 {
        let o = (cx.s.n + cx.s.m) * cx.s.n * cx.s.deg;
        key_uv(cx, &x[0..o], &x[o..x.len()], cf.col, c)
    } else {
        key_prf(cx, c)
    }
}

fn seeded(cx: &Ctx, st: Start, left: u32, w: &[u64]) -> (Phase, Act) {
    if try_key(cx, w) {
        (Phase::Undone(st), Act::Undo)
    } else if left > 1 {
        (Phase::Marked(st, left - 1), Act::Mark)
    } else {
        (Phase::Dead, Act::Return(Vec::new()))
    }
}

fn putting(st: Start, p: Published, i: usize) -> (Phase, Act) {
    if i < p.entries.len() {
        let a = Act::Put(p.entries[i].0.clone(), p.entries[i].1);
        (Phase::Putting(st, p, i + 1), a)
    } else {
        let count = Tally { ok: false, left: 0, inputs: Trie::Empty };
        let sv = Server { k0: st.k0, s: begin(p.key, &st.k1), tag: Vec::new(), count, right: true };
        (Phase::Ready(sv), Act::Return(one(p.pk)))
    }
}

fn coins(cf: &Conf, cx: &Ctx, st: Start, c0: Vec<Vec<u64>>, w: Vec<u64>) -> (Phase, Act) {
    let mut c = c0;
    c.push(w);
    if c.len() < 5 {
        let n = words(cx, &cf.cs)[c.len()];
        (Phase::Coins(st, c), Act::Draw(n, false))
    } else {
        match publish(cx, &st, &cf.cs, cf.bits, &c[0], &c[1], &c[2], &c[3], &c[4]) {
            Some(p) => putting(st, p, 0),
            None => (Phase::Dead, Act::Return(Vec::new())),
        }
    }
}

/// The symbol oracle at x.
fn ask(cf: &Conf, cx: &Ctx, k0: &F, x: &[u8]) -> Act {
    if cf.kind > 1 { Act::Ask(one(x.to_vec())) } else { Act::Echo(one(symbol(cx, k0, x))) }
}

fn on_hash(cx: &Ctx, sv: Server, b: &[u8]) -> (Phase, Act) {
    let mut h = Shake256::new();
    h.absorb(b);
    let v = h.block();
    let mut out = Vec::new();
    words_to_bytes(&v, &mut out);
    let s = hashed(cx, sv.s, b, &v);
    (Phase::Ready(Server { k0: sv.k0, s, tag: sv.tag, count: sv.count, right: sv.right }), Act::Return(one(out)))
}

/// Asks for symbol j, or answers the request msg = [tag, request].
pub fn asking(cf: &Conf, cx: &Ctx, sv: Server, msg: Msg, sl: Slots, pts: Msg, ans: Vec<u8>, j: usize) -> (Phase, Act) {
    if j < pts.len() {
        let a = ask(cf, cx, &sv.k0, &pts[j]);
        (Phase::Asking(sv, msg, sl, pts, ans, j + 1), a)
    } else {
        let (s, y) = close(cx, sv.s, &msg[0], &msg[1], sl, &ans);
        (Phase::Ready(Server { k0: sv.k0, s, tag: sv.tag, count: sv.count, right: sv.right }), Act::Return(one(y)))
    }
}

fn on_eval(cf: &Conf, cx: &Ctx, sv: Server, msg: Msg) -> (Phase, Act) {
    match open(cx, &sv.s, &msg[0], &msg[1]) {
        Some((sl, pts)) => asking(cf, cx, sv, msg, sl, pts, Vec::new(), 0),
        None => (Phase::Ready(sv), Act::Return(Vec::new())),
    }
}

/// The result b of a test; last says that it is of a pair of the forgery.
fn judged(sv: Server, b: bool, last: bool) -> (Phase, Act) {
    let right = if b { sv.right } else if last { false } else { sv.right };
    (Phase::Ready(Server { k0: sv.k0, s: sv.s, tag: sv.tag, count: sv.count, right }), verdict(b))
}

fn test(cf: &Conf, cx: &Ctx, sv: Server, info: Vec<u8>, input: &[u8], out: &[u8], last: bool) -> (Phase, Act) {
    let Some(w) = bytes_to_words(out) else { return judged(sv, false, last) };
    match probe(cx, &sv.s, &info, input) {
        Some(x) => {
            let a = ask(cf, cx, &sv.k0, &x);
            (Phase::Judging(sv, info, input.to_vec(), digest_at(&w), last), a)
        }
        None => judged(sv, false, last),
    }
}

fn on_pair(cf: &Conf, cx: &Ctx, sv: Server, msg: &Msg) -> (Phase, Act) {
    let count = enter(sv.count, &msg[0]);
    let ok = count.ok;
    let sv1 = Server { k0: sv.k0, s: sv.s, tag: sv.tag, count, right: sv.right };
    if ok {
        let info = sv1.tag.clone();
        test(cf, cx, sv1, info, &msg[0], &msg[1], true)
    } else {
        (Phase::Ready(sv1), Act::Return(Vec::new()))
    }
}

/// Calls: 1 hash, 2 blind evaluation, 3 test. The forgery: 4 its tag, 5 a pair, any other number its end.
fn ready(cf: &Conf, cx: &Ctx, sv: Server, op: u8, msg: Msg) -> (Phase, Act) {
    if op == 1 {
        on_hash(cx, sv, &msg[0])
    } else if op == 2 {
        on_eval(cf, cx, sv, msg)
    } else if op == 3 {
        test(cf, cx, sv, msg[0].clone(), &msg[1], &msg[2], false)
    } else if op == 4 {
        let count = tally(cx, &sv.s, &msg[0]);
        (Phase::Ready(Server { k0: sv.k0, s: sv.s, tag: msg[0].clone(), count, right: true }), Act::Return(Vec::new()))
    } else if op == 5 {
        on_pair(cf, cx, sv, &msg)
    } else {
        let b = full(&sv.count) && sv.right;
        (Phase::Ready(sv), verdict(b))
    }
}

/// One step on the input (op, msg, w). The first input is the challenge in w.
pub fn step(cf: &Conf, cx: &Ctx, s: Phase, op: u8, msg: Msg, w: Vec<u64>) -> (Phase, Act) {
    match s {
        Phase::Fresh => (Phase::Given(w), Act::Draw(key_words(cf, cx), false)),
        Phase::Given(x) => (Phase::Marked(key(cf, cx, &x, &w), MAX_KEYGEN_ATTEMPTS), Act::Mark),
        Phase::Marked(st, left) => (Phase::Seeded(st, left), Act::Draw(HW, true)),
        Phase::Seeded(st, left) => seeded(cx, st, left, &w),
        Phase::Undone(st) => (Phase::Coins(st, Vec::new()), Act::Draw(words(cx, &cf.cs)[0], false)),
        Phase::Coins(st, c) => coins(cf, cx, st, c, w),
        Phase::Putting(st, p, i) => putting(st, p, i),
        Phase::Ready(sv) => ready(cf, cx, sv, op, msg),
        Phase::Asking(sv, req, sl, pts, ans0, j) => {
            let mut ans = ans0;
            ans.extend_from_slice(&msg[0]);
            asking(cf, cx, sv, req, sl, pts, ans, j)
        }
        Phase::Judging(sv, info, input, out, last) => {
            let b = judge(cx, &sv.s, &info, &input, &msg[0], &out);
            judged(sv, b, last)
        }
        Phase::Dead => (Phase::Dead, Act::Return(Vec::new())),
    }
}
