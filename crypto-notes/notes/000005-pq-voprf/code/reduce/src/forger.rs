//! The forger of lean/Sylvanite/Spec/Final/RedForger.lean as a state machine.

use crate::act::{Act, Msg};
use crate::books::{count, join, member, pair, parse, rand, req_id};
use crate::dummy::{accepts, vet, again, answer, blind, permit, pick, prepare, renew, verified, Dummy};
use crate::layer::{down, has, num, reply, unnum, with_outs};
use crate::trie::{get, same, set, Trie};
use alloc::vec::Vec;
use sylvanite_core::keygen::Key;
use sylvanite_core::pack::words_to_bytes;
use sylvanite_core::params::{MAX_BLIND_ATTEMPTS, MAX_INPUT_LEN};
use sylvanite_core::params::{DIGEST_BYTES, HW};
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::phash::Tweak;
use sylvanite_core::xof::Shake256;

/// The keys made at the start and their numbers by name, how many were given out and which, and the labels used.
pub struct Keys {
    pub made: Trie<Msg>,
    pub names: Trie<Vec<u8>>,
    pub given: u128,
    pub live: Trie<(Vec<u8>, Vec<u8>)>,
    pub labels: Trie<bool>,
}

pub struct Book {
    pub corrupt: Trie<bool>,
    pub seen: Trie<bool>,
    pub cnt: Trie<u128>,
}

pub struct Clients {
    pub started: u128,
    pub sessions: Trie<Option<Dummy>>,
    pub replies: Trie<Vec<u8>>,
}

/// The random function, the points paid for, their number by key and tag, and their pairs of input and output.
pub struct Fun {
    pub table: Trie<Vec<u8>>,
    pub used: Trie<bool>,
    pub paid: Trie<u128>,
    pub found: Trie<Msg>,
}

pub struct St {
    pub keys: Keys,
    pub book: Book,
    pub cl: Clients,
    pub fun: Fun,
    /// The hash query that completes the forgery: key number, tag, input, output and the hash value.
    pub forgery: Option<Msg>,
}

pub enum ForgerPhase {
    Fresh,
    Making(Keys, u128),
    Ready(St),
    Relay(St),
    /// Key number, tag, input, output (the first DIGEST_BYTES of the hash value) and the hash value.
    Checked(St, Msg),
    Patch(St, Vec<u8>, Vec<u8>),
    Evaluated(St, Msg),
    Valued(St, Msg),
    Tested(St, Msg),
    /// The call, whether it is a whole session, its key and tag value, and the attempts made.
    Trying(St, Msg, bool, Key, Tweak, u32),
    Made(St, Msg, bool, Key, u32, Vec<u8>, Dummy),
    /// The call, the answer so far, and the session.
    Picking(St, Msg, Msg, Dummy),
    Closing(St, Msg, Msg, Dummy, Vec<u32>),
    Outs(St, Msg, Msg, Msg, usize),
    Opening(St, Msg),
    Finishing(St, Msg, Vec<u32>),
    Last(St, Msg),
    Rest(St, Vec<u8>, u128),
}

pub fn idle() -> Msg {
    reply(Vec::new(), None, None, false)
}

fn done(s: St, m: Msg) -> (ForgerPhase, Act) {
    (ForgerPhase::Ready(s), Act::Return(m))
}

pub fn one(x: Vec<u8>) -> Msg {
    let mut m = Vec::new();
    m.push(x);
    m
}

pub fn two(x: Vec<u8>, y: Vec<u8>) -> Msg {
    let mut m = one(x);
    m.push(y);
    m
}

/// The leakage of n calls, of which the second made a attempts.
pub fn leak(n: usize, a: u32) -> Vec<u8> {
    let mut l = alloc::vec![0u8; n];
    if n > 1 {
        l[1] = a as u8;
    }
    l
}

fn making(u: u128, k: Keys, n: u128) -> (ForgerPhase, Act) {
    if n < u {
        (ForgerPhase::Making(k, n), Act::Ask(one(alloc::vec![2u8; 1])))
    } else {
        let book = Book { corrupt: Trie::Empty, seen: Trie::Empty, cnt: Trie::Empty };
        let cl = Clients { started: 0, sessions: Trie::Empty, replies: Trie::Empty };
        let fun = Fun { table: Trie::Empty, used: Trie::Empty, paid: Trie::Empty, found: Trie::Empty };
        done(St { keys: k, book, cl, fun, forgery: None }, Vec::new())
    }
}

fn named(names: Trie<Vec<u8>>, n: u128, m: &Msg) -> Trie<Vec<u8>> {
    if has(m, 0) && has(m, 1) {
        match get(&names, &m[3]) {
            Some(_) => names,
            None => set(names, m[3].clone(), num(n)),
        }
    } else {
        names
    }
}

fn made(u: u128, k: Keys, n: u128, m: Msg) -> (ForgerPhase, Act) {
    let names = named(k.names, n, &m);
    making(u, Keys { made: set(k.made, num(n), m), names, given: k.given, live: k.live, labels: k.labels }, n + 1)
}

pub fn hash(b: &[u8]) -> Vec<u8> {
    let mut h = Shake256::new();
    h.absorb(b);
    let mut out = Vec::new();
    words_to_bytes(&h.block(), &mut out);
    out
}

fn on_hash(cx: &Ctx, s: St, b: &[u8]) -> (ForgerPhase, Act) {
    let v = hash(b);
    let Some((r, t, x)) = parse(cx, b) else { return done(s, one(v)) };
    match get(&s.keys.names, &r) {
        Some(i) => {
            let mut m = two(i.clone(), t);
            m.push(x);
            m.push(v[0..DIGEST_BYTES].to_vec());
            let a = down(7, &m, 0);
            m.push(v);
            (ForgerPhase::Checked(s, m), Act::Ask(a))
        }
        None => done(s, one(v)),
    }
}

fn forge(s: St, m: Msg) -> (ForgerPhase, Act) {
    let v = m[4].clone();
    done(St { keys: s.keys, book: s.book, cl: s.cl, fun: s.fun, forgery: Some(m) }, one(v))
}

pub fn pay(f: Fun, p: Vec<u8>, k: &[u8], n: u128, m: &Msg) -> Fun {
    let found = set(f.found, join(&p, &num(n)), two(m[2].clone(), m[3].clone()));
    Fun { table: f.table, used: set(f.used, k.to_vec(), true), paid: set(f.paid, p, n + 1), found }
}

fn is_live(s: &St, i: &[u8]) -> bool {
    match get(&s.keys.live, i) {
        Some(_) => true,
        None => false,
    }
}

fn checked(cx: &Ctx, s: St, m: Msg, ans: &Msg) -> (ForgerPhase, Act) {
    if !has(ans, 3) || m[1].len() >= MAX_INPUT_LEN || m[2].len() >= MAX_INPUT_LEN {
        let v = m[4].clone();
        return done(s, one(v));
    }
    if !is_live(&s, &m[0]) {
        return forge(s, m);
    }
    let p = pair(&m[0], &m[1]);
    let k = join(&p, &m[2]);
    if member(&s.book.corrupt, &m[0]) || member(&s.fun.used, &k) {
        return (ForgerPhase::Patch(s, k, m[4].clone()), Act::Draw(HW, false));
    }
    let n = count(&s.fun.paid, &p);
    if n < count(&s.book.cnt, &p) * (cx.s.n_main as u128) {
        let fun = pay(s.fun, p, &k, n, &m);
        let s1 = St { keys: s.keys, book: s.book, cl: s.cl, fun, forgery: s.forgery };
        (ForgerPhase::Patch(s1, k, m[4].clone()), Act::Draw(HW, false))
    } else {
        forge(s, m)
    }
}

/// The value of the random function at k.
fn value(s: St, k: Vec<u8>, w: &[u64]) -> (St, Vec<u8>) {
    let (table, y) = rand(s.fun.table, k, w);
    let fun = Fun { table, used: s.fun.used, paid: s.fun.paid, found: s.fun.found };
    (St { keys: s.keys, book: s.book, cl: s.cl, fun, forgery: s.forgery }, y)
}

fn patch(s: St, k: Vec<u8>, v: &[u8], w: &[u64]) -> (ForgerPhase, Act) {
    let (s1, y) = value(s, k, w);
    done(s1, one(join(&y, &v[DIGEST_BYTES..v.len()])))
}

pub fn copy(m: &Msg) -> Msg {
    m.clone()
}

pub fn next_key(k: &Keys, fresh: bool) -> Msg {
    if fresh {
        match get(&k.made, &num(k.given)) {
            Some(m) => copy(m),
            None => idle(),
        }
    } else {
        idle()
    }
}

pub fn enliven(live: Trie<(Vec<u8>, Vec<u8>)>, n: u128, r: &Msg) -> Trie<(Vec<u8>, Vec<u8>)> {
    if has(r, 0) && has(r, 1) { set(live, num(n), (r[2].clone(), r[3].clone())) } else { live }
}

pub fn label(labels: Trie<bool>, msg: &Msg) -> (Trie<bool>, bool) {
    if msg.len() == 2 {
        let l = join(&msg[0], &msg[1]);
        let old = member(&labels, &l);
        (set(labels, l, true), !old)
    } else {
        (labels, true)
    }
}

fn on_key(s: St, msg: &Msg) -> (ForgerPhase, Act) {
    let (labels, fresh) = label(s.keys.labels, msg);
    let k = Keys { made: s.keys.made, names: s.keys.names, given: s.keys.given, live: s.keys.live, labels };
    let r = next_key(&k, fresh);
    let live = enliven(k.live, k.given, &r);
    let keys = Keys { made: k.made, names: k.names, given: k.given + 1, live, labels: k.labels };
    done(St { keys, book: s.book, cl: s.cl, fun: s.fun, forgery: s.forgery }, r)
}

fn relay(s: St, op: u8, msg: &Msg) -> (ForgerPhase, Act) {
    if is_live(&s, &msg[0]) { (ForgerPhase::Relay(s), Act::Ask(down(op, msg, 0))) } else { done(s, idle()) }
}

fn on_corrupt(s: St, msg: &Msg) -> (ForgerPhase, Act) {
    if unnum(&msg[0]) >= s.keys.given {
        return relay(s, 3, msg);
    }
    let book = Book { corrupt: set(s.book.corrupt, msg[0].clone(), true), seen: s.book.seen, cnt: s.book.cnt };
    relay(St { keys: s.keys, book, cl: s.cl, fun: s.fun, forgery: s.forgery }, 3, msg)
}

/// Enters an answered request.
fn answered(cx: &Ctx, s: St, msg: &Msg) -> St {
    let p = pair(&msg[0], &msg[1]);
    let k = req_id(cx, &p, &msg[2]);
    if member(&s.book.seen, &k) {
        return s;
    }
    let n = count(&s.book.cnt, &p) + 1;
    let book = Book { corrupt: s.book.corrupt, seen: set(s.book.seen, k, true), cnt: set(s.book.cnt, p, n) };
    St { keys: s.keys, book, cl: s.cl, fun: s.fun, forgery: s.forgery }
}

fn evaluated(cx: &Ctx, s: St, msg: &Msg, ans: Msg) -> (ForgerPhase, Act) {
    if has(&ans, 0) { done(answered(cx, s, msg), ans) } else { done(s, ans) }
}

/// The answer to a request that repeats a simulated one.
fn repeated(cx: &Ctx, s: &St, pk: &[u8], msg: &Msg) -> Option<Msg> {
    match get(&s.cl.replies, &req_id(cx, &pair(&msg[0], &msg[1]), &msg[2])) {
        Some(resp) => {
            if again(cx, pk, &msg[1], &msg[2]) {
                Some(reply(leak(1, 0), Some(resp.clone()), None, false))
            } else {
                Some(reply(leak(1, 0), None, None, false))
            }
        }
        None => None,
    }
}

fn on_eval(cx: &Ctx, s: St, msg: Msg) -> (ForgerPhase, Act) {
    match get(&s.keys.live, &msg[0]) {
        Some(k) => match repeated(cx, &s, &k.0, &msg) {
            Some(ans) => evaluated(cx, s, &msg, ans),
            None => {
                let a = down(5, &msg, 0);
                (ForgerPhase::Evaluated(s, msg), Act::Ask(a))
            }
        },
        None => done(s, idle()),
    }
}

pub fn point(msg: &Msg, j: usize) -> Vec<u8> {
    join(&pair(&msg[0], &msg[1]), &msg[j])
}

fn on_value(cx: &Ctx, s: St, msg: Msg) -> (ForgerPhase, Act) {
    match get(&s.keys.live, &msg[0]) {
        Some(k) => {
            if permit(cx, &k.1, &msg[1], msg[2].len()) {
                (ForgerPhase::Valued(s, msg), Act::Draw(HW, false))
            } else {
                done(s, reply(leak(1, 0), None, None, false))
            }
        }
        None => done(s, idle()),
    }
}

fn valued(s: St, msg: &Msg, w: &[u64]) -> (ForgerPhase, Act) {
    let (s1, y) = value(s, point(msg, 2), w);
    done(s1, reply(leak(1, 0), Some(y), None, false))
}

fn tested(cx: &Ctx, s: St, msg: &Msg, w: &[u64]) -> (ForgerPhase, Act) {
    let (s1, y) = value(s, point(msg, 2), w);
    match get(&s1.keys.live, &msg[0]) {
        Some(k) => {
            let allowed = permit(cx, &k.1, &msg[1], msg[2].len());
            let ok = allowed & same(&y, &msg[3]);
            done(s1, reply(leak(1, 0), None, None, ok))
        }
        None => done(s1, idle()),
    }
}

/// No request was made. A call of start still takes a number.
fn unstarted(s: St, whole: bool, m: Msg) -> (ForgerPhase, Act) {
    if whole {
        done(s, m)
    } else {
        let cl = Clients { started: s.cl.started + 1, sessions: s.cl.sessions, replies: s.cl.replies };
        done(St { keys: s.keys, book: s.book, cl, fun: s.fun, forgery: s.forgery }, m)
    }
}

fn vetted(cx: &Ctx, s: St, msg: Msg, whole: bool, key: Key) -> (ForgerPhase, Act) {
    match prepare(cx, &key, &msg[1], &msg, if whole { 3 } else { 2 }) {
        Some(tw) => (ForgerPhase::Trying(s, msg, whole, key, tw, 0), Act::Draw(0, true)),
        None => unstarted(s, whole, reply(leak(2, 0), None, None, false)),
    }
}

fn on_request(cx: &Ctx, s: St, msg: Msg, whole: bool) -> (ForgerPhase, Act) {
    match get(&s.keys.live, &msg[0]) {
        Some(k) => match vet(cx, &k.0, &k.1) {
            Some(key) => vetted(cx, s, msg, whole, key),
            None => unstarted(s, whole, reply(leak(1, 0), None, None, false)),
        },
        None => unstarted(s, whole, idle()),
    }
}

fn trying(cx: &Ctx, s: St, msg: Msg, whole: bool, key: Key, tw: Tweak, a: u32) -> (ForgerPhase, Act) {
    match blind(cx, &key, &msg[1], &tw) {
        Some((req, d)) => (ForgerPhase::Made(s, msg, whole, key, a + 1, req, d), Act::Echo(Vec::new())),
        None => {
            if a + 1 < MAX_BLIND_ATTEMPTS {
                (ForgerPhase::Trying(s, msg, whole, key, tw, a + 1), Act::Draw(0, true))
            } else {
                unstarted(s, whole, reply(leak(2, a + 1), None, None, false))
            }
        }
    }
}

/// Enters a simulated request with its response.
fn requested(s: St, k: Vec<u8>, resp: &[u8]) -> St {
    let book = Book { corrupt: s.book.corrupt, seen: set(s.book.seen, k.clone(), true), cnt: s.book.cnt };
    let cl = Clients { started: s.cl.started, sessions: s.cl.sessions, replies: set(s.cl.replies, k, resp.to_vec()) };
    St { keys: s.keys, book, cl, fun: s.fun, forgery: s.forgery }
}

fn session(s: St, j: Vec<u8>, d: Option<Dummy>, more: u128) -> St {
    let cl = Clients { started: s.cl.started + more, sessions: set(s.cl.sessions, j, d), replies: s.cl.replies };
    St { keys: s.keys, book: s.book, cl, fun: s.fun, forgery: s.forgery }
}

fn blinded(cx: &Ctx, s: St, msg: Msg, whole: bool, key: &Key, a: u32, req: Vec<u8>, d: Dummy) -> (ForgerPhase, Act) {
    let resp = answer(cx, &d);
    let s1 = requested(s, req_id(cx, &pair(&msg[0], &msg[1]), &req), &resp);
    if !whole {
        let j = num(s1.cl.started);
        done(session(s1, j, Some(d), 1), reply(leak(2, a), Some(req), None, false))
    } else if verified(cx, &renew(cx, key), &msg[1], &req) {
        (ForgerPhase::Picking(s1, msg, reply(leak(4, a), Some(req), Some(resp), false), d), Act::Draw(0, true))
    } else {
        done(s1, reply(leak(3, a), Some(req), None, false))
    }
}

/// Asks for the value at input j, or answers.
fn outs(s: St, msg: Msg, ans: Msg, ys: Msg, j: usize) -> (ForgerPhase, Act) {
    if j < msg.len() { (ForgerPhase::Outs(s, msg, ans, ys, j), Act::Draw(HW, false)) } else { done(s, with_outs(ans, &ys)) }
}

fn closing(cx: &Ctx, s: St, msg: Msg, ans: Msg, d: &Dummy, src: Vec<u32>) -> (ForgerPhase, Act) {
    if accepts(cx, d, src, &ans[3]) && msg[2][0] == 1 { outs(s, msg, ans, Vec::new(), 3) } else { done(s, ans) }
}

fn out(s: St, msg: Msg, ans: Msg, ys0: Msg, j: usize, w: &[u64]) -> (ForgerPhase, Act) {
    let (s1, y) = value(s, point(&msg, j), w);
    let mut ys = ys0;
    ys.push(y);
    outs(s1, msg, ans, ys, j + 1)
}

fn on_finish(s: St, msg: Msg) -> (ForgerPhase, Act) {
    match get(&s.cl.sessions, &msg[0]) {
        Some(o) => match o {
            Some(_) => (ForgerPhase::Opening(s, msg), Act::Draw(0, true)),
            None => done(s, reply(leak(1, 0), None, None, false)),
        },
        None => done(s, idle()),
    }
}

fn verdict(cx: &Ctx, s: &St, msg: &Msg, src: Vec<u32>) -> bool {
    match get(&s.cl.sessions, &msg[0]) {
        Some(o) => match o {
            Some(d) => accepts(cx, d, src, &msg[1]),
            None => false,
        },
        None => false,
    }
}

fn finishing(cx: &Ctx, s: St, msg: &Msg, src: Vec<u32>) -> (ForgerPhase, Act) {
    let ok = verdict(cx, &s, msg, src);
    done(session(s, msg[0].clone(), None, 0), reply(leak(1, 0), None, None, ok))
}

/// The forgery: key number and tag, then its pairs, newest first.
fn rest(s: St, p: Vec<u8>, n: u128) -> (ForgerPhase, Act) {
    if n == 0 {
        return (ForgerPhase::Rest(s, p, 0), Act::Return(Vec::new()));
    }
    match get(&s.fun.found, &join(&p, &num(n - 1))) {
        Some(m) => {
            let r = copy(m);
            (ForgerPhase::Rest(s, p, n - 1), Act::Return(r))
        }
        None => (ForgerPhase::Rest(s, p, 0), Act::Return(Vec::new())),
    }
}

fn last(s: St, m: &Msg) -> (ForgerPhase, Act) {
    let p = pair(&m[0], &m[1]);
    let n = count(&s.fun.paid, &p);
    (ForgerPhase::Rest(s, p, n), Act::Return(two(m[2].clone(), m[3].clone())))
}

fn call(cx: &Ctx, s: St, op: u8, msg: Msg) -> (ForgerPhase, Act) {
    if op == 1 {
        on_hash(cx, s, &msg[0])
    } else if op == 2 {
        on_key(s, &msg)
    } else if op == 3 {
        on_corrupt(s, &msg)
    } else if op == 4 {
        relay(s, 4, &msg)
    } else if op == 5 {
        on_eval(cx, s, msg)
    } else if op == 6 {
        on_value(cx, s, msg)
    } else if op == 7 {
        (ForgerPhase::Tested(s, msg), Act::Draw(HW, false))
    } else if op == 8 {
        on_request(cx, s, msg, true)
    } else if op == 9 {
        on_request(cx, s, msg, false)
    } else if op == 10 {
        on_finish(s, msg)
    } else {
        done(s, Vec::new())
    }
}

fn ready(cx: &Ctx, s: St, op: u8, msg: Msg) -> (ForgerPhase, Act) {
    match &s.forgery {
        Some(f) => {
            if op == 1 {
                done(s, one(hash(&msg[0])))
            } else if op == 255 {
                let m = copy(f);
                let r = two(m[0].clone(), m[1].clone());
                (ForgerPhase::Last(s, m), Act::Return(r))
            } else {
                done(s, idle())
            }
        }
        None => call(cx, s, op, msg),
    }
}

/// One step for an adversary that asks for at most u keys. Opcodes are those of srvMsg; 255 reads the forgery.
pub fn step(cx: &Ctx, u: u128, s: ForgerPhase, op: u8, msg: Msg, w: Vec<u64>) -> (ForgerPhase, Act) {
    match s {
        ForgerPhase::Fresh => {
            let k = Keys { made: Trie::Empty, names: Trie::Empty, given: 0, live: Trie::Empty, labels: Trie::Empty };
            making(u, k, 0)
        }
        ForgerPhase::Making(k, n) => made(u, k, n, msg),
        ForgerPhase::Ready(s) => ready(cx, s, op, msg),
        ForgerPhase::Relay(s) => done(s, msg),
        ForgerPhase::Checked(s, m) => checked(cx, s, m, &msg),
        ForgerPhase::Patch(s, k, v) => patch(s, k, &v, &w),
        ForgerPhase::Evaluated(s, m) => evaluated(cx, s, &m, msg),
        ForgerPhase::Valued(s, m) => valued(s, &m, &w),
        ForgerPhase::Tested(s, m) => tested(cx, s, &m, &w),
        ForgerPhase::Trying(s, m, whole, key, tw, a) => trying(cx, s, m, whole, key, tw, a),
        ForgerPhase::Made(s, m, whole, key, a, req, d) => blinded(cx, s, m, whole, &key, a, req, d),
        ForgerPhase::Picking(s, m, ans, d) => (ForgerPhase::Closing(s, m, ans, d, pick(cx)), Act::Echo(Vec::new())),
        ForgerPhase::Closing(s, m, ans, d, src) => closing(cx, s, m, ans, &d, src),
        ForgerPhase::Outs(s, m, ans, ys, j) => out(s, m, ans, ys, j, &w),
        ForgerPhase::Opening(s, m) => (ForgerPhase::Finishing(s, m, pick(cx)), Act::Echo(Vec::new())),
        ForgerPhase::Finishing(s, m, src) => finishing(cx, s, &m, src),
        ForgerPhase::Last(s, m) => last(s, &m),
        ForgerPhase::Rest(s, p, n) => rest(s, p, n),
    }
}
