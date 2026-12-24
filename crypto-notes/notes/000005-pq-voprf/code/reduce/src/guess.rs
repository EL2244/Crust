//! From many keys to one: key number col is the challenge, and the other servers run here.

use sylvanite_core::params::HW;
use crate::act::{Act, Msg};
use crate::layer::{down, num, reply};
use crate::trie::{get, same, set, Trie};
use alloc::vec::Vec;
use sylvanite_core::api::{Evaluator, Server};
use sylvanite_core::transcript::digest_to_bytes;
use sylvanite_core::wire::digest_at;

/// A key made here: the secret, public and evaluation keys.
pub struct Kept {
    pub sk: Vec<u8>,
    pub pk: Vec<u8>,
    pub ek: Vec<u8>,
}

pub struct State {
    /// The answer that announces the challenge key, and whether it was given.
    pub challenge: Msg,
    pub told: bool,
    pub count: u128,
    pub keys: Trie<Kept>,
    pub labels: Trie<bool>,
}

pub enum GuessPhase {
    Fresh,
    Ready(State),
    Seeding(State),
    Passing(State),
}

fn zero() -> Vec<u8> {
    let mut l = Vec::new();
    l.push(0);
    l
}

fn nothing() -> Msg {
    reply(Vec::new(), None, None, false)
}

/// The secret key, the public key and the reference.
pub fn make(id: u8, w: &[u64]) -> Option<(Vec<u8>, Vec<u8>, Vec<u8>)> {
    let Ok((s0, pk)) = Server::generate(id, &digest_to_bytes(&digest_at(w))) else { return None };
    let sk = s0.to_bytes();
    let Ok(s) = Server::load(id, &sk) else { return None };
    Some((sk, pk, s.key_ref().to_vec()))
}

/// A key and its reference.
pub fn mint(id: u8, w: &[u64]) -> Option<(Kept, Vec<u8>)> {
    let Some((sk, pk, r)) = make(id, w) else { return None };
    let Ok(s) = Server::load(id, &sk) else { return None };
    let ek = s.evaluation_key();
    Some((Kept { sk, pk, ek }, r))
}

fn seeded(id: u8, s: State, w: &[u64]) -> (GuessPhase, Act) {
    match mint(id, w) {
        Some((k, r)) => {
            let m = reply(zero(), Some(k.pk.clone()), Some(r), false);
            let keys = set(s.keys, num(s.count), k);
            let t = State { challenge: s.challenge, told: s.told, count: s.count + 1, keys, labels: s.labels };
            (GuessPhase::Ready(t), Act::Return(m))
        }
        None => {
            let t = State { challenge: s.challenge, told: s.told, count: s.count + 1, keys: s.keys, labels: s.labels };
            (GuessPhase::Ready(t), Act::Return(reply(zero(), None, None, false)))
        }
    }
}

fn new_key(col: u128, s: State) -> (GuessPhase, Act) {
    if s.count == col {
        let m = s.challenge.to_vec();
        let t = State { challenge: s.challenge, told: true, count: s.count + 1, keys: s.keys, labels: s.labels };
        (GuessPhase::Ready(t), Act::Return(m))
    } else {
        (GuessPhase::Seeding(s), Act::Draw(HW, false))
    }
}

fn on_key(col: u128, s: State, msg: &Msg) -> (GuessPhase, Act) {
    if msg.len() < 2 {
        return new_key(col, s);
    }
    let mut l = msg[0].clone();
    l.extend_from_slice(&msg[1]);
    if get(&s.labels, &l).is_some() {
        let t = State { challenge: s.challenge, told: s.told, count: s.count + 1, keys: s.keys, labels: s.labels };
        (GuessPhase::Ready(t), Act::Return(nothing()))
    } else {
        let labels = set(s.labels, l, true);
        new_key(col, State { challenge: s.challenge, told: s.told, count: s.count, keys: s.keys, labels })
    }
}

fn test(id: u8, s: &Server, msg: &Msg) -> bool {
    match Evaluator::load(id, &s.evaluation_key()) {
        Ok(e) => e.verify(&msg[2], &msg[1], &msg[3]),
        Err(_) => false,
    }
}

fn evaluated(s: &Server, msg: &Msg) -> Option<Vec<u8>> {
    match s.blind_evaluate(&msg[2], &msg[1]) {
        Ok(r) => Some(r),
        Err(_) => None,
    }
}

fn loaded(id: u8, s: &Server, op: u8, msg: &Msg) -> Msg {
    if op == 3 {
        reply(Vec::new(), Some(s.to_bytes()), None, false)
    } else if op == 5 {
        reply(zero(), evaluated(s, msg), None, false)
    } else {
        reply(zero(), None, None, test(id, s, msg))
    }
}

/// A call on a key of which the secret and public keys are stored.
pub fn own(id: u8, sk: &[u8], pk: &[u8], op: u8, msg: &Msg) -> Msg {
    if op == 4 {
        return reply(zero(), Some(pk.to_vec()), None, false);
    }
    match Server::load(id, sk) {
        Ok(s) => loaded(id, &s, op, msg),
        Err(_) => nothing(),
    }
}

fn tested(id: u8, ek: &[u8], msg: &Msg) -> bool {
    match Evaluator::load(id, ek) {
        Ok(e) => e.verify(&msg[2], &msg[1], &msg[3]),
        Err(_) => false,
    }
}

/// A call on a key that was made here. Of the calls that `ready` lists, only eval loads the secret key.
pub fn answer(id: u8, k: &Kept, op: u8, msg: &Msg) -> Msg {
    if op == 3 {
        reply(Vec::new(), Some(k.sk.clone()), None, false)
    } else if op == 7 {
        reply(zero(), None, None, tested(id, &k.ek, msg))
    } else {
        own(id, &k.sk, &k.pk, op, msg)
    }
}

fn on_call(id: u8, s: &State, op: u8, msg: &Msg) -> Msg {
    match get(&s.keys, &msg[0]) {
        Some(k) => answer(id, k, op, msg),
        None => nothing(),
    }
}

/// Calls: 2 key, 3 corrupt, 4 upkeep, 5 eval, 7 check.
fn ready(id: u8, col: u128, s: State, op: u8, msg: &Msg) -> (GuessPhase, Act) {
    if op == 2 {
        on_key(col, s, msg)
    } else if op == 6 || op > 7 {
        (GuessPhase::Ready(s), Act::Return(nothing()))
    } else if op != 3 && s.told && same(&msg[0], &num(col)) {
        (GuessPhase::Passing(s), Act::Ask(down(op, msg, 1)))
    } else {
        let m = on_call(id, &s, op, msg);
        (GuessPhase::Ready(s), Act::Return(m))
    }
}

/// The first input is the answer that announces the challenge key. The parts of the forgery are returned as they come.
pub fn step(id: u8, col: u128, p: GuessPhase, op: u8, msg: Msg, w: Vec<u64>) -> (GuessPhase, Act) {
    match p {
        GuessPhase::Fresh => {
            let s = State { challenge: msg, told: false, count: 0, keys: Trie::Empty, labels: Trie::Empty };
            (GuessPhase::Ready(s), Act::Return(Vec::new()))
        }
        GuessPhase::Ready(s) => {
            if op > 10 { (GuessPhase::Ready(s), Act::Return(msg)) } else { ready(id, col, s, op, &msg) }
        }
        GuessPhase::Seeding(s) => seeded(id, s, &w),
        GuessPhase::Passing(s) => (GuessPhase::Ready(s), Act::Return(msg)),
    }
}
