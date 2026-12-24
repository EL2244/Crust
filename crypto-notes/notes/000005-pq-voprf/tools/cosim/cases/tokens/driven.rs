//! engine.rs and serve.rs over a toy scheme whose calls fail where their first byte says so.
use sylvanite_core::params::{DIGEST_BYTES, FP_BYTES};
use crate::auth::{write_credential, Credential};
use crate::cosim::client::put_action;
use crate::cosim::values::*;
use crate::directory::key_id;
use crate::engine::*;
use crate::issuer::Plan;
use crate::machine::{Action, At, End, Event};
use crate::message::{challenge_digest, Request, Token};
use crate::origin::{challenge_at, Origin};
use crate::serve::*;
use alloc::vec::Vec;
use sylvanite_core::error::ApiError;
use sylvanite_core::scheme::Scheme;

pub struct Toy;

fn pass(b: &[u8], bad: u8) -> Result<u8, ApiError> {
    if b.len() > 0 && b[0] == bad { Err(ApiError::InvalidKey) } else { Ok(7) }
}

impl Scheme for Toy {
    type Key = u8;
    type State = u8;
    type Secret = u8;
    type Eval = u8;
    fn validate(_code: u8, pk: &[u8], _key_ref: &[u8]) -> Result<u8, ApiError> {
        pass(pk, 1)
    }
    fn shorten(_code: u8, pk: &[u8]) -> Result<Vec<u8>, ApiError> {
        pass(pk, 2)?;
        Ok(pk.to_vec())
    }
    fn from_short(_code: u8, short: &[u8], _validated: &[u8]) -> Result<u8, ApiError> {
        pass(short, 1)
    }
    fn blind_coins(key: &u8) -> usize {
        *key as usize
    }
    fn blind(key: &u8, _inputs: Vec<Vec<u8>>, info: &[u8], coins: &[u8]) -> Result<(Vec<u8>, u8), ApiError> {
        pass(info, 1)?;
        Ok((coins.to_vec(), *key))
    }
    fn finalize(_key: &u8, state: &mut u8, response: &[u8]) -> Result<Vec<[u8; DIGEST_BYTES]>, ApiError> {
        *state = 0;
        let x = pass(response, 1)?;
        let mut out = Vec::new();
        out.push([x; DIGEST_BYTES]);
        Ok(out)
    }
    fn generate_coins(_code: u8) -> usize {
        0
    }
    fn generate(code: u8, _coins: &[u8]) -> Result<(u8, Vec<u8>), ApiError> {
        Ok((code, Vec::new()))
    }
    fn load(code: u8, _sk: &[u8]) -> Result<u8, ApiError> {
        Ok(code)
    }
    fn secret_ref(_key: &u8) -> Vec<u8> {
        Vec::new()
    }
    fn secret_bytes(_key: &u8) -> Vec<u8> {
        Vec::new()
    }
    fn evaluation_key(_key: &u8) -> Vec<u8> {
        Vec::new()
    }
    fn blind_evaluate(key: &u8, _request: &[u8], _info: &[u8]) -> Result<Vec<u8>, ApiError> {
        match *key {
            0 => Ok(alloc::vec![9; FP_BYTES + DIGEST_BYTES]),
            1 => Err(ApiError::Fault),
            2 => Err(ApiError::Rng),
            _ => Err(ApiError::InvalidRequest),
        }
    }
    fn evaluator(code: u8, _ek: &[u8]) -> Result<u8, ApiError> {
        Ok(code)
    }
    fn eval_ref(_key: &u8) -> Vec<u8> {
        Vec::new()
    }
    fn evaluate(key: &u8, _input: &[u8], _info: &[u8]) -> Result<[u8; DIGEST_BYTES], ApiError> {
        Ok([*key; DIGEST_BYTES])
    }
    fn verify(key: &u8, _input: &[u8], _info: &[u8], output: &[u8]) -> bool {
        output[0] == *key
    }
}

fn action(w: u64) -> Action {
    let b = alloc::vec![(w / 16 % 4) as u8; 2];
    match w % 9 {
        0 => Action::Random(3),
        1 => Action::Seal(b),
        2 => Action::Check(b.clone(), b),
        3 => Action::Validate(b.clone(), b),
        4 => Action::Load(b.clone(), b),
        5 => Action::Blind(Vec::new(), b),
        6 => Action::Finalize(b),
        7 => Action::List,
        _ => Action::Blind(Vec::new(), Vec::new()),
    }
}

fn put_event(e: &Event, out: &mut Vec<u64>) {
    match e {
        Event::Bytes(b) => put(b, out),
        Event::Flag(b) => out.extend_from_slice(&[996, *b as u64]),
        Event::Outputs(l) => out.extend_from_slice(&[997, l.len() as u64]),
        Event::Failed(x) => out.extend_from_slice(&[998, code(*x)]),
        _ => out.push(999),
    }
}

fn or_none(n: Option<usize>) -> u64 {
    match n {
        Some(n) => n as u64,
        None => 999,
    }
}

fn calls(c: &mut Client<u8, u8>, x: &[u64; 16], out: &mut Vec<u64>) {
    let mut i = 2;
    while i < 16 {
        out.push(or_none(coins::<Toy>(c, &action(x[i]))));
        let e = perform::<Toy>(&mut c.engine, action(x[i]), alloc::vec![4; 3]);
        put_event(&e, out);
        if x[i] % 32 == 17 {
            c.engine.key = None;
        }
        i += 1;
    }
}

fn ends(c: &mut Client<u8, u8>, w: u64, out: &mut Vec<u64>) {
    put_action(&begin(c, 3, &[], &[], w), out);
    put_action(&resume(c, Event::Bytes(Vec::new()), 0), out);
    put_action(&resume(c, Event::Flag(true), 0), out);
    put_action(&inner::<Toy>(c, Action::Random(1), if w % 2 == 0 { None } else { Some(Vec::new()) }, 0), out);
    let token = Token { kind: 0x5303, nonce: [1; 32], digest: [2; 32], key_id: [3; 32], auth: [4; DIGEST_BYTES] };
    c.at = At::RefundSwap(0, End::Show(crate::record::Held { token, extensions: Vec::new(), ends: 0 }), 0);
    put_action(&resume(c, Event::Flag(true), 0), out);
}

/// runs: 60, counted
pub fn engine(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut c = config(&mut src(&[0, 10, 4]));
    c.cells = Vec::new();
    c.kind.value = if x[0] == 0 { 1 } else if x[0] == 1 { 0x5323 } else { 0x5303 };
    c.batch = if x[0] == 2 { 0 } else if x[0] == 3 { 17 } else { 1 };
    match new::<Toy>(c, [5; 32]) {
        Ok(mut client) => {
            calls(&mut client, x, &mut out);
            ends(&mut client, x[0], &mut out);
        }
        Err(e) => out.push(code(e)),
    }
    out
}

fn request() -> Request {
    Request { kind: known(0x5303), truncated: 0, blinded: Vec::new(), extensions: Vec::new() }
}

/// runs: 16, counted
pub fn answered(x: &[u64; 16]) -> Vec<u64> {
    let n = x[0];
    let mut requests = Vec::new();
    requests.push(request());
    let mut keys = Vec::new();
    keys.push(if n % 8 == 5 { None } else { Some((n % 8) as usize) });
    if n == 9 {
        keys.push(None);
    }
    let p = Plan { form: 0, requests, keys, charge: 1 };
    let (status, body) = answer::<Toy>(&[0, 1, 2, 3], &p);
    let mut out = Vec::new();
    out.push(status as u64);
    put(&body, &mut out);
    out
}

/// runs: 5, counted
pub fn admitted(x: &[u64; 16]) -> Vec<u64> {
    let n = x[0];
    let mut keys = Vec::new();
    keys.push(make(0x5303, 1, 1, 0, 100));
    let id = key_id(&keys[0]);
    let o = Origin { kind: known(0x5303), issuer: alloc::vec![97; 1], origin_info: Vec::new(), keys, extensions: Vec::new(), period: 0, secret: [3; 32] };
    let (c, _) = challenge_at(&o, 5, 0);
    let token = Token { kind: 0x5303, nonce: [1; 32], digest: challenge_digest(&c), key_id: id, auth: [(n % 2) as u8; DIGEST_BYTES] };
    let field = if n == 2 { Vec::new() } else { write_credential(&Credential { token, extensions: Vec::new() }) };
    let evals = alloc::vec![0u8; if n == 4 { 0 } else { 1 }];
    let mut out = Vec::new();
    match admit::<Toy>(&o, &evals, &field, if n == 3 { 200 } else { 5 }) {
        Ok(claim) => out.push(claim.expires),
        Err(e) => out.push(code(e)),
    }
    out
}
