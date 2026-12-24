//! engine and serve over a scheme that fails on demand. A client's call fails if its string has fewer than two bytes, and
//! blind_evaluate fails by the value of the key; generate, load, evaluator and evaluate always fail.
use sylvanite_core::params::{DIGEST_BYTES, FP_BYTES};
use crate::accept::Cell;
use crate::auth::{write_credential, write_offer, Credential, Offer};
use crate::cosim::client::put_action;
use crate::cosim::values::*;
use crate::directory::{key_id, Directory};
use crate::engine::*;
use crate::issuer::Plan;
use crate::machine::{Action, Event};
use crate::message::{challenge_digest, Challenge, Request, Token};
use crate::origin::{challenge_at, Origin};
use crate::serve::{admit, answer};
use alloc::vec::Vec;
use sylvanite_core::error::ApiError;
use sylvanite_core::scheme::Scheme;

struct Toy;

fn or_fail(b: &[u8]) -> Result<Vec<u8>, ApiError> {
    if b.len() < 2 { Err(ApiError::InvalidKey) } else { Ok(b.to_vec()) }
}

impl Scheme for Toy {
    type Key = Vec<u8>;
    type State = u64;
    type Secret = u8;
    type Eval = u8;
    fn validate(_code: u8, _pk: &[u8], key_ref: &[u8]) -> Result<Vec<u8>, ApiError> {
        or_fail(key_ref)
    }
    fn shorten(_code: u8, pk: &[u8]) -> Result<Vec<u8>, ApiError> {
        or_fail(pk)
    }
    fn from_short(_code: u8, short: &[u8], _validated: &[u8]) -> Result<Vec<u8>, ApiError> {
        or_fail(short)
    }
    fn blind_coins(key: &Vec<u8>) -> usize {
        key.len()
    }
    fn blind(_key: &Vec<u8>, inputs: Vec<Vec<u8>>, _info: &[u8], coins: &[u8]) -> Result<(Vec<u8>, u64), ApiError> {
        if coins.len() < 2 { Err(ApiError::Blind) } else { Ok((coins.to_vec(), inputs.len() as u64)) }
    }
    fn finalize(_key: &Vec<u8>, state: &mut u64, response: &[u8]) -> Result<Vec<[u8; DIGEST_BYTES]>, ApiError> {
        *state += 1;
        if response.len() < 2 { Err(ApiError::Verify) } else { Ok(alloc::vec![[*state as u8; DIGEST_BYTES]; 1]) }
    }
    fn generate_coins(_code: u8) -> usize {
        0
    }
    fn generate(_code: u8, _coins: &[u8]) -> Result<(u8, Vec<u8>), ApiError> {
        Err(ApiError::KeyGen)
    }
    fn load(_code: u8, _sk: &[u8]) -> Result<u8, ApiError> {
        Err(ApiError::Deserialize)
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
    fn evaluator(_code: u8, _ek: &[u8]) -> Result<u8, ApiError> {
        Err(ApiError::Deserialize)
    }
    fn eval_ref(_key: &u8) -> Vec<u8> {
        Vec::new()
    }
    fn evaluate(_key: &u8, _input: &[u8], _info: &[u8]) -> Result<[u8; DIGEST_BYTES], ApiError> {
        Err(ApiError::InvalidInput)
    }
    fn verify(key: &u8, _input: &[u8], _info: &[u8], output: &[u8]) -> bool {
        output[0] == *key
    }
}

fn put_event(e: Event, out: &mut Vec<u64>) {
    match e {
        Event::Bytes(b) => put(&b, out),
        Event::Flag(b) => out.extend_from_slice(&[996, b as u64]),
        Event::Outputs(l) => {
            out.push(997);
            put(&l[0], out);
        }
        Event::Failed(x) => out.extend_from_slice(&[998, code(x)]),
        _ => out.push(999),
    }
}

fn action(k: u8, a: Vec<u8>, b: Vec<u8>) -> Action {
    match k {
        0 => Action::Random(3),
        1 => Action::Seal(a),
        2 => Action::Check(a, b),
        3 => Action::Validate(a, b),
        4 => Action::Load(a, b),
        5 => Action::Blind(Vec::new(), b),
        6 => Action::Finalize(a),
        _ => Action::List,
    }
}

fn number(x: Option<usize>) -> u64 {
    match x {
        Some(n) => n as u64,
        None => 999,
    }
}

fn client(v: u16, batch: usize) -> Result<Client<Vec<u8>, u64>, crate::error::Error> {
    let mut c = config(&mut src(&[0, 10, 4]));
    c.kind.value = v;
    c.batch = batch;
    c.failures = 1;
    c.window = 9;
    c.period = 9;
    c.cells = single(Cell { info: b"o".to_vec(), extensions: Vec::new() });
    new::<Toy>(c, [5; 32])
}

fn act(c: &mut Client<Vec<u8>, u64>, k: u8, n: usize, m: usize, out: &mut Vec<u64>) {
    let a = action(k, alloc::vec![1; n], alloc::vec![2; m]);
    out.push(number(coins::<Toy>(c, &a)));
    put_event(perform::<Toy>(&mut c.engine, a, alloc::vec![3; n]), out);
    out.extend_from_slice(&[c.engine.states.len() as u64, c.engine.next as u64, c.engine.key.is_some() as u64]);
}

/// Every action, with and without a key, succeeding and failing.
/// runs: 4, counted
pub fn actions(x: &[u64; 16]) -> Vec<u64> {
    let Ok(mut c) = client(0x5303, 1) else { panic!() };
    let (n, m) = ((x[0] % 2 * 2) as usize, (x[0] / 2 * 2) as usize);
    let mut out = Vec::new();
    c.engine.states.push(7);
    let order = [5, 6, 6, 0, 1, 2, 3, 4, 5, 7];
    let mut i = 0;
    while i < 10 {
        act(&mut c, order[i], n, m, &mut out);
        i += 1;
    }
    c.engine.states.push(7);
    act(&mut c, 6, m, n, &mut out);
    out.extend_from_slice(&[client(0x5399, 1).is_ok() as u64, client(0x5323, 1).is_ok() as u64, client(0x5303, 0).is_ok() as u64]);
    out
}

fn outer(a: &Action) -> Event {
    match a {
        Action::Read(_) => Event::Bytes(Vec::new()),
        Action::Swap(_, _, _) => Event::Flag(true),
        Action::List => Event::Bytes(crate::lists::dated(99, &crate::json::write_directory(&Directory { uri: b"/r".to_vec(), keys: single(make(0x5303, 1, 0, 0, 99)) }))),
        Action::Post(_, f, _, _) => Event::Reply(200, crate::kind::response_media(*f), alloc::vec![1; 2]),
        _ => Event::Bytes(alloc::vec![1; 2]),
    }
}

fn next(c: &mut Client<Vec<u8>, u64>, a: Action, broken: bool, now: u64) -> Action {
    match coins::<Toy>(c, &a) {
        Some(n) => inner::<Toy>(c, a, if broken { None } else { Some(alloc::vec![4; n]) }, now),
        None => resume(c, outer(&a), now),
    }
}

/// Operations: a show with no token, a refill, one with a generator that fails, and some that stall at different steps.
/// runs: 12, counted
pub fn operations(x: &[u64; 16]) -> Vec<u64> {
    let Ok(mut c) = client(0x5303, 1) else { panic!() };
    let challenge = Challenge { kind: 0x5303, issuer: b"i".to_vec(), context: Vec::new(), origin_info: b"o".to_vec() };
    let field = write_offer(&Offer { challenge, token_key: None, max_age: None, extensions: Vec::new() });
    let mut out = Vec::new();
    let mut a = if x[0] == 0 { begin(&mut c, 0, &field, b"o", 5) } else { begin(&mut c, 1, &[0], &[], 5) };
    let mut i = 0;
    while i < 24 {
        put_action(&a, &mut out);
        a = next(&mut c, a, x[0] == 2, if x[0] > 2 && i >= x[0] { 9999 } else { i });
        i += 1;
    }
    out
}

fn request() -> Request {
    Request { kind: known(0x5303), truncated: 0, blinded: Vec::new(), extensions: Vec::new() }
}

fn single<T>(x: T) -> Vec<T> {
    let mut out = Vec::new();
    out.push(x);
    out
}

/// runs: 7, counted
pub fn answers(x: &[u64; 16]) -> Vec<u64> {
    let mut p = Plan { form: 2, requests: single(request()), keys: single(if x[0] == 5 { None } else { Some(x[0] as usize % 6) }), charge: 1 };
    let mut out = Vec::new();
    if x[0] == 6 {
        p.keys.push(None);
    }
    let (status, b) = answer::<Toy>(&[0, 1, 2, 3], &p);
    out.push(status as u64);
    put(&b, &mut out);
    out
}

fn admitted(o: &Origin, keys: &[u8], field: &[u8], now: u64) -> u64 {
    match admit::<Toy>(o, keys, field, now) {
        Ok(c) => c.expires,
        Err(e) => code(e),
    }
}

/// runs: 1
pub fn admissions(x: &[u64; 16]) -> Vec<u64> {
    let keys = single(make(0x5303, x[0] as u8, 0, 0, 99));
    let o = Origin { kind: known(0x5303), issuer: b"i".to_vec(), origin_info: Vec::new(), keys, extensions: Vec::new(), period: 0, secret: [0; 32] };
    let (c, _) = challenge_at(&o, 5, 0);
    let token = Token { kind: 0x5303, nonce: [1; 32], digest: challenge_digest(&c), key_id: key_id(&o.keys[0]), auth: [2; DIGEST_BYTES] };
    let field = write_credential(&Credential { token, extensions: Vec::new() });
    [admitted(&o, &[2], &field, 5), admitted(&o, &[3], &field, 5), admitted(&o, &[], &field, 5), admitted(&o, &[2], &field, 99), admitted(&o, &[2], &[], 5)].to_vec()
}
