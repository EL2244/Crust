//! The API layer.
use crate::params::DIGEST_BYTES;
use crate::api::*;
use crate::cosim::util::*;
use crate::error::ApiError;
use crate::{erase, sizes, suites};
use alloc::vec::Vec;

fn code(e: ApiError) -> u64 {
    match e {
        ApiError::Deserialize => 1,
        ApiError::InvalidKey => 2,
        ApiError::InvalidInput => 3,
        ApiError::InvalidRequest => 4,
        ApiError::Verify => 5,
        ApiError::Blind => 6,
        ApiError::KeyGen => 7,
        ApiError::Rng => 8,
        ApiError::Fault => 9,
    }
}

fn b48(seed: u64) -> [u8; DIGEST_BYTES] {
    let mut r = [0u8; DIGEST_BYTES];
    r.copy_from_slice(&bytes(seed, DIGEST_BYTES));
    r
}

fn sum(b: &[u8]) -> u64 {
    let mut s = b.len() as u64;
    let mut i = 0;
    while i < b.len() {
        s = s.wrapping_mul(31).wrapping_add(b[i] as u64);
        i += 1;
    }
    s
}

fn told(r: Result<Vec<u8>, ApiError>) -> u64 {
    match r {
        Ok(b) => sum(&b),
        Err(e) => code(e),
    }
}

fn told48(r: Result<[u8; DIGEST_BYTES], ApiError>) -> u64 {
    match r {
        Ok(b) => sum(&b),
        Err(e) => code(e),
    }
}

fn keyed(r: Result<PublicKey, ApiError>) -> u64 {
    match r {
        Ok(k) => sum(&k.key_ref()),
        Err(e) => code(e),
    }
}

pub fn api_small(x: &[u64; 16]) -> Vec<u64> {
    let a = bytes(x[0], (x[1] % 60) as usize);
    let mut b = a.clone();
    let mut out = Vec::new();
    out.push(same_bytes(&a, &b) as u64);
    b.push(x[2] as u8);
    out.push(same_bytes(&a, &b) as u64);
    out.push(same_bytes(&bytes(x[3], a.len()), &a) as u64);
    match parse_ref(&bytes(x[4], DIGEST_BYTES + (x[5] % 3) as usize)) {
        Ok(r) => out.push(sum(&r)),
        Err(e) => out.push(code(e)),
    }
    out.push(told48(derive_seed(x[6] as u8, &bytes(x[7], 46 + (x[8] % 5) as usize), &a)));
    let mut w = words(x[9], (x[10] % 5) as usize);
    erase::words(&mut w);
    erase::bytes(&mut b);
    out.extend_from_slice(&w);
    out.extend_from_slice(&widen(&b));
    out
}

/// runs: 1
pub fn api_sizes(_x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut id = 0;
    while id < 7 {
        if let Some(s) = suites::suite(id) {
            out.push(sizes::min_public_key(&s) as u64);
            out.push(sizes::max_public_key(&s) as u64);
            out.push(sizes::short_key(&s) as u64);
            out.push(sizes::evaluation_key(&s) as u64);
            out.push(sizes::min_request(&s) as u64);
            out.push(sizes::max_request(&s) as u64);
            out.push(sizes::response(&s) as u64);
        }
        id += 1;
    }
    out
}

fn one(input: &[u8]) -> Vec<Vec<u8>> {
    let mut r = Vec::new();
    r.push(input.to_vec());
    r
}

fn session(key: &PublicKey, srv: &Server, x: &[u64; 16], out: &mut Vec<u64>) {
    let input = bytes(x[1], 5);
    let none = bytes(0, 0);
    out.push(key.inputs_ok(1, 65534) as u64 + 2 * key.inputs_ok(2, 0) as u64 + 4 * key.inputs_ok(1, 65535) as u64);
    out.push(key.blind(Vec::new(), &none, &b48(x[2])).is_ok() as u64);
    let Ok((req, mut s)) = key.blind(one(&input), &none, &b48(x[2])) else { panic!() };
    out.push(told(srv.blind_evaluate(&req[0..100], &none)));
    out.push(told(srv.blind_evaluate(&req, &input)));
    let Ok(resp) = srv.blind_evaluate(&req, &none) else { panic!() };
    out.push(told48(key.finalize_one(&mut s, &resp)));
    out.push(told48(key.finalize_one(&mut s, &resp)));
    out.push(told48(srv.evaluate(&input, &none)));
    let Ok(mut ev) = Evaluator::load(2, &srv.evaluation_key()) else { panic!() };
    let Ok(y) = ev.evaluate(&input, &none) else { panic!() };
    out.push(sum(&ev.key_ref()));
    out.push(ev.verify(&input, &none, &y) as u64 + 2 * ev.verify(&none, &none, &y) as u64);
    ev.erase();
}

/// runs: 1
pub fn fast_api_p192t(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    let Ok((mut srv, pk)) = Server::from_seed(2, &b48(x[0])) else { panic!() };
    let kref = srv.key_ref();
    let mut other = kref;
    other[DIGEST_BYTES] ^= 1;
    out.push(sum(&pk));
    out.push(sum(&srv.to_bytes()));
    out.push(told(srv.public_key()));
    out.push(srv.check_public_key(&pk[1..pk.len()]).is_ok() as u64);
    out.push(Server::from_seed_expecting(2, &b48(x[0]), &other).is_ok() as u64);
    out.push(Server::load(6, &srv.to_bytes()).is_ok() as u64);
    out.push(keyed(PublicKey::validate(2, &pk, &other)));
    out.push(keyed(PublicKey::validate(4, &pk, &kref)));
    out.push(keyed(PublicKey::validate_any(2, &pk[0..100])));
    let Ok(short) = PublicKey::shorten(2, &pk) else { panic!() };
    out.push(keyed(PublicKey::from_short(2, &short, &other)));
    let Ok(key) = PublicKey::from_short(2, &short, &kref) else { panic!() };
    session(&key, &srv, x, &mut out);
    srv.skip_fault_check();
    srv.erase();
    out.push(sum(&srv.to_bytes()));
    out
}
