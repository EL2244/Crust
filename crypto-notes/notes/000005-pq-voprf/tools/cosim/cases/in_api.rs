use super::*;
use crate::params::{DIGEST_BYTES, REF_LEN, SK_BYTES};
use crate::cosim::util::{bytes, widen as wide};

pub fn code(e: Error) -> u64 {
    match e {
        Error::Deserialize => 1,
        Error::InvalidKey => 2,
        Error::InvalidInput => 3,
        Error::InvalidRequest => 4,
        Error::Verify => 5,
        Error::Blind => 6,
        Error::KeyGen => 7,
        Error::Rng => 8,
        Error::Fault => 9,
    }
}

pub fn put(r: Result<Vec<u8>, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(b) => out.extend_from_slice(&wide(&b)),
        Err(e) => out.push(256 + code(e)),
    }
}

pub fn put48(r: Result<DigestBytes, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(b) => out.extend_from_slice(&wide(&b)),
        Err(e) => out.push(256 + code(e)),
    }
}

pub fn status<T>(r: Result<T, Error>, out: &mut Vec<u64>) {
    match r {
        Ok(_) => out.push(0),
        Err(e) => out.push(256 + code(e)),
    }
}

pub fn one(b: &[u8]) -> Vec<Vec<u8>> {
    let mut r = Vec::new();
    r.push(b.to_vec());
    r
}

pub fn with(b: &[u8], at: usize, v: u8) -> Vec<u8> {
    let mut r = b.to_vec();
    r[at] = v;
    r
}

fn keys(id: u8, out: &mut Vec<u64>, seed: &DigestBytes, pk: &[u8], kref: &KeyRef) {
    let other = [id; REF_LEN];
    status(PublicKey::validate(id, pk, &other), out);
    status(PublicKey::validate(id + 1, pk, kref), out);
    status(PublicKey::validate(id, &with(pk, 0, 0), kref), out);
    status(PublicKey::validate_any(0, pk), out);
    status(PublicKey::validate_any(id, &pk[..9]), out);
    status(PublicKey::validate_any(id, &alloc::vec![0; 99999]), out);
    put(PublicKey::shorten(id, &pk[..9]), out);
    put(PublicKey::shorten(id, &with(pk, 0, 0)), out);
    let Ok(short) = PublicKey::shorten(id, pk) else { panic!() };
    status(PublicKey::from_short(id, &short, kref), out);
    status(PublicKey::from_short(0, &short, kref), out);
    status(PublicKey::from_short(id, pk, kref), out);
    status(PublicKey::from_short(id, &with(&short, 0, 0), kref), out);
    status(parse_ref(kref), out);
    status(parse_ref(&kref[1..]), out);
    put48(derive_seed(id, seed, &[1, 2]), out);
    put48(derive_seed(id, &seed[1..], &[]), out);
    status(Server::generate(0, seed), out);
    status(Server::generate(id + 1, seed), out);
    status(Server::from_seed(id, seed), out);
    status(Server::from_seed(0, seed), out);
    status(Server::from_seed_expecting(id, seed, kref), out);
    status(Server::from_seed_expecting(id, seed, &other), out);
    status(Server::from_seed_expecting(0, seed, kref), out);
    status(twice(Ok((pk.to_vec(), Vec::new())), Ok((Vec::new(), Vec::new()))), out);
    status(twice(Ok((pk.to_vec(), Vec::new())), Err(Error::Rng)), out);
    status(twice(Err(Error::Rng), Ok((pk.to_vec(), Vec::new()))), out);
    status(Server::load(0, &[]), out);
    status(Evaluator::load(0, &[]), out);
    status(Evaluator::load(id, &[]), out);
    status(finish(id, pk.to_vec(), Vec::new()), out);
    out.push(agreed((pk.to_vec(), Vec::new()), (Vec::new(), Vec::new())).is_some() as u64);
    out.push(agreed((Vec::new(), pk.to_vec()), (Vec::new(), Vec::new())).is_some() as u64);
}

/// runs: 3, counted
pub fn api(x: &[u64; 16]) -> Vec<u64> {
    let id = 0x80 + 16 * x[0] as u8;
    let (seed, rnd) = ([x[1] as u8; DIGEST_BYTES], [x[2] as u8; DIGEST_BYTES]);
    let info = bytes(x[3], (x[0] % 2) as usize);
    let long = alloc::vec![1u8; 65535];
    let Ok((mut srv, pk)) = Server::generate(id, &seed) else { panic!() };
    let kref = srv.key_ref();
    let mut out = wide(&kref);
    keys(id, &mut out, &seed, &pk, &kref);
    put(srv.public_key(), &mut out);
    status(srv.check_public_key(&pk), &mut out);
    status(srv.check_public_key(&pk[1..]), &mut out);
    status(Server::load(id, &srv.to_bytes()), &mut out);
    let Ok(key) = PublicKey::validate(id, &pk, &kref) else { panic!() };
    status(key.blind(Vec::new(), &info, &rnd), &mut out);
    out.extend_from_slice(&[key.inputs_ok(1, 65534) as u64, key.inputs_ok(2, 0) as u64, key.inputs_ok(1, 65535) as u64]);
    let Ok((req, mut s)) = key.blind(one(&[1]), &info, &rnd) else { panic!() };
    let Ok(resp) = srv.blind_evaluate(&req, &info) else { panic!() };
    put48(key.finalize_one(&mut s, &resp), &mut out);
    put48(key.finalize_one(&mut s, &resp), &mut out);
    s.used = false;
    put48(key.finalize_one(&mut s, &resp[1..]), &mut out);
    s.used = false;
    s.id = 0;
    put48(key.finalize_one(&mut s, &resp), &mut out);
    s.erase();
    out.extend_from_slice(&[s.used as u64, s.st.inputs[0][0] as u64, s.st.src[0] as u64, s.st.blind[0].v[0] as u64]);
    put(srv.blind_evaluate(&req[..9], &info), &mut out);
    put(srv.blind_evaluate(&long, &info), &mut out);
    put(srv.blind_evaluate(&with(&req, 0, !req[0]), &info), &mut out);
    put48(srv.evaluate(&[1], &info), &mut out);
    put48(srv.evaluate(&long, &info), &mut out);
    let Ok(mut ev) = Evaluator::load(id, &srv.evaluation_key()) else { panic!() };
    out.extend_from_slice(&wide(&ev.key_ref()));
    out.push(ev.verify(&[1], &info, &seed) as u64);
    out.push(ev.verify(&long, &info, &seed) as u64);
    out.push(ev.verify(&[1], &long, &seed) as u64);
    out.push(ev.verify(&[1], &info, &[]) as u64);
    let Ok(y) = ev.evaluate(&[1], &info) else { panic!() };
    out.push(ev.verify(&[1], &info, &y) as u64);
    ev.erase();
    put48(ev.evaluate(&[1], &info), &mut out);
    // Faults.
    srv.second[0] ^= 1;
    put(srv.blind_evaluate(&req, &info), &mut out);
    put(srv.conclude(resp.clone(), resp.clone()), &mut out);
    srv.second[0] ^= 1;
    put(srv.conclude(resp.clone(), with(&resp, 0, !resp[0])), &mut out);
    srv.second.push(0);
    put(srv.blind_evaluate(&req, &info), &mut out);
    srv.skip_fault_check();
    put(srv.blind_evaluate(&req, &info), &mut out);
    srv.key.key.kid[0] ^= 1;
    put(srv.public_key(), &mut out);
    srv.sk[SK_BYTES - 1] ^= 1;
    put(srv.public_key(), &mut out);
    srv.cx.s.id = id + 1;
    put(srv.public_key(), &mut out);
    srv.cx.s.deg = 1;
    out.push(srv.again(&[0xff; 16], &info).len() as u64);
    srv.erase();
    out.extend_from_slice(&srv.second);
    out.extend_from_slice(&wide(&srv.sk));
    out.extend_from_slice(&[sizes::evaluation_key(&srv.cx.s) as u64, sizes::response(&srv.cx.s) as u64]);
    out.extend_from_slice(&[(Error::Rng == Error::Rng) as u64, (Error::Rng == Error::Fault) as u64]);
    out.push(code(widen(params_ctx::Error::Blind)));
    out
}

/// A suite without inputs, and one whose keys fail validation.
/// runs: 1
pub fn no_outputs(x: &[u64; 16]) -> Vec<u64> {
    let Ok((_, pk)) = Server::generate(0x80, &[x[0] as u8; DIGEST_BYTES]) else { panic!() };
    let Ok(mut key) = PublicKey::validate_any(0x80, &pk) else { panic!() };
    let Ok((_, mut s)) = key.blind(one(&[1]), &[], &[0; DIGEST_BYTES]) else { panic!() };
    key.cx.s.n_main = 0;
    key.cx.s.slots = 0;
    let mut out = Vec::new();
    put48(key.finalize_one(&mut s, &[]), &mut out);
    let Ok((faulty, _)) = Server::generate(0x8f, &[1; DIGEST_BYTES]) else { panic!() };
    status(Server::from_seed_expecting(0x8f, &[1; DIGEST_BYTES], &faulty.key_ref()), &mut out);
    out
}
