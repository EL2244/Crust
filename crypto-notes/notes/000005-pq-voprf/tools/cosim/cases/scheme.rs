//! scheme.
use crate::params::REF_LEN;
use crate::api::cosim::{one, put, put48, status};
use crate::cosim::util::*;
use crate::error::Rand;
use crate::scheme::*;
use alloc::vec::Vec;

/// Fails after `left` draws.
pub struct Draws {
    pub seed: u64,
    pub left: u64,
}

impl Rand for Draws {
    fn draw(&mut self, n: usize) -> Option<Vec<u8>> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        Some(bytes(self.seed ^ self.left << 1, n))
    }
}

/// runs: 8, counted
pub fn names(x: &[u64; 16]) -> Vec<u64> {
    let code = x[0] as u8;
    let mut r = widen(&name(code));
    r.extend_from_slice(&[known(code) as u64, Plain::generate_coins(code) as u64]);
    if let Some(s) = shape(code) {
        r.extend_from_slice(&[s.outputs as u64, s.tagged as u64, s.verifiable as u64, s.key_ref as u64, s.max_public_key as u64]);
        r.extend_from_slice(&[s.min_request as u64, s.max_request as u64, s.response as u64, s.parameters[0]]);
    }
    if let Some(c) = code_of(&name(code)) {
        r.push(c as u64);
    }
    r.extend_from_slice(&[code_of(b"v192t").is_some() as u64, code_of(b"~192").is_some() as u64]);
    r
}

fn refusals<S: Scheme>(code: u8, out: &mut Vec<u64>) {
    status(S::validate(code, &[], &[]), out);
    status(S::shorten(code, &[]), out);
    status(S::from_short(code, &[], &[]), out);
    status(S::load(code, &[]), out);
    status(S::evaluator(code, &[]), out);
    status(S::generate(code, &[]), out);
    status(S::generate(code, &bytes(1, S::generate_coins(code))), out);
}

/// Codes without a suite.
/// runs: 2, counted
pub fn unknown(x: &[u64; 16]) -> Vec<u64> {
    let mut out = Vec::new();
    refusals::<Plain>(x[0] as u8, &mut out);
    out
}

fn session<S: Erase>(code: u8, other: u8, seed: u64) -> Vec<u64> {
    let mut rng = Draws { seed, left: 3 };
    let Ok((mut sk, pk)) = generate_with::<S, Draws>(code, &mut rng) else { panic!() };
    let kref = S::secret_ref(&sk);
    let Ok(key) = S::validate(code, &pk, &kref) else { panic!() };
    let Ok(short) = S::shorten(code, &pk) else { panic!() };
    let mut out = widen(&kref);
    status(S::from_short(code, &short, &kref), &mut out);
    status(S::load(code, &S::secret_bytes(&sk)), &mut out);
    let Ok((req, mut st)) = blind_with::<S, Draws>(&key, one(&[1]), &[], &mut rng) else { panic!() };
    let Ok(resp) = S::blind_evaluate(&sk, &req, &[]) else { panic!() };
    let Ok(y) = S::finalize(&key, &mut st, &resp) else { panic!() };
    out.extend_from_slice(&widen(&y[0]));
    let Ok(mut ev) = S::evaluator(code, &S::evaluation_key(&sk)) else { panic!() };
    out.extend_from_slice(&widen(&S::eval_ref(&ev)));
    put48(S::evaluate(&ev, &[1], &[]), &mut out);
    out.push(S::verify(&ev, &[1], &[], &y[0]) as u64);
    status(S::blind(&key, one(&[1]), &[], &[]), &mut out);
    status(S::blind(&key, one(&[1]), &[], &[0; REF_LEN]), &mut out);
    put(S::blind_evaluate(&sk, &[], &[]), &mut out);
    // A state of another scheme.
    let Ok((sk2, pk2)) = generate_with::<S, Draws>(other, &mut rng) else { panic!() };
    let Ok(key2) = S::validate(other, &pk2, &S::secret_ref(&sk2)) else { panic!() };
    status(S::finalize(&key2, &mut st, &resp), &mut out);
    rng.left = 0;
    status(generate_with::<S, Draws>(code, &mut rng), &mut out);
    status(blind_with::<S, Draws>(&key, one(&[1]), &[], &mut rng), &mut out);
    S::erase_state(&mut st);
    S::erase_eval(&mut ev);
    S::erase_secret(&mut sk);
    out.extend_from_slice(&widen(&S::secret_bytes(&sk)));
    out
}

/// runs: 1
pub fn sessions(x: &[u64; 16]) -> Vec<u64> {
    session::<Plain>(12, 14, x[1])
}
