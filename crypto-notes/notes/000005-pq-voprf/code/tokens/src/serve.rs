//! The issuer's and the origin's calls of the OPRF.

use crate::auth::read_credential;
use crate::error::Error;
use crate::issuer::{reply, Answer, Plan};
use crate::origin::{check, Claim, Origin};
use alloc::vec::Vec;
use sylvanite_core::error::ApiError;
use sylvanite_core::scheme::Scheme;

fn evaluate<S: Scheme>(secret: &S::Secret, request: &[u8], info: &[u8]) -> Answer {
    match S::blind_evaluate(secret, request, info) {
        Ok(response) => Answer::Done(response),
        Err(ApiError::Fault) => Answer::Broken,
        Err(_) => Answer::Refused,
    }
}

fn one<S: Scheme>(secrets: &[S::Secret], p: &Plan, i: usize) -> Answer {
    match p.keys[i] {
        Some(k) => {
            if k < secrets.len() {
                evaluate::<S>(&secrets[k], &p.requests[i].blinded, &p.requests[i].extensions)
            } else {
                Answer::Broken
            }
        }
        None => Answer::Refused,
    }
}

/// The status and the body, once the quota has granted `p.charge`. `secrets` belong to the keys given to
/// `plan`, in order.
pub fn answer<S: Scheme>(secrets: &[S::Secret], p: &Plan) -> (u16, Vec<u8>) {
    if p.keys.len() != p.requests.len() {
        return (500, Vec::new());
    }
    let mut answers = Vec::new();
    let mut i = 0;
    while i < p.requests.len() {
        answers.push(one::<S>(secrets, p, i));
        i += 1;
    }
    reply(p, &answers)
}

/// All checks of an Authorization value. `keys` belong to `o.keys`, in order. What remains is to record the nonce.
pub fn admit<S: Scheme>(o: &Origin, keys: &[S::Eval], field: &[u8], now: u64) -> Result<Claim, Error> {
    let c = read_credential(field)?;
    let claim = check(o, &c, now)?;
    if claim.key < keys.len() && S::verify(&keys[claim.key], &claim.input, &claim.info, &claim.auth) {
        Ok(claim)
    } else {
        Err(Error::Forged)
    }
}
