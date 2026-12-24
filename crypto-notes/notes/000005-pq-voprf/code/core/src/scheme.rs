//! The choice of a suite at run time. A code is the suite's id.

use crate::api::{self, DigestBytes};
use crate::erase;
use crate::error::{ApiError, Rand};
use crate::params::{DIGEST_BYTES, HW, MODE_PLAIN, REF_LEN};
use crate::sizes;
use crate::suites::suite;
use alloc::vec::Vec;
use sylvanite_ct::public_slice;

/// Properties of a scheme; lengths in bytes.
#[derive(Clone, Copy)]
pub struct Shape {
    pub outputs: usize,
    pub tagged: bool,
    pub verifiable: bool,
    pub key_ref: usize,
    pub max_public_key: usize,
    pub min_request: usize,
    pub max_request: usize,
    pub response: usize,
    /// The digest of the suite's constants.
    pub parameters: [u64; HW],
}

/// Whether the code names a suite.
pub fn known(code: u8) -> bool {
    2 <= code && code <= 5
}

pub fn shape(code: u8) -> Option<Shape> {
    let Some(s) = suite(code) else { return None };
    Some(Shape {
        outputs: s.n_main,
        tagged: s.tau == 2,
        verifiable: s.mode != MODE_PLAIN,
        key_ref: REF_LEN,
        max_public_key: sizes::max_public_key(&s),
        min_request: sizes::min_request(&s),
        max_request: sizes::max_request(&s),
        response: sizes::response(&s),
        parameters: s.pd,
    })
}

/// The name of a known code.
pub fn name(code: u8) -> Vec<u8> {
    match code {
        2 => b"P192T".to_vec(),
        3 => b"V192".to_vec(),
        4 => b"V192T".to_vec(),
        _ => b"B192".to_vec(),
    }
}

/// Whether b, with its letters in upper case, equals a.
fn equal_upper(a: &[u8], b: &[u8]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        let c = b[i];
        let up = if b'a' <= c && c <= b'z' { c - 32 } else { c };
        same = a[i] == up;
        i += 1;
    }
    same
}

/// The code with this name, in upper or lower case.
pub fn code_of(text: &[u8]) -> Option<u8> {
    public_slice(text);
    let mut r = None;
    let mut code = 2;
    while code <= 5 {
        if equal_upper(&name(code), text) {
            r = Some(code);
        }
        code += 1;
    }
    r
}

/// A set of schemes. `coins` are fresh uniform bytes, as many as the `*_coins` function says.
pub trait Scheme {
    type Key;
    type State;
    type Secret;
    type Eval;
    fn validate(code: u8, pk: &[u8], key_ref: &[u8]) -> Result<Self::Key, ApiError>;
    fn shorten(code: u8, pk: &[u8]) -> Result<Vec<u8>, ApiError>;
    fn from_short(code: u8, short: &[u8], validated: &[u8]) -> Result<Self::Key, ApiError>;
    fn blind_coins(key: &Self::Key) -> usize;
    fn blind(key: &Self::Key, inputs: Vec<Vec<u8>>, info: &[u8], coins: &[u8]) -> Result<(Vec<u8>, Self::State), ApiError>;
    fn finalize(key: &Self::Key, state: &mut Self::State, response: &[u8]) -> Result<Vec<DigestBytes>, ApiError>;
    fn generate_coins(code: u8) -> usize;
    fn generate(code: u8, coins: &[u8]) -> Result<(Self::Secret, Vec<u8>), ApiError>;
    fn load(code: u8, sk: &[u8]) -> Result<Self::Secret, ApiError>;
    fn secret_ref(key: &Self::Secret) -> Vec<u8>;
    fn secret_bytes(key: &Self::Secret) -> Vec<u8>;
    fn evaluation_key(key: &Self::Secret) -> Vec<u8>;
    fn blind_evaluate(key: &Self::Secret, request: &[u8], info: &[u8]) -> Result<Vec<u8>, ApiError>;
    fn evaluator(code: u8, ek: &[u8]) -> Result<Self::Eval, ApiError>;
    fn eval_ref(key: &Self::Eval) -> Vec<u8>;
    fn evaluate(key: &Self::Eval, input: &[u8], info: &[u8]) -> Result<DigestBytes, ApiError>;
    fn verify(key: &Self::Eval, input: &[u8], info: &[u8], output: &[u8]) -> bool;
}

/// For destructors only: an erased key is not refused.
pub trait Erase: Scheme {
    fn erase_state(state: &mut Self::State);
    fn erase_secret(key: &mut Self::Secret);
    fn erase_eval(key: &mut Self::Eval);
}

/// Blind with fresh coins.
pub fn blind_with<S: Scheme, R: Rand>(
    key: &S::Key,
    mut inputs: Vec<Vec<u8>>,
    info: &[u8],
    rng: &mut R,
) -> Result<(Vec<u8>, S::State), ApiError> {
    match rng.draw(S::blind_coins(key)) {
        Some(mut coins) => {
            let r = S::blind(key, inputs, info, &coins);
            erase::bytes(&mut coins);
            r
        }
        None => {
            erase::strings(&mut inputs);
            Err(ApiError::Rng)
        }
    }
}

/// Key generation with fresh coins.
pub fn generate_with<S: Scheme, R: Rand>(code: u8, rng: &mut R) -> Result<(S::Secret, Vec<u8>), ApiError> {
    let Some(mut coins) = rng.draw(S::generate_coins(code)) else { return Err(ApiError::Rng) };
    let r = S::generate(code, &coins);
    erase::bytes(&mut coins);
    r
}

fn seed_coins(coins: &[u8]) -> Option<DigestBytes> {
    if coins.len() != DIGEST_BYTES {
        return None;
    }
    let mut out = [0u8; DIGEST_BYTES];
    out.copy_from_slice(coins);
    Some(out)
}

/// The four suites.
pub struct Plain;

impl Scheme for Plain {
    type Key = api::PublicKey;
    type State = api::Session;
    type Secret = api::Server;
    type Eval = api::Evaluator;

    fn validate(code: u8, pk: &[u8], key_ref: &[u8]) -> Result<api::PublicKey, ApiError> {
        match api::parse_ref(key_ref) {
            Ok(r) => api::PublicKey::validate(code, pk, &r),
            Err(_) => Err(ApiError::InvalidKey),
        }
    }

    fn shorten(code: u8, pk: &[u8]) -> Result<Vec<u8>, ApiError> {
        api::PublicKey::shorten(code, pk)
    }

    fn from_short(code: u8, short: &[u8], validated: &[u8]) -> Result<api::PublicKey, ApiError> {
        match api::parse_ref(validated) {
            Ok(r) => api::PublicKey::from_short(code, short, &r),
            Err(_) => Err(ApiError::InvalidKey),
        }
    }

    fn blind_coins(_key: &api::PublicKey) -> usize {
        DIGEST_BYTES
    }

    fn blind(key: &api::PublicKey, inputs: Vec<Vec<u8>>, info: &[u8], coins: &[u8]) -> Result<(Vec<u8>, api::Session), ApiError> {
        match seed_coins(coins) {
            Some(rnd) => key.blind(inputs, info, &rnd),
            None => Err(ApiError::Rng),
        }
    }

    fn finalize(key: &api::PublicKey, state: &mut api::Session, response: &[u8]) -> Result<Vec<DigestBytes>, ApiError> {
        key.finalize(state, response)
    }

    fn generate_coins(_code: u8) -> usize {
        DIGEST_BYTES
    }

    fn generate(code: u8, coins: &[u8]) -> Result<(api::Server, Vec<u8>), ApiError> {
        match seed_coins(coins) {
            Some(seed) => api::Server::generate(code, &seed),
            None => Err(ApiError::Rng),
        }
    }

    fn load(code: u8, sk: &[u8]) -> Result<api::Server, ApiError> {
        api::Server::load(code, sk)
    }

    fn secret_ref(key: &api::Server) -> Vec<u8> {
        key.key_ref().to_vec()
    }

    fn secret_bytes(key: &api::Server) -> Vec<u8> {
        key.to_bytes()
    }

    fn evaluation_key(key: &api::Server) -> Vec<u8> {
        key.evaluation_key()
    }

    fn blind_evaluate(key: &api::Server, request: &[u8], info: &[u8]) -> Result<Vec<u8>, ApiError> {
        key.blind_evaluate(request, info)
    }

    fn evaluator(code: u8, ek: &[u8]) -> Result<api::Evaluator, ApiError> {
        api::Evaluator::load(code, ek)
    }

    fn eval_ref(key: &api::Evaluator) -> Vec<u8> {
        key.key_ref().to_vec()
    }

    fn evaluate(key: &api::Evaluator, input: &[u8], info: &[u8]) -> Result<DigestBytes, ApiError> {
        key.evaluate(input, info)
    }

    fn verify(key: &api::Evaluator, input: &[u8], info: &[u8], output: &[u8]) -> bool {
        key.verify(input, info, output)
    }
}

impl Erase for Plain {
    fn erase_state(state: &mut api::Session) {
        state.erase()
    }

    fn erase_secret(key: &mut api::Server) {
        key.erase()
    }

    fn erase_eval(key: &mut api::Evaluator) {
        key.erase()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_letters_change_case() {
        for c in 0..=255u8 {
            for up in 0..=255u8 {
                assert_eq!(equal_upper(&[up], &[c]), up == c.to_ascii_uppercase());
            }
        }
    }
}
