//! The OPRF operations: from the table and the argument list to the result list.
//! Each comment lists `arguments -> results`; `..` marks a list at the end.

use crate::codec::{bytes, number};
use crate::handles::Table;
use alloc::vec::Vec;
use sylvanite_ct::public_slice;
use sylvanite_core::api::DigestBytes;
use sylvanite_core::error::{ApiError, Rand};
use sylvanite_core::scheme::{self, Scheme};

#[derive(Clone, Copy)]
pub enum Fail {
    /// The number of arguments is wrong, or an argument names no object of the right kind.
    Malformed,
    /// The scheme is unknown.
    Unsupported,
    /// No more objects can be stored.
    Full,
    Oprf(ApiError),
}

/// A state holds the number of its key. `Other` is for the module's other objects, such as its clients.
pub enum Object<K, St, Sk, E, X> {
    Key(K),
    State(u64, St),
    Secret(Sk),
    Eval(E),
    Other(X),
}

pub type Objects<S, X> =
    Table<Object<<S as Scheme>::Key, <S as Scheme>::State, <S as Scheme>::Secret, <S as Scheme>::Eval, X>>;
pub type Reply = Result<Vec<Vec<u8>>, Fail>;

fn one(a: Vec<u8>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    out.push(a);
    out
}

fn two(a: Vec<u8>, b: Vec<u8>) -> Vec<Vec<u8>> {
    let mut out = one(a);
    out.push(b);
    out
}

fn list(all: &[DigestBytes]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < all.len() {
        out.push(all[i].to_vec());
        i += 1;
    }
    out
}

/// The entries from number `from` on.
fn tail(a: &[Vec<u8>], from: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = from;
    while i < a.len() {
        out.push(a[i].clone());
        i += 1;
    }
    out
}

/// Stores x and returns its number in eight bytes.
fn store<T>(t: &mut Table<T>, x: T) -> Result<Vec<u8>, Fail> {
    match t.add(x) {
        Some(h) => Ok(bytes(h)),
        None => Err(Fail::Full),
    }
}

/// object: drops it
pub fn free<T>(t: &mut Table<T>, a: &[Vec<u8>]) -> Reply {
    if a.len() != 1 {
        return Err(Fail::Malformed);
    }
    let Some(h) = number(&a[0]) else { return Err(Fail::Malformed) };
    match t.take(h) {
        Some(_) => Ok(Vec::new()),
        None => Err(Fail::Malformed),
    }
}

/// scheme -> outputs, tagged, longest public key, response length
pub fn shape(a: &[Vec<u8>]) -> Reply {
    if a.len() != 1 {
        return Err(Fail::Malformed);
    }
    let Some(code) = scheme::code_of(&a[0]) else { return Err(Fail::Unsupported) };
    let Some(s) = scheme::shape(code) else { return Err(Fail::Unsupported) };
    let mut out = two(bytes(s.outputs as u64), bytes(s.tagged as u64));
    out.push(bytes(s.max_public_key as u64));
    out.push(bytes(s.response as u64));
    Ok(out)
}

/// scheme, public key, reference -> key
pub fn validate<S: Scheme, X>(t: &mut Objects<S, X>, a: &[Vec<u8>]) -> Reply {
    if a.len() != 3 {
        return Err(Fail::Malformed);
    }
    let Some(code) = scheme::code_of(&a[0]) else { return Err(Fail::Unsupported) };
    match S::validate(code, &a[1], &a[2]) {
        Ok(key) => match store(t, Object::Key(key)) {
            Ok(h) => Ok(one(h)),
            Err(e) => Err(e),
        },
        Err(e) => Err(Fail::Oprf(e)),
    }
}

/// key, tag, inputs.. -> request, state
pub fn blind<S: Scheme, R: Rand, X>(t: &mut Objects<S, X>, rng: &mut R, a: &[Vec<u8>]) -> Reply {
    if a.len() < 2 {
        return Err(Fail::Malformed);
    }
    let Some(k) = number(&a[0]) else { return Err(Fail::Malformed) };
    let r = match t.get(k) {
        Some(Object::Key(key)) => {
            let inputs = tail(a, 2);
            let tag: &[u8] = &a[1];
            public_slice(tag);
            scheme::blind_with::<S, R>(key, inputs, tag, rng)
        }
        _ => return Err(Fail::Malformed),
    };
    match r {
        Ok((request, state)) => match store(t, Object::State(k, state)) {
            Ok(h) => Ok(two(request, h)),
            Err(e) => Err(e),
        },
        Err(e) => Err(Fail::Oprf(e)),
    }
}

fn finish<S: Scheme, X>(t: &Objects<S, X>, k: u64, mut state: S::State, response: &[u8]) -> Reply {
    match t.get(k) {
        Some(Object::Key(key)) => match S::finalize(key, &mut state, response) {
            Ok(all) => Ok(list(&all)),
            Err(e) => Err(Fail::Oprf(e)),
        },
        _ => Err(Fail::Malformed),
    }
}

/// state, response -> outputs.. If there are two arguments and the first is a number, the named object is gone afterwards, whatever it is and
/// whatever the result. The state's key must still be stored.
pub fn finalize<S: Scheme, X>(t: &mut Objects<S, X>, a: &[Vec<u8>]) -> Reply {
    if a.len() != 2 {
        return Err(Fail::Malformed);
    }
    let Some(h) = number(&a[0]) else { return Err(Fail::Malformed) };
    let Some(object) = t.take(h) else { return Err(Fail::Malformed) };
    match *object {
        Object::State(k, state) => finish::<S, X>(t, k, state, &a[1]),
        _ => Err(Fail::Malformed),
    }
}

/// scheme -> secret key, public key
pub fn generate<S: Scheme, R: Rand>(rng: &mut R, a: &[Vec<u8>]) -> Reply {
    if a.len() != 1 {
        return Err(Fail::Malformed);
    }
    let Some(code) = scheme::code_of(&a[0]) else { return Err(Fail::Unsupported) };
    match scheme::generate_with::<S, R>(code, rng) {
        Ok((key, pk)) => Ok(two(S::secret_bytes(&key), pk)),
        Err(e) => Err(Fail::Oprf(e)),
    }
}

fn three(a: Vec<u8>, b: Vec<u8>, c: Vec<u8>) -> Vec<Vec<u8>> {
    let mut out = two(a, b);
    out.push(c);
    out
}

/// scheme, secret key -> server, reference, evaluation key
pub fn server<S: Scheme, X>(t: &mut Objects<S, X>, a: &[Vec<u8>]) -> Reply {
    if a.len() != 2 {
        return Err(Fail::Malformed);
    }
    let Some(code) = scheme::code_of(&a[0]) else { return Err(Fail::Unsupported) };
    match S::load(code, &a[1]) {
        Ok(key) => {
            let key_ref = S::secret_ref(&key);
            let ek = S::evaluation_key(&key);
            match store(t, Object::Secret(key)) {
                Ok(h) => Ok(three(h, key_ref, ek)),
                Err(e) => Err(e),
            }
        }
        Err(e) => Err(Fail::Oprf(e)),
    }
}

fn answer<S: Scheme>(key: &S::Secret, request: &[u8], info: &[u8]) -> Reply {
    match S::blind_evaluate(key, request, info) {
        Ok(response) => Ok(one(response)),
        Err(e) => Err(Fail::Oprf(e)),
    }
}

/// server, tag, request -> response
pub fn blind_evaluate<S: Scheme, X>(t: &Objects<S, X>, a: &[Vec<u8>]) -> Reply {
    if a.len() != 3 {
        return Err(Fail::Malformed);
    }
    let Some(k) = number(&a[0]) else { return Err(Fail::Malformed) };
    match t.get(k) {
        Some(Object::Secret(key)) => answer::<S>(key, &a[2], &a[1]),
        _ => Err(Fail::Malformed),
    }
}

/// scheme, evaluation key -> evaluator
pub fn evaluator<S: Scheme, X>(t: &mut Objects<S, X>, a: &[Vec<u8>]) -> Reply {
    if a.len() != 2 {
        return Err(Fail::Malformed);
    }
    let Some(code) = scheme::code_of(&a[0]) else { return Err(Fail::Unsupported) };
    match S::evaluator(code, &a[1]) {
        Ok(key) => match store(t, Object::Eval(key)) {
            Ok(h) => Ok(one(h)),
            Err(e) => Err(e),
        },
        Err(e) => Err(Fail::Oprf(e)),
    }
}

/// evaluator, tag, input -> output
pub fn evaluate<S: Scheme, X>(t: &Objects<S, X>, a: &[Vec<u8>]) -> Reply {
    if a.len() != 3 {
        return Err(Fail::Malformed);
    }
    let Some(k) = number(&a[0]) else { return Err(Fail::Malformed) };
    match t.get(k) {
        Some(Object::Eval(key)) => match S::evaluate(key, &a[2], &a[1]) {
            Ok(x) => Ok(one(x.to_vec())),
            Err(e) => Err(Fail::Oprf(e)),
        },
        _ => Err(Fail::Malformed),
    }
}
