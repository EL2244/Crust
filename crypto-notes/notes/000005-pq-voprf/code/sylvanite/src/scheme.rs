//! Not part of the API: the suites, chosen at run time.
//! Callers of `Dispatch` must pass fresh uniform coins and validated references only.
//! The logic is in code/core/src/scheme.rs.

use sylvanite_core::params::DIGEST_BYTES;
use crate::{Coins, Error, Output};
use crate::latch::Latch;
use alloc::{boxed::Box, string::String, sync::Arc, vec, vec::Vec};
use sylvanite_core::api;
use sylvanite_core::scheme::{self as base, Erase, Plain};
use sylvanite_core::sum::{self, Sum};
use sylvanite_ct::guard::guarded;
use zeroize::{Zeroize, Zeroizing};

pub use base::{Scheme as Schemes, Shape};

/// `Coins` behind a trait object.
pub trait Entropy: crate::coins::Unmixed {
    fn fill(&mut self, out: &mut [u8]) -> Result<(), Error>;
}

impl<R: Coins> Entropy for R {
    fn fill(&mut self, out: &mut [u8]) -> Result<(), Error> {
        self.coins(out)
    }
}

pub(crate) struct Source<'a>(pub(crate) &'a mut dyn Entropy);

impl sylvanite_core::error::Rand for Source<'_> {
    fn draw(&mut self, n: usize) -> Option<Vec<u8>> {
        let mut b = Zeroizing::new(vec![0; n]);
        (n == 0 || self.0.fill(&mut b).is_ok()).then(|| core::mem::take(&mut *b))
    }
}

#[derive(Clone)]
pub struct Key(pub(crate) Arc<api::PublicKey>);
// Secrets are boxed, so that moving these values copies none.
pub struct State(pub(crate) Key, pub(crate) Box<api::Session>);
pub struct Secret(pub(crate) Box<api::Server>, Latch);
pub struct Eval(pub(crate) Box<api::Evaluator>, Latch);

/// Both loads of a key copy p and g from the same constants of the program. A lasting fault in these would give away
/// the key, so test 2^(g l) = 1.
fn field_ok(code: u8) -> Result<(), Error> {
    let cx = api::context(code).ok_or(Error::Fault)?;
    let cx = sylvanite_ct::hide_ref(&cx);
    let y = cx.order_all(&cx.chi_all(&[cx.fc.from_wide(&[2])]));
    if cx.fc.eq(&y[0], &cx.fc.from_wide(&[1])) == 1 { Ok(()) } else { Err(Error::Fault) }
}

impl Key {
    pub fn blind(&self, inputs: &[&[u8]], info: &[u8], rng: &mut dyn Entropy) -> Result<(Vec<u8>, State), Error> {
        guarded(|| {
            let inputs = inputs.iter().map(|x| x.to_vec()).collect();
            let (request, state) = base::blind_with::<Plain, _>(&self.0, inputs, info, &mut Source(rng))?;
            Ok((request, State(self.clone(), Box::new(state))))
        })
    }
}

impl State {
    pub fn finalize(mut self, response: &[u8]) -> Result<Vec<Output>, Error> {
        guarded(|| {
            let out = Zeroizing::new(Plain::finalize(&self.0.0, &mut self.1, response)?);
            Ok(out.iter().map(|x| Output::new(*x)).collect())
        })
    }
}

impl Secret {
    fn value(&self) -> Sum {
        sum::server(&self.0)
    }

    fn load(code: u8, sk: &[u8]) -> Result<Self, Error> {
        Plain::load(code, sk).map(|k| Secret(Box::new(k), Latch::new()))
    }

    /// With the check value of a second load, if it is this key's too.
    fn sealed(mut self, code: u8, sk: &[u8]) -> Result<Self, Error> {
        self.1.store(Self::load(code, sk).or(Err(Error::Fault))?.value());
        self.run(|_| field_ok(code))?;
        Ok(self)
    }

    pub(crate) fn made(code: u8, (k, pk): (api::Server, Vec<u8>)) -> Result<(Self, Vec<u8>), Error> {
        let s = Secret(Box::new(k), Latch::new());
        let sk = s.to_bytes();
        Ok((s.sealed(code, &sk)?, pk))
    }

    /// A call under the latch.
    pub(crate) fn run<T: Zeroize>(&self, f: impl FnOnce(&api::Server) -> Result<T, Error>) -> Result<T, Error> {
        self.1.run(self, Self::value, || f(&self.0))
    }

    pub fn key_ref(&self) -> Vec<u8> {
        Plain::secret_ref(&self.0)
    }

    pub fn to_bytes(&self) -> Zeroizing<Vec<u8>> {
        guarded(|| Zeroizing::new(Plain::secret_bytes(&self.0)))
    }

    pub fn evaluation_key(&self) -> Zeroizing<Vec<u8>> {
        guarded(|| Zeroizing::new(Plain::evaluation_key(&self.0)))
    }

    pub fn blind_evaluate(&self, request: &[u8], info: &[u8]) -> Result<Vec<u8>, Error> {
        self.run(|k| Plain::blind_evaluate(k, request, info))
    }

    /// Whether a call has met a fault. Every evaluation is refused from then on.
    pub fn faulted(&self) -> bool {
        self.1.closed()
    }
}

impl Eval {
    fn value(&self) -> Sum {
        sum::evaluator(&self.0)
    }

    fn load(code: u8, ek: &[u8]) -> Result<Self, Error> {
        Plain::evaluator(code, ek).map(|k| Eval(Box::new(k), Latch::new()))
    }

    fn sealed(mut self, code: u8, ek: &[u8]) -> Result<Self, Error> {
        self.1.store(Self::load(code, ek).or(Err(Error::Fault))?.value());
        self.run(|_| field_ok(code))?;
        Ok(self)
    }

    fn run<T: Zeroize>(&self, f: impl FnOnce(&api::Evaluator) -> Result<T, Error>) -> Result<T, Error> {
        self.1.run(self, Self::value, || f(&self.0))
    }

    pub fn key_ref(&self) -> Vec<u8> {
        Plain::eval_ref(&self.0)
    }

    pub fn evaluate(&self, input: &[u8], info: &[u8]) -> Result<Output, Error> {
        self.run(|k| Plain::evaluate(k, input, info).map(Output::new))
    }

    /// Whether `output` is the output for this input, in constant time. False on any error.
    pub fn verify(&self, input: &[u8], info: &[u8], output: &[u8]) -> bool {
        self.run(|k| Ok(Plain::verify(k, input, info, output))) == Ok(true)
    }

    pub fn faulted(&self) -> bool {
        self.1.closed()
    }
}

impl Drop for State {
    fn drop(&mut self) {
        Plain::erase_state(&mut self.1)
    }
}

impl Drop for Secret {
    fn drop(&mut self) {
        Plain::erase_secret(&mut self.0)
    }
}

impl Drop for Eval {
    fn drop(&mut self) {
        Plain::erase_eval(&mut self.0)
    }
}

/// A suite, by its id.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Scheme(u8);

impl Scheme {
    /// None if the code is unknown.
    pub fn from_code(code: u8) -> Option<Self> {
        base::known(code).then_some(Scheme(code))
    }

    pub fn code(self) -> u8 {
        self.0
    }

    pub fn shape(self) -> Shape {
        base::shape(self.0).expect("known code")
    }

    pub fn name(self) -> String {
        base::name(self.0).into_iter().map(char::from).collect()
    }

    pub fn from_name(name: &str) -> Option<Self> {
        base::code_of(name.as_bytes()).map(Scheme)
    }

    pub fn generate(self, rng: &mut dyn Entropy) -> Result<(Secret, Vec<u8>), Error> {
        guarded(|| Secret::made(self.0, base::generate_with::<Plain, _>(self.0, &mut Source(rng))?))
    }
}

/// The suites for code that is generic over the core's trait. Stack and registers are erased after each call on
/// secrets, keys and states on drop; the bytes that calls return are the caller's to erase.
pub struct Dispatch;

impl base::Scheme for Dispatch {
    type Key = Key;
    type State = State;
    type Secret = Secret;
    type Eval = Eval;

    fn validate(code: u8, pk: &[u8], key_ref: &[u8]) -> Result<Key, Error> {
        Ok(Key(Arc::new(Plain::validate(code, pk, key_ref)?)))
    }
    fn shorten(code: u8, pk: &[u8]) -> Result<Vec<u8>, Error> {
        Plain::shorten(code, pk)
    }
    fn from_short(code: u8, short: &[u8], validated: &[u8]) -> Result<Key, Error> {
        Ok(Key(Arc::new(Plain::from_short(code, short, validated)?)))
    }
    fn blind_coins(key: &Key) -> usize {
        Plain::blind_coins(&key.0)
    }
    fn blind(key: &Key, inputs: Vec<Vec<u8>>, info: &[u8], coins: &[u8]) -> Result<(Vec<u8>, State), Error> {
        guarded(|| Plain::blind(&key.0, inputs, info, coins).map(|(r, s)| (r, State(key.clone(), Box::new(s)))))
    }
    fn finalize(key: &Key, state: &mut State, response: &[u8]) -> Result<Vec<[u8; DIGEST_BYTES]>, Error> {
        guarded(|| Plain::finalize(&key.0, &mut state.1, response))
    }
    fn generate_coins(code: u8) -> usize {
        Plain::generate_coins(code)
    }
    fn generate(code: u8, coins: &[u8]) -> Result<(Secret, Vec<u8>), Error> {
        guarded(|| Secret::made(code, Plain::generate(code, coins)?))
    }
    fn load(code: u8, sk: &[u8]) -> Result<Secret, Error> {
        guarded(|| Secret::load(code, sk)?.sealed(code, sk))
    }
    fn secret_ref(key: &Secret) -> Vec<u8> {
        key.key_ref()
    }
    fn secret_bytes(key: &Secret) -> Vec<u8> {
        guarded(|| Plain::secret_bytes(&key.0))
    }
    fn evaluation_key(key: &Secret) -> Vec<u8> {
        guarded(|| Plain::evaluation_key(&key.0))
    }
    fn blind_evaluate(key: &Secret, request: &[u8], info: &[u8]) -> Result<Vec<u8>, Error> {
        key.blind_evaluate(request, info)
    }
    fn evaluator(code: u8, ek: &[u8]) -> Result<Eval, Error> {
        guarded(|| Eval::load(code, ek)?.sealed(code, ek))
    }
    fn eval_ref(key: &Eval) -> Vec<u8> {
        key.key_ref()
    }
    fn evaluate(key: &Eval, input: &[u8], info: &[u8]) -> Result<[u8; DIGEST_BYTES], Error> {
        key.run(|k| Plain::evaluate(k, input, info))
    }
    fn verify(key: &Eval, input: &[u8], info: &[u8], output: &[u8]) -> bool {
        key.verify(input, info, output)
    }
}
