//! What the web server and the service need from outside.

use crate::fail::Error;
use crate::stretch::Stretch;
use alloc::vec::Vec;

/// What a key reference says about its scheme; lengths in bytes.
#[derive(Clone, Copy)]
pub struct Shape {
    pub verifiable: bool,
    pub min_request: usize,
    pub max_request: usize,
    pub response: usize,
}

/// Randomness, Argon2id and the OPRF with one input per request. `rand` and `hard` fail only with `Host`.
pub trait Host {
    /// A validated public key, a client's session and a secret key.
    type Key;
    type State;
    type Secret;
    fn rand(&mut self, n: usize) -> Result<Vec<u8>, Error>;
    fn hard(&mut self, costs: Stretch, salt: &[u8], input: &[u8]) -> Result<Vec<u8>, Error>;
    fn shape(&self, kref: &[u8]) -> Option<Shape>;
    fn blind(&mut self, key: &Self::Key, tag: &[u8], x: &[u8]) -> Option<(Vec<u8>, Self::State)>;
    fn finalize(&mut self, state: Self::State, response: &[u8]) -> Option<Vec<u8>>;
    fn evaluate(&mut self, key: &Self::Secret, tag: &[u8], request: &[u8]) -> Option<Vec<u8>>;
}

/// A key with its reference.
pub struct Named<K> {
    pub kref: Vec<u8>,
    pub key: K,
}
