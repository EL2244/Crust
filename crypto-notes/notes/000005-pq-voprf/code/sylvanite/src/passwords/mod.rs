//! Password hardening after Pythia: a web server ([`Door`]) stores records that open only with a remote,
//! rate-limited [`Service`] or its key. The service sees no passwords. A right password gives the account's data key.
//! See examples/hardening.rs and writeup/USE.md. Normalise names and passwords first (RFC 8265), and install
//! `Wiping` as the allocator.
//!
//! The state machines are in sylvanite-pw. This module adds randomness, Argon2id, storage, locks and erasure, and decides
//! on imports, resets and the reserve for renewals.

mod door;
mod keys;
mod legacy;
mod limit;
mod quota;
mod service;
mod store;

pub use door::{Call, Door, Renewal, Step, init};
pub use keys::{Key, SecretKey, key_of};
pub use legacy::is_imported;
pub use limit::Failures;
pub use quota::{Quota, Rate};
pub use service::Service;
pub use store::{Directory, Memory, Store};

use crate::scheme::{Entropy, State};
use crate::rand_core::{TryCryptoRng, TryRng};
use argon2::{Algorithm, Argon2, Block, Params, Version};
use std::fmt;
use crate::guarded;
use sylvanite_pw::{fail, host, refs, stretch, strings::same};
use zeroize::{Zeroize, Zeroizing};
use sylvanite_core::params::DIGEST_BYTES;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// A message, record or argument has the wrong form.
    Malformed,
    /// Wrong password or unknown account.
    Denied,
    /// The service's quota is spent. Try again after this many seconds.
    Limited(u64),
    /// The web server refused too many answers and stops all calls for this many seconds.
    Halted(u64),
    /// The message names keys that this party does not hold.
    UnknownKey,
    /// The account exists, or its record changed during the exchange.
    Conflict,
    /// The service's answer is not that of its published key, which counts as a failure.
    BadServer,
    /// The service gave no answer, or one of the wrong length. This is no verdict.
    Unreachable,
    /// Storage failed, or a record is damaged. Nothing was released.
    Storage,
    /// Argon2id could not get its memory.
    Memory,
    Oprf(crate::Error),
}

impl From<crate::Error> for Error {
    fn from(e: crate::Error) -> Self {
        match e {
            crate::Error::Verify => Error::BadServer,
            e => Error::Oprf(e),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Malformed => f.write_str("malformed message"),
            Error::Denied => f.write_str("wrong password or unknown account"),
            Error::Limited(s) => write!(f, "too many attempts; try again in {s} s"),
            Error::Halted(s) => write!(f, "too many refused answers; all calls stop for {s} s"),
            Error::UnknownKey => f.write_str("the key is unknown or no longer in use"),
            Error::Conflict => f.write_str("the account exists or has changed"),
            Error::BadServer => f.write_str("the server did not answer with its published key"),
            Error::Unreachable => f.write_str("the server could not be reached, or failed"),
            Error::Storage => f.write_str("storage failed"),
            Error::Memory => f.write_str("not enough memory for Argon2id"),
            Error::Oprf(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;

/// Which way a message takes to the service. Carry it along, for example as two paths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    Evaluate,
    Move,
}

type Rng<'a> = &'a mut dyn Entropy;

impl From<fail::Error> for Error {
    fn from(e: fail::Error) -> Self {
        match e {
            fail::Error::Malformed => Error::Malformed,
            fail::Error::Denied => Error::Denied,
            fail::Error::Limited(s) => Error::Limited(s),
            fail::Error::UnknownKey => Error::UnknownKey,
            fail::Error::Conflict => Error::Conflict,
            fail::Error::BadServer => Error::BadServer,
            fail::Error::Oprf => Error::Oprf(crate::Error::InvalidRequest),
            fail::Error::Host => Error::Storage,
        }
    }
}

/// A 32-byte key for the application. It lives on the heap, so that moves leave no copies.
#[derive(Default)]
pub struct Secret(Box<Zeroizing<[u8; 32]>>);

impl Secret {
    fn copy(bytes: &[u8]) -> Self {
        let mut s = Secret::default();
        guarded(|| s.0.copy_from_slice(bytes));
        s
    }
}

impl Clone for Secret {
    fn clone(&self) -> Self {
        Self::copy(&self[..])
    }
}

impl std::ops::Deref for Secret {
    type Target = [u8; 32];
    fn deref(&self) -> &[u8; 32] {
        &self.0
    }
}

impl PartialEq for Secret {
    fn eq(&self, other: &Self) -> bool {
        guarded(|| same(&self[..], &other[..]))
    }
}

impl Eq for Secret {}

impl fmt::Debug for Secret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Secret(..)")
    }
}

/// Argon2id costs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stretch(stretch::Stretch);

impl Default for Stretch {
    /// The second recommendation of RFC 9106: 64 MiB, 3 passes, 4 lanes.
    fn default() -> Self {
        Stretch(stretch::Stretch {
            kib: 1 << 16,
            passes: 3,
            lanes: 4,
        })
    }
}

impl Stretch {
    /// The cheapest setting that is accepted: 19 MiB, 2 passes, 1 lane.
    pub const MIN: Stretch = Stretch(stretch::Stretch {
        kib: 19 << 10,
        passes: 2,
        lanes: 1,
    });

    /// Refuses less memory or work than `MIN`, more than 2 GiB, more than 4 GiB over all passes,
    /// or lanes outside 1..=16.
    pub fn new(kib: u32, passes: u32, lanes: u32) -> Result<Self> {
        Ok(Stretch(stretch::Stretch::new(kib, passes, lanes)?))
    }
}

/// The host of sylvanite-pw. It keeps the cause of a failure.
struct Local<'a> {
    rng: Rng<'a>,
    fault: Option<Error>,
    refused: Option<Error>,
    /// Argon2id's memory, erased after each use.
    memory: Vec<Block>,
}

impl Local<'_> {
    fn note<T>(&mut self, r: Result<T>) -> Option<T> {
        r.map_err(|e| match e {
            Error::Memory | Error::Oprf(crate::Error::Rng | crate::Error::Fault) => {
                self.fault = Some(e)
            }
            e => self.refused = Some(e),
        })
        .ok()
    }

    /// The old hash of an imported record, or without settings one that takes as long.
    fn legacy(&mut self, settings: Option<&[u8]>, most: Stretch, password: &[u8]) -> std::result::Result<Vec<u8>, fail::Error> {
        let idle = [&most.0.bytes()[..], &[32; 17]].concat();
        let read = legacy::read(settings.unwrap_or(&idle), Some(most));
        let done = read.and_then(|(params, salt)| argon2id(params, salt, password, &mut self.memory));
        self.note(done).ok_or(fail::Error::Host)
    }

    /// A fault of the host comes first.
    fn cause(&self, e: fail::Error) -> Error {
        let refused = self.refused.filter(|_| e == fail::Error::Oprf);
        self.fault.or(refused).unwrap_or(e.into())
    }
}

/// For calls that draw nothing.
struct Dry;

impl TryRng for Dry {
    type Error = std::fmt::Error;
    fn try_next_u32(&mut self) -> std::result::Result<u32, Self::Error> {
        Err(std::fmt::Error)
    }
    fn try_next_u64(&mut self) -> std::result::Result<u64, Self::Error> {
        Err(std::fmt::Error)
    }
    fn try_fill_bytes(&mut self, _: &mut [u8]) -> std::result::Result<(), Self::Error> {
        Err(std::fmt::Error)
    }
}

impl TryCryptoRng for Dry {}

/// Messages that carry requests or responses are shorter than 8 MiB.
fn message(m: &[u8]) -> Result<()> {
    if m.len() < 1 << 23 {
        Ok(())
    } else {
        Err(Error::Malformed)
    }
}

/// The proofs assume that other strings from outside are shorter than 1 MiB.
fn small(x: &[u8]) -> Result<()> {
    if x.len() < 1 << 20 {
        Ok(())
    } else {
        Err(Error::Malformed)
    }
}

/// Runs one call of sylvanite-pw.
fn run<T>(
    rng: Option<Rng>,
    inputs: &[&[u8]],
    f: impl FnOnce(&mut Local) -> std::result::Result<T, fail::Error>,
) -> Result<T> {
    inputs.iter().try_for_each(|x| small(x))?;
    let mut dry = Dry;
    let mut h = Local {
        rng: match rng {
            Some(r) => r,
            None => &mut dry,
        },
        fault: None,
        refused: None,
        memory: Vec::new(),
    };
    guarded(|| f(&mut h).map_err(pack)).map_err(|e| h.cause(unpack(e)))
}

const PLAIN: [fail::Error; 7] = {
    use fail::Error::*;
    [Malformed, Denied, UnknownKey, Conflict, BadServer, Oprf, Host]
};

/// An error leaves the guard with all its bytes defined: the unused field of a variant may hold a stale secret.
fn pack(e: fail::Error) -> [u64; 2] {
    match e {
        fail::Error::Limited(s) => [7, s],
        e => [PLAIN.iter().position(|&x| x == e).unwrap_or(6) as u64, 0],
    }
}

fn unpack([k, s]: [u64; 2]) -> fail::Error {
    PLAIN.get(k as usize).copied().unwrap_or(fail::Error::Limited(s))
}

fn argon2id(params: Params, salt: &[u8], input: &[u8], memory: &mut Vec<Block>) -> Result<Vec<u8>> {
    let more = params.block_count().saturating_sub(memory.len());
    memory.try_reserve_exact(more).map_err(|_| Error::Memory)?;
    memory.resize(memory.len() + more, Block::default());
    let mut out = vec![0; params.output_len().unwrap_or(DIGEST_BYTES)];
    let done = Argon2::new(Algorithm::Argon2id, Version::V0x13, params).hash_password_into_with_memory(
        input,
        salt,
        &mut out,
        &mut memory[..],
    );
    memory.iter_mut().for_each(Zeroize::zeroize);
    done.map(|()| out).map_err(|_| Error::Malformed)
}

impl host::Host for Local<'_> {
    type Key = Key;
    type State = State;
    type Secret = SecretKey;

    fn rand(&mut self, n: usize) -> std::result::Result<Vec<u8>, fail::Error> {
        let mut b = vec![0; n];
        let done = self.rng.fill(&mut b).map(|()| b).map_err(Error::Oprf);
        self.note(done).ok_or(fail::Error::Host)
    }

    fn hard(
        &mut self,
        c: stretch::Stretch,
        salt: &[u8],
        y: &[u8],
    ) -> std::result::Result<Vec<u8>, fail::Error> {
        // No call has such arguments: all costs pass Stretch::new, and salts have 32 bytes.
        if stretch::Stretch::new(c.kib, c.passes, c.lanes).is_err() || salt.len() != 32 {
            return Err(fail::Error::Host);
        }
        let params = Params::new(c.kib, c.passes, c.lanes, Some(DIGEST_BYTES)).map_err(|_| Error::Malformed);
        let done = params.and_then(|p| argon2id(p, salt, y, &mut self.memory));
        self.note(done).ok_or(fail::Error::Host)
    }

    fn shape(&self, kref: &[u8]) -> Option<host::Shape> {
        refs::lengths(kref)
    }

    fn blind(&mut self, key: &Key, tag: &[u8], x: &[u8]) -> Option<(Vec<u8>, Self::State)> {
        let r = key.pk.blind(&[x], tag, self.rng).map_err(Error::Oprf);
        self.note(r)
    }

    fn finalize(&mut self, state: Self::State, response: &[u8]) -> Option<Vec<u8>> {
        Some(state.finalize(response).ok()?.first()?.as_bytes().to_vec())
    }

    fn evaluate(&mut self, key: &SecretKey, tag: &[u8], request: &[u8]) -> Option<Vec<u8>> {
        let r = key.key.blind_evaluate(request, tag).map_err(Error::Oprf);
        self.note(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lengths_at_their_bounds() {
        assert_eq!([message(&vec![0; (1 << 23) - 1]), message(&vec![0; 1 << 23])], [Ok(()), Err(Error::Malformed)]);
        assert_eq!([small(&vec![0; (1 << 20) - 1]), small(&vec![0; 1 << 20])], [Ok(()), Err(Error::Malformed)]);
        assert_eq!(run(None, &[&vec![0; 1 << 20]], |_| Ok(())), Err(Error::Malformed));
    }

    #[test]
    fn errors_pass_the_guard() {
        let all = PLAIN.into_iter().chain([0, 9].map(fail::Error::Limited));
        all.for_each(|e| assert_eq!(run(None, &[], |_| Err::<(), _>(e)), Err(e.into())));
        assert_eq!(pack(fail::Error::Denied), [1, 0]);
        let named = [Error::Malformed, Error::Denied, Error::UnknownKey, Error::Conflict, Error::BadServer, Error::Oprf(crate::Error::InvalidRequest), Error::Storage];
        assert_eq!(PLAIN.map(Error::from), named);
        assert_eq!([crate::Error::Verify, crate::Error::Rng].map(Error::from), [Error::BadServer, Error::Oprf(crate::Error::Rng)]);
    }

    /// A fault of the host replaces any error, and a refusal of the OPRF only the error that stands for it.
    #[test]
    fn causes() {
        let cause = |noted: &[Error], e| run(None, &[], |h| (noted.iter().for_each(|&n| _ = h.note::<()>(Err(n))), Err::<(), _>(e)).1).unwrap_err();
        let refused = Error::Oprf(crate::Error::InvalidInput);
        for fault in [Error::Memory, Error::Oprf(crate::Error::Rng), Error::Oprf(crate::Error::Fault)] {
            assert_eq!(cause(&[fault, refused], fail::Error::Denied), fault);
        }
        assert_eq!([cause(&[refused], fail::Error::Oprf), cause(&[refused], fail::Error::Denied)], [refused, Error::Denied]);
        assert_eq!(run(None, &[], |h| host::Host::rand(h, 1)), Err(Error::Oprf(crate::Error::Rng)));
        assert!(Dry.try_next_u32().is_err() && Dry.try_next_u64().is_err());
    }

    #[test]
    fn argon2id_takes_checked_costs_and_salts_of_32_bytes() {
        let hard = |c, salt| run(None, &[], |h| host::Host::hard(h, c, &vec![1; salt], b"y")).map(|y| y.len());
        let weak = stretch::Stretch { passes: 1, ..Stretch::MIN.0 };
        assert_eq!([hard(Stretch::MIN.0, 32), hard(Stretch::MIN.0, 31), hard(weak, 32)], [Ok(DIGEST_BYTES), Err(Error::Storage), Err(Error::Storage)]);
        assert_eq!(run(None, &[], |h| h.legacy(None, Stretch::MIN, b"")).map(|y| y.len()), Ok(32));
        assert_eq!([Stretch::default(), Stretch::MIN], [Stretch::new(1 << 16, 3, 4).unwrap(), Stretch::new(19 << 10, 2, 1).unwrap()]);
    }

    #[test]
    fn secrets_compare_and_stay_hidden() {
        let s = Secret::copy(&[5; 32]);
        assert!(s == s.clone() && *s.clone() == [5; 32] && s != Secret::default());
        assert_eq!(format!("{s:?} {} {}", Error::Halted(3), Error::Oprf(crate::Error::Rng)), format!("Secret(..) too many refused answers; all calls stop for 3 s {}", crate::Error::Rng));
    }
}
