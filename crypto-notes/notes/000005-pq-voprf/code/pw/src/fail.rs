//! Errors.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A message, record or argument has the wrong form.
    Malformed,
    /// Wrong password or unknown account.
    Denied,
    /// Too many evaluations. Try again after this many seconds.
    Limited(u64),
    /// The message names keys that this party does not hold.
    UnknownKey,
    /// The account exists, or its record changed during the exchange.
    Conflict,
    /// The server's answers are not those of its published key.
    BadServer,
    /// The OPRF refused. The host knows why.
    Oprf,
    /// The host failed: randomness, memory or storage.
    Host,
}

/// Fails with `e` unless `ok`.
pub fn check(e: Error, ok: bool) -> Result<(), Error> {
    if ok { Ok(()) } else { Err(e) }
}

pub fn need<T>(e: Error, x: Option<T>) -> Result<T, Error> {
    match x {
        Some(x) => Ok(x),
        None => Err(e),
    }
}
