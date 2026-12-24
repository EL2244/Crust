//! A bound on the responses that the web server refuses (SPEC 10). The last step of an enrolment or a check takes a
//! unit from the service's bucket before it calls Finalize. Unless the answer was refused, it gives the unit back
//! before Argon2id, so that the calls of strangers do not hold it for long.

use crate::fail::Error;
use crate::harden::{self, Opened, Waiting};
use crate::host::Host;
use crate::quota::{Rate, charge};
use crate::session::agree;
use alloc::vec::Vec;

/// Buckets by the number of the server, zero at first; the web server has one service, number 0. No other caller
/// changes an entry between `read` and `write`, and every `read` that succeeds is followed by a `write`.
pub trait Ledger {
    fn read(&mut self, server: usize) -> Result<u64, Error>;
    /// Stores the entry durably.
    fn write(&mut self, server: usize, full_at: u64) -> Result<(), Error>;
}

/// The ledger with its rate and the time.
pub struct Limit<L> {
    pub ledger: L,
    pub rate: Rate,
    pub now: u64,
}

/// A step that was refused returns its session unused.
pub enum Step<T, S> {
    Done(T),
    Refused(Error, S),
}

fn reserve<L: Ledger>(l: &mut Limit<L>, server: usize) -> Result<(), Error> {
    let old = l.ledger.read(server)?;
    match charge([l.rate, l.rate], [old, old], 1, l.now) {
        Ok(new) => l.ledger.write(server, new[0]),
        Err(e) => {
            l.ledger.write(server, old)?;
            Err(e)
        }
    }
}

fn give_back<L: Ledger>(l: &mut Limit<L>, server: usize) -> Result<(), Error> {
    let old = l.ledger.read(server)?;
    l.ledger.write(server, old.saturating_sub(l.rate.every_ms))
}

/// If storage fails, the unit stays taken.
fn settle<L: Ledger>(l: &mut Limit<L>, server: usize, refused: bool) {
    if !refused {
        let _ = give_back(l, server);
    }
}

fn bad<T>(r: &Result<T, Error>) -> bool {
    match r {
        Err(Error::BadServer) => true,
        _ => false,
    }
}

pub fn enrolled<H: Host, L: Ledger>(
    h: &mut H,
    l: &mut Limit<L>,
    p: Waiting<H::State>,
    secret: &[u8],
    response: &[u8],
) -> Step<Result<Vec<u8>, Error>, Waiting<H::State>> {
    match reserve(l, 0) {
        Ok(()) => {
            let y = agree(h, p.states, response);
            settle(l, 0, bad(&y));
            match y {
                Ok(y) => Step::Done(harden::sealed(h, p.account, p.x, p.tag, p.record, secret, &y)),
                Err(e) => Step::Done(Err(e)),
            }
        }
        Err(e) => Step::Refused(e, p),
    }
}

pub fn verified<H: Host, L: Ledger>(
    h: &mut H,
    l: &mut Limit<L>,
    p: Waiting<H::State>,
    stale: bool,
    response: &[u8],
) -> Step<Result<Opened, Error>, Waiting<H::State>> {
    match reserve(l, 0) {
        Ok(()) => {
            let y = agree(h, p.states, response);
            settle(l, 0, bad(&y));
            match y {
                Ok(y) => Step::Done(harden::opened(h, p.account, p.x, p.tag, p.record, stale, &y)),
                Err(e) => Step::Done(Err(e)),
            }
        }
        Err(e) => Step::Refused(e, p),
    }
}
