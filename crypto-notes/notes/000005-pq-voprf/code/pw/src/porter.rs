//! The web server of password hardening as a machine: calls of its users, and the service's answers.

use crate::envelope::ENVELOPE;
use crate::fail::{Error, check, need};
use crate::gate::find;
use crate::harden::{self, Opened, Record, Waiting, Web};
use crate::host::Host;
use crate::limit::{self, Ledger, Limit, Step};
use crate::ready::ready;
use crate::strings::same;
use crate::vault::Cell;
use alloc::vec::Vec;

/// The records by account.
pub trait Records {
    fn get(&mut self, account: &[u8]) -> Result<Option<Vec<u8>>, Error>;
    /// Stores `new` durably if the record still is `old`, and fails with `Conflict` if it is not.
    fn swap(&mut self, account: &[u8], old: &Option<Vec<u8>>, new: &[u8]) -> Result<(), Error>;
}

/// A call at the web server. `Change` keeps the data key.
pub enum Visit {
    Enrol { account: Vec<u8>, password: Vec<u8> },
    Check { account: Vec<u8>, password: Vec<u8> },
    Change { account: Vec<u8>, password: Vec<u8>, new: Vec<u8> },
}

/// A password to set, with the data key, in place of the record `old`. A move (a renewal in SPEC.md) keeps the password and its handle, and
/// so its quota; a change has no handle yet.
pub struct Renewal {
    pub account: Vec<u8>,
    pub password: Vec<u8>,
    pub handle: Option<Vec<u8>>,
    /// The input of the OPRF, for a move.
    pub stale: Option<Vec<u8>>,
    pub secret: Vec<u8>,
    pub old: Vec<u8>,
}

/// A call that waits for the service. `record` is none if nothing can open, and `retired` if that is for want of the
/// key; `new` is the password to set next, if any, and `moves` says that it is the one being checked.
pub enum Errand<S> {
    Check { p: Waiting<S>, record: Option<Vec<u8>>, retired: bool, new: Option<Vec<u8>>, moves: bool },
    Set { p: Waiting<S>, secret: Vec<u8>, old: Option<Vec<u8>> },
}

/// A message for the service; a check that passed and left a password to set; the end of the call, with the data key;
/// or a denial because the record's key is retired. A change is done only when its renewal ends well, or the store fails after writing.
pub enum Next<S> {
    Send(Vec<u8>, Errand<S>),
    Passed(Renewal),
    Done(Result<Vec<u8>, Error>),
    Retired,
}

/// The secret behind the handles of names without a record. It is made once for a store of records.
pub fn local<H: Host, C: Cell>(h: &mut H, cell: &mut C) -> Result<Vec<u8>, Error> {
    match cell.read()? {
        Some(d) => {
            check(Error::Host, d.len() == 32)?;
            Ok(d)
        }
        None => {
            let d = h.rand(32)?;
            cell.write(Some(d.clone()))?;
            Ok(d)
        }
    }
}

fn short(s: &[u8]) -> Result<(), Error> {
    check(Error::Malformed, s.len() < 1 << 20)
}

fn stored(b: &[u8]) -> Result<Record, Error> {
    match Record::parse(b) {
        Ok(r) => Ok(r),
        Err(_) => Err(Error::Host),
    }
}

/// A stale record is set again under the same password.
fn again(stale: bool, password: &[u8], new: Option<Vec<u8>>) -> Option<Vec<u8>> {
    match new {
        Some(n) => Some(n),
        None => {
            if stale {
                Some(password.to_vec())
            } else {
                None
            }
        }
    }
}

/// A record whose key is retired cannot open. The check goes out under its handle and the current key.
fn known<H: Host>(
    h: &mut H,
    w: &Web<H::Key>,
    account: &[u8],
    password: &[u8],
    b: Vec<u8>,
    new: Option<Vec<u8>>,
) -> Result<Next<H::State>, Error> {
    let r = stored(&b)?;
    if find(&w.keys, &r.kref).is_some() {
        let (msg, p, stale) = harden::verify(h, w, account, password, Some(&b))?;
        let moves = new.is_none();
        Ok(Next::Send(msg, Errand::Check { p, record: Some(b), retired: false, new: again(stale, password, new), moves }))
    } else {
        let zeros = alloc::vec![0u8; ENVELOPE];
        let blank = Record { kref: w.keys[0].kref.clone(), handle: r.handle, stretch: w.stretch, envelope: zeros }.bytes()?;
        let (msg, p, _) = harden::verify(h, w, account, password, Some(&blank))?;
        Ok(Next::Send(msg, Errand::Check { p, record: None, retired: true, new: None, moves: false }))
    }
}

fn test<H: Host, R: Records>(
    h: &mut H,
    w: &Web<H::Key>,
    r: &mut R,
    account: &[u8],
    password: &[u8],
    new: Option<Vec<u8>>,
) -> Result<Next<H::State>, Error> {
    match r.get(account)? {
        Some(b) => known(h, w, account, password, b, new),
        None => {
            let (msg, p, _) = harden::verify(h, w, account, password, None)?;
            Ok(Next::Send(msg, Errand::Check { p, record: None, retired: false, new: None, moves: false }))
        }
    }
}

fn set<H: Host>(
    h: &mut H,
    w: &Web<H::Key>,
    account: &[u8],
    password: &[u8],
    keep: Option<Vec<u8>>,
    old: Option<Vec<u8>>,
) -> Result<Next<H::State>, Error> {
    let (msg, p, secret) = harden::enrol(h, w, account, password, keep)?;
    Ok(Next::Send(msg, Errand::Set { p, secret, old }))
}

fn enrol<H: Host, R: Records>(
    h: &mut H,
    w: &Web<H::Key>,
    r: &mut R,
    account: &[u8],
    password: &[u8],
) -> Result<Next<H::State>, Error> {
    match r.get(account)? {
        Some(_) => Err(Error::Conflict),
        None => set(h, w, account, password, None, None),
    }
}

fn sized(v: &Visit) -> Result<(), Error> {
    match v {
        Visit::Enrol { account, password } => {
            short(account)?;
            short(password)
        }
        Visit::Check { account, password } => {
            short(account)?;
            short(password)
        }
        Visit::Change { account, password, new } => {
            short(account)?;
            short(password)?;
            short(new)
        }
    }
}

fn first<H: Host, L: Ledger, R: Records>(
    h: &mut H,
    w: &Web<H::Key>,
    l: &mut Limit<L>,
    r: &mut R,
    ask: Visit,
) -> Result<Next<H::State>, Error> {
    sized(&ask)?;
    ready(l, 0)?;
    match ask {
        Visit::Enrol { account, password } => enrol(h, w, r, &account, &password),
        Visit::Check { account, password } => test(h, w, r, &account, &password, None),
        Visit::Change { account, password, new } => test(h, w, r, &account, &password, Some(new)),
    }
}

fn ended<S>(a: Result<Next<S>, Error>) -> Next<S> {
    match a {
        Ok(a) => a,
        Err(e) => Next::Done(Err(e)),
    }
}

pub fn begin<H: Host, L: Ledger, R: Records>(
    h: &mut H,
    w: &Web<H::Key>,
    l: &mut Limit<L>,
    r: &mut R,
    ask: Visit,
) -> Next<H::State> {
    ended(first(h, w, l, r, ask))
}

fn again_ready<H: Host, L: Ledger>(
    h: &mut H,
    w: &Web<H::Key>,
    l: &mut Limit<L>,
    n: Renewal,
) -> Result<Next<H::State>, Error> {
    ready(l, 0)?;
    match n.handle {
        Some(handle) => {
            let o = Opened { secret: n.secret, account: n.account, handle, stale: n.stale };
            let (msg, p, secret) = harden::rekey(h, w, o)?;
            Ok(Next::Send(msg, Errand::Set { p, secret, old: Some(n.old) }))
        }
        None => set(h, w, &n.account, &n.password, Some(n.secret), Some(n.old)),
    }
}

pub fn renew<H: Host, L: Ledger>(h: &mut H, w: &Web<H::Key>, l: &mut Limit<L>, n: Renewal) -> Next<H::State> {
    ended(again_ready(h, w, l, n))
}

/// A refused step drops its session without Finalize.
fn taken<T, S>(step: Step<Result<T, Error>, S>) -> Result<T, Error> {
    match step {
        Step::Done(r) => r,
        Step::Refused(e, _) => Err(e),
    }
}

/// An error of the service is no verdict.
fn heard(answer: Result<Vec<u8>, Error>) -> Result<Vec<u8>, Error> {
    match answer {
        Ok(a) => {
            check(Error::Host, a.len() < 1 << 23)?;
            Ok(a)
        }
        Err(Error::Limited(s)) => Err(Error::Limited(s)),
        Err(_) => Err(Error::Host),
    }
}

/// Fails unless the store still holds `old`.
fn still<R: Records>(r: &mut R, account: &[u8], old: &[u8]) -> Result<(), Error> {
    match r.get(account)? {
        Some(b) => check(Error::Conflict, same(&b, old)),
        None => Err(Error::Conflict),
    }
}

fn opened<S, R: Records>(
    r: &mut R,
    o: Opened,
    record: Option<Vec<u8>>,
    new: Option<Vec<u8>>,
    moves: bool,
) -> Result<Next<S>, Error> {
    let old = need(Error::Denied, record)?;
    still(r, &o.account, &old)?;
    match new {
        Some(password) => {
            let handle = if moves { Some(o.handle) } else { None };
            Ok(Next::Passed(Renewal { account: o.account, password, handle, stale: o.stale, secret: o.secret, old }))
        }
        None => Ok(Next::Done(Ok(o.secret))),
    }
}

fn told<S>(a: Result<Next<S>, Error>, retired: bool) -> Result<Next<S>, Error> {
    match a {
        Err(Error::Denied) => {
            if retired {
                Ok(Next::Retired)
            } else {
                Err(Error::Denied)
            }
        }
        a => a,
    }
}

fn checked<H: Host, L: Ledger, R: Records>(
    h: &mut H,
    l: &mut Limit<L>,
    r: &mut R,
    p: Waiting<H::State>,
    record: Option<Vec<u8>>,
    new: Option<Vec<u8>>,
    moves: bool,
    answer: &[u8],
) -> Result<Next<H::State>, Error> {
    let o = taken(limit::verified(h, l, p, moves, answer))?;
    opened(r, o, record, new, moves)
}

fn last<H: Host, L: Ledger, R: Records>(
    h: &mut H,
    l: &mut Limit<L>,
    r: &mut R,
    job: Errand<H::State>,
    answer: Result<Vec<u8>, Error>,
) -> Result<Next<H::State>, Error> {
    let answer = heard(answer)?;
    match job {
        Errand::Check { p, record, retired, new, moves } => {
            told(checked(h, l, r, p, record, new, moves, &answer), retired)
        }
        Errand::Set { p, secret, old } => {
            let account = p.account.clone();
            let record = taken(limit::enrolled(h, l, p, &secret, &answer))?;
            r.swap(&account, &old, &record)?;
            Ok(Next::Done(Ok(secret)))
        }
    }
}

/// `answer` is the service's reply, or why there is none.
pub fn resume<H: Host, L: Ledger, R: Records>(
    h: &mut H,
    l: &mut Limit<L>,
    r: &mut R,
    job: Errand<H::State>,
    answer: Result<Vec<u8>, Error>,
) -> Next<H::State> {
    ended(last(h, l, r, job, answer))
}
