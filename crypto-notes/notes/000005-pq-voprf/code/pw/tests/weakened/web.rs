//! A weaker variant of the machine of porter.rs, for the tests against it.
#![allow(dead_code)]

use sylvanite_pw::fail::Error;
use sylvanite_pw::gate::find;
use sylvanite_pw::harden::{self, Opened, Record, Waiting, Web};
use sylvanite_pw::host::Host;
use sylvanite_pw::limit::{self, Ledger, Limit, Step};
use sylvanite_pw::ready::ready;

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

/// A call that waits for the service. `record` is none for a decoy; `moving` is set for a move to new keys or costs.
pub enum Errand<S> {
    Check { p: Waiting<S>, stale: bool, record: Option<Vec<u8>>, new: Option<Vec<u8>> },
    Set { p: Waiting<S>, secret: Vec<u8>, old: Option<Vec<u8>>, moving: bool },
}

/// A message for the service, or the end of the call with the data key.
pub enum Next<S> {
    Send(Vec<u8>, Errand<S>),
    Done(Result<Vec<u8>, Error>),
}

fn live<K>(w: &Web<K>, record: &[u8]) -> bool {
    match Record::parse(record) {
        Ok(r) => find(&w.keys, &r.kref).is_some(),
        Err(_) => false,
    }
}

/// A record that does not parse, or whose key is retired, is checked like an unknown account.
fn usable<K>(w: &Web<K>, record: Option<Vec<u8>>) -> Option<Vec<u8>> {
    match record {
        Some(b) => {
            if live(w, &b) {
                Some(b)
            } else {
                None
            }
        }
        None => None,
    }
}

fn verify<H: Host>(
    h: &mut H,
    w: &Web<H::Key>,
    account: &[u8],
    password: &[u8],
    record: &Option<Vec<u8>>,
) -> Result<(Vec<u8>, Waiting<H::State>, bool), Error> {
    match record {
        Some(b) => harden::verify(h, w, account, password, Some(b)),
        None => harden::verify(h, w, account, password, None),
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
    let record = usable(w, r.get(account)?);
    let (msg, p, stale) = verify(h, w, account, password, &record)?;
    Ok(Next::Send(msg, Errand::Check { p, stale, record, new }))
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
    Ok(Next::Send(msg, Errand::Set { p, secret, old, moving: false }))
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

fn first<H: Host, L: Ledger, R: Records>(
    h: &mut H,
    w: &Web<H::Key>,
    l: &mut Limit<L>,
    r: &mut R,
    ask: Visit,
) -> Result<Next<H::State>, Error> {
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

/// A refused step drops its session without Finalize.
fn taken<T, S>(step: Step<Result<T, Error>, S>) -> Result<T, Error> {
    match step {
        Step::Done(r) => r,
        Step::Refused(e, _) => Err(e),
    }
}

fn start_move<H: Host, L: Ledger>(
    h: &mut H,
    w: &Web<H::Key>,
    l: &mut Limit<L>,
    o: Opened,
    old: Option<Vec<u8>>,
) -> Result<Next<H::State>, Error> {
    ready(l, 0)?;
    let (msg, p, secret) = harden::rekey(h, w, o)?;
    Ok(Next::Send(msg, Errand::Set { p, secret, old, moving: true }))
}

/// A move that fails leaves the old record, and the check stands.
fn or_open<S>(a: Result<Next<S>, Error>, secret: Vec<u8>) -> Next<S> {
    match a {
        Ok(a) => a,
        Err(_) => Next::Done(Ok(secret)),
    }
}

fn opened<H: Host, L: Ledger>(
    h: &mut H,
    w: &Web<H::Key>,
    l: &mut Limit<L>,
    o: Opened,
    record: Option<Vec<u8>>,
    new: Option<Vec<u8>>,
) -> Result<Next<H::State>, Error> {
    match new {
        Some(new) => {
            ready(l, 0)?;
            set(h, w, &o.account, &new, Some(o.secret), record)
        }
        None => {
            if o.stale.is_some() {
                let secret = o.secret.clone();
                Ok(or_open(start_move(h, w, l, o, record), secret))
            } else {
                Ok(Next::Done(Ok(o.secret)))
            }
        }
    }
}

fn checked<H: Host, L: Ledger>(
    h: &mut H,
    w: &Web<H::Key>,
    l: &mut Limit<L>,
    p: Waiting<H::State>,
    stale: bool,
    record: Option<Vec<u8>>,
    new: Option<Vec<u8>>,
    answer: Result<Vec<u8>, Error>,
) -> Result<Next<H::State>, Error> {
    let o = taken(limit::verified(h, l, p, stale, &answer?))?;
    if record.is_some() { opened(h, w, l, o, record, new) } else { Err(Error::Denied) }
}

fn stored<H: Host, L: Ledger, R: Records>(
    h: &mut H,
    l: &mut Limit<L>,
    r: &mut R,
    p: Waiting<H::State>,
    secret: &[u8],
    old: &Option<Vec<u8>>,
    answer: Result<Vec<u8>, Error>,
) -> Result<(), Error> {
    let account = p.account.clone();
    let record = taken(limit::enrolled(h, l, p, secret, &answer?))?;
    r.swap(&account, old, &record)
}

fn kept<S>(done: Result<(), Error>, secret: Vec<u8>, moving: bool) -> Next<S> {
    match done {
        Ok(()) => Next::Done(Ok(secret)),
        Err(e) => {
            if moving {
                Next::Done(Ok(secret))
            } else {
                Next::Done(Err(e))
            }
        }
    }
}

/// `answer` is the service's reply, or why there is none.
pub fn resume<H: Host, L: Ledger, R: Records>(
    h: &mut H,
    w: &Web<H::Key>,
    l: &mut Limit<L>,
    r: &mut R,
    job: Errand<H::State>,
    answer: Result<Vec<u8>, Error>,
) -> Next<H::State> {
    match job {
        Errand::Check { p, stale, record, new } => ended(checked(h, w, l, p, stale, record, new, answer)),
        Errand::Set { p, secret, old, moving } => {
            let done = stored(h, l, r, p, &secret, &old, answer);
            kept(done, secret, moving)
        }
    }
}
