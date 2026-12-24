//! porter: calls at the web server, with faults of the host, the ledger and the store.
use crate::cosim::rig::*;
use crate::fail::{need, Error};
use crate::harden::{serve, Web};
use crate::host::Named;
use crate::limit::{Ledger, Limit};
use crate::quota::Rate;
use crate::strings::eq;
use crate::porter::*;
use alloc::vec::Vec;

/// Access number `bad` fails.
struct Book {
    at: u64,
    uses: u64,
    bad: u64,
}

impl Ledger for Book {
    fn read(&mut self, _: usize) -> Result<u64, Error> {
        self.uses += 1;
        if self.uses == self.bad { Err(Error::Host) } else { Ok(self.at) }
    }
    fn write(&mut self, _: usize, full_at: u64) -> Result<(), Error> {
        self.uses += 1;
        if self.uses == self.bad {
            return Err(Error::Host);
        }
        self.at = full_at;
        Ok(())
    }
}

/// One account.
struct Shelf {
    record: Option<Vec<u8>>,
    uses: u64,
    bad: u64,
}

impl Records for Shelf {
    fn get(&mut self, account: &[u8]) -> Result<Option<Vec<u8>>, Error> {
        self.uses += 1;
        if self.uses == self.bad {
            Err(Error::Host)
        } else if eq(account, b"ann") {
            Ok(copy(&self.record))
        } else {
            Ok(None)
        }
    }
    fn swap(&mut self, _: &[u8], _old: &Option<Vec<u8>>, new: &[u8]) -> Result<(), Error> {
        self.uses += 1;
        if self.uses == self.bad {
            return Err(Error::Conflict);
        }
        self.record = Some(new.to_vec());
        Ok(())
    }
}

fn keys() -> Vec<Named<u8>> {
    pair(named(alloc::vec![2; 2], 7), named(alloc::vec![3; 2], 9))
}

fn web(n: u64) -> Web<u8> {
    let (a, b) = (named(alloc::vec![2; 2], 7), named(alloc::vec![3; 2], 9));
    let keys = if n == 0 { single(a) } else if n == 1 { pair(b, a) } else { single(named(alloc::vec![5; 2], 1)) };
    Web { tenant: single(5), keys, stretch: COSTS, decoy: single(4) }
}

fn answer(h: &mut Rig, msg: &[u8], lost: bool) -> Result<Vec<u8>, Error> {
    if lost {
        return Err(if h.calls % 2 == 0 { Error::Limited(3) } else { Error::Denied });
    }
    let (r, _, _) = serve(h, &keys(), &unseen(), WIDE, &[5], msg, 1000, table())?;
    need(Error::Oprf, r)
}

fn next(h: &mut Rig, w: &Web<u8>, l: &mut Limit<Book>, r: &mut Shelf, a: Next<u8>, lost: bool, out: &mut Vec<u64>) -> Next<u8> {
    match a {
        Next::Send(msg, job) => {
            note(&msg, out);
            let reply = answer(h, &msg, lost);
            resume(h, l, r, job, reply)
        }
        Next::Passed(n) => renew(h, w, l, n),
        Next::Done(x) => Next::Done(x),
        Next::Retired => Next::Retired,
    }
}

fn visit(h: &mut Rig, n: u64, l: &mut Limit<Book>, r: &mut Shelf, ask: Visit, lost: u64, out: &mut Vec<u64>) {
    let w = web(n);
    let a = begin(h, &w, l, r, ask);
    let a = next(h, &w, l, r, a, lost == 1, out);
    let a = next(h, &w, l, r, a, false, out);
    match next(h, &w, l, r, a, lost == 2, out) {
        Next::Send(msg, _) => note(&msg, out),
        Next::Passed(n) => note(&n.secret, out),
        Next::Done(x) => put(x, out),
        Next::Retired => out.push(99),
    }
}

fn check(account: &[u8], password: &[u8]) -> Visit {
    Visit::Check { account: account.to_vec(), password: password.to_vec() }
}

/// Runs 1 to 39 fail a call of the host, 40 to 69 an access to the ledger, 70 to 89 one to the store; the last two lose answers.
/// runs: 93, counted
pub fn porter_faults(x: &[u64; 16]) -> Vec<u64> {
    let (mut h, n, mut out) = (rig(), x[0], Vec::new());
    h.bad = if n < 40 { n } else { NEVER };
    let ledger = Book { at: 0, uses: 0, bad: if 40 <= n && n < 70 { n - 39 } else { NEVER } };
    let mut l = Limit { ledger, rate: Rate { burst: 2, every_ms: 100 }, now: 5 };
    let mut r = Shelf { record: None, uses: 0, bad: if 70 <= n && n < 90 { n - 69 } else { NEVER } };
    let lost = if n > 90 { n - 90 } else { 0 };
    visit(&mut h, 0, &mut l, &mut r, Visit::Enrol { account: b"ann".to_vec(), password: single(1) }, 0, &mut out);
    visit(&mut h, 0, &mut l, &mut r, Visit::Enrol { account: b"ann".to_vec(), password: single(1) }, 0, &mut out);
    visit(&mut h, 1, &mut l, &mut r, check(b"ann", &[1]), lost, &mut out);
    let change = Visit::Change { account: b"ann".to_vec(), password: single(1), new: single(2) };
    visit(&mut h, 1, &mut l, &mut r, change, lost, &mut out);
    visit(&mut h, 1, &mut l, &mut r, check(b"ann", &[2]), 0, &mut out);
    visit(&mut h, 1, &mut l, &mut r, check(b"bob", &[2]), 0, &mut out);
    visit(&mut h, 2, &mut l, &mut r, check(b"ann", &[2]), 0, &mut out);
    visit(&mut h, 0, &mut l, &mut r, check(b"ann", &[2]), 0, &mut out);
    r.record = Some(single(0));
    visit(&mut h, 1, &mut l, &mut r, check(b"ann", &[2]), 0, &mut out);
    out.push(l.ledger.at);
    out
}

fn forgotten(a: Next<u8>) -> Next<u8> {
    match a {
        Next::Send(msg, Errand::Check { p, record: _, retired, new, moves }) => {
            Next::Send(msg, Errand::Check { p, record: None, retired, new, moves })
        }
        a => a,
    }
}

fn last(a: Next<u8>, out: &mut Vec<u64>) {
    match a {
        Next::Send(msg, _) => note(&msg, out),
        Next::Passed(n) => note(&n.secret, out),
        Next::Done(x) => put(x, out),
        Next::Retired => out.push(99),
    }
}

/// A check that opens without a record is denied; a current reference that does not fit; both kinds of errors; a record that changed or went.
/// runs: 1
pub fn porter_odd(_x: &[u64; 16]) -> Vec<u64> {
    let (mut h, w, mut out) = (rig(), web(0), Vec::new());
    let mut l = Limit { ledger: Book { at: 0, uses: 0, bad: NEVER }, rate: Rate { burst: 2, every_ms: 100 }, now: 5 };
    let mut r = Shelf { record: None, uses: 0, bad: NEVER };
    visit(&mut h, 0, &mut l, &mut r, Visit::Enrol { account: b"ann".to_vec(), password: single(1) }, 0, &mut out);
    let a = forgotten(begin(&mut h, &w, &mut l, &mut r, check(b"ann", &[1])));
    last(next(&mut h, &w, &mut l, &mut r, a, false, &mut out), &mut out);
    let wide = Web { tenant: single(5), keys: single(named(alloc::vec![5; 256], 1)), stretch: COSTS, decoy: single(4) };
    last(begin(&mut h, &wide, &mut l, &mut r, check(b"ann", &[1])), &mut out);
    visit(&mut h, 0, &mut l, &mut r, check(b"ann", &[1]), 1, &mut out);
    h.calls += 1;
    visit(&mut h, 0, &mut l, &mut r, check(b"ann", &[1]), 1, &mut out);
    visit(&mut h, 0, &mut l, &mut r, check(b"ann", &[1]), 1, &mut out);
    let a = begin(&mut h, &w, &mut l, &mut r, check(b"ann", &[1]));
    let b = begin(&mut h, &w, &mut l, &mut r, check(b"ann", &[1]));
    r.record = Some(single(0));
    last(next(&mut h, &w, &mut l, &mut r, a, false, &mut out), &mut out);
    r.record = None;
    last(next(&mut h, &w, &mut l, &mut r, b, false, &mut out), &mut out);
    out
}

fn text(long: bool) -> Vec<u8> {
    alloc::vec![1; if long { 1 << 20 } else { 1 }]
}

/// Each string in turn is too long, and then an answer.
/// runs: 8, counted
pub fn porter_sizes(x: &[u64; 16]) -> Vec<u64> {
    let (mut h, w, n, mut out) = (rig(), web(0), x[0], Vec::new());
    let mut l = Limit { ledger: Book { at: 0, uses: 0, bad: NEVER }, rate: Rate { burst: 2, every_ms: 100 }, now: 5 };
    let mut r = Shelf { record: None, uses: 0, bad: NEVER };
    let ask = if n < 2 {
        Visit::Enrol { account: text(n == 0), password: text(n == 1) }
    } else if n < 5 {
        Visit::Change { account: text(n == 2), password: text(n == 3), new: text(n == 4) }
    } else {
        Visit::Check { account: text(n == 5), password: text(n == 6) }
    };
    match begin(&mut h, &w, &mut l, &mut r, ask) {
        Next::Send(_, job) => last(resume(&mut h, &mut l, &mut r, job, Ok(alloc::vec![0; 1 << 23])), &mut out),
        a => last(a, &mut out),
    }
    out
}

/// The cell is empty, holds a secret or something else, or fails; the generator fails.
/// runs: 6, counted
pub fn porter_local(x: &[u64; 16]) -> Vec<u64> {
    let (mut h, n, mut out) = (rig(), x[0], Vec::new());
    h.bad = if n == 5 { 1 } else { NEVER };
    let data = if n == 1 { Some(alloc::vec![7; 32]) } else if n == 2 { Some(single(7)) } else { None };
    let mut cell = Disk { data, uses: 0, bad: if n == 3 { 1 } else if n == 4 { 2 } else { NEVER } };
    put(local(&mut h, &mut cell), &mut out);
    out
}
