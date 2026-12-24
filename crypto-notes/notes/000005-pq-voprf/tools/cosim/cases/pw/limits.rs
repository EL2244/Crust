//! limit: every step with a ledger that is empty, fails, or has room.
use crate::cosim::rig::*;
use crate::fail::Error;
use crate::harden::{Record, Waiting};
use crate::limit::*;
use crate::quota::Rate;
use crate::session::{Pending, Sessions};
use alloc::vec::Vec;

/// Access number `bad` fails.
pub struct Book {
    at: [u64; 9],
    uses: u64,
    bad: u64,
}

impl Ledger for Book {
    fn read(&mut self, server: usize) -> Result<u64, Error> {
        self.uses += 1;
        if self.uses == self.bad { Err(Error::Host) } else { Ok(self.at[server]) }
    }
    fn write(&mut self, server: usize, full_at: u64) -> Result<(), Error> {
        self.uses += 1;
        if self.uses == self.bad {
            return Err(Error::Host);
        }
        self.at[server] = full_at;
        Ok(())
    }
}

fn one() -> Sessions<u8> {
    single(Some(Pending { state: 0, len: 9 }))
}

fn waiting() -> Waiting<u8> {
    let record = Record { kref: single(1), handle: alloc::vec![2; 32], stretch: COSTS, envelope: alloc::vec![0; crate::envelope::ENVELOPE] };
    Waiting { account: single(1), x: single(2), tag: single(3), record, states: one() }
}

fn step<T, S>(s: Step<Result<T, Error>, S>, l: &Limit<Book>, out: &mut Vec<u64>) {
    match s {
        Step::Done(r) => status(r, out),
        Step::Refused(e, _) => out.push(code(e) + 5000),
    }
    out.extend_from_slice(&l.ledger.at);
}

/// Bit 0 spoils the answers, and the rest names the access that fails; runs from 60 fail a call of the host.
/// runs: 92, counted
pub fn limited(x: &[u64; 16]) -> Vec<u64> {
    let mut h = rig();
    let host = x[0] >= 60;
    h.bad = if host { (x[0] - 58) / 2 } else { NEVER };
    let ledger = Book { at: [0; 9], uses: 0, bad: if host { NEVER } else { x[0] / 2 } };
    let mut l = Limit { ledger, rate: Rate { burst: 2, every_ms: 1500 }, now: 7 };
    let r = alloc::vec![(x[0] % 2) as u8; 9];
    let mut out = Vec::new();
    let s = enrolled(&mut h, &mut l, waiting(), &[1; 32], &r);
    step(s, &l, &mut out);
    let s = verified(&mut h, &mut l, waiting(), false, &r);
    step(s, &l, &mut out);
    let s = verified(&mut h, &mut l, waiting(), true, &r);
    step(s, &l, &mut out);
    out
}

/// runs: 6, counted
pub fn readiness(x: &[u64; 16]) -> Vec<u64> {
    let ledger = Book { at: [9000 * (x[0] % 2); 9], uses: 0, bad: x[0] / 2 };
    let mut l = Limit { ledger, rate: Rate { burst: 2, every_ms: 1500 }, now: 7 };
    let mut out = Vec::new();
    status(crate::ready::ready(&mut l, 3), &mut out);
    out.extend_from_slice(&l.ledger.at);
    out
}
