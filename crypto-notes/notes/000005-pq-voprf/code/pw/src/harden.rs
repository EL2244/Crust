//! Password hardening: a web server stores records that are useless without a remote, rate-limited
//! service, which sees no passwords, and names only by trying them at the web server.

use crate::envelope::{ENVELOPE, disclose, enclose, rw};
use crate::fail::{Error, check, need};
use crate::gate::{Cache, Entry, evaluate, find, requests};
use crate::hashing::{frame, input, tag};
use crate::host::{Host, Named};
use crate::quota::{Allowance, Rate, Table};
use crate::session::{Sessions, agree, ask_n, enrolment};
use crate::stretch::Stretch;
use crate::strings::{end, eq, field8, get8, put8, take};
use alloc::vec::Vec;

/// The service's answer to an authenticated tenant, if all requests are valid; the new cache entries; the table.
pub fn serve<H: Host, C: Cache, T: Table>(
    h: &mut H,
    keys: &[Named<H::Secret>],
    cache: &C,
    rates: [Rate; 2],
    tenant: &[u8],
    msg: &[u8],
    now: u64,
    table: T,
) -> Result<(Option<Vec<u8>>, Vec<Entry>, T), Error> {
    let (handle, b) = take(msg, 32)?;
    let (kref, b) = field8(b)?;
    let asks = requests(kref, b)?;
    let t = tag(b"harden", tenant, handle)?;
    let mut budget = Allowance { table, rates, name: t.clone(), now };
    let (out, fresh) = evaluate(h, keys, cache, &t, &asks, &mut budget)?;
    Ok((out, fresh, budget.table))
}

pub struct Record {
    pub kref: Vec<u8>,
    pub handle: Vec<u8>,
    pub stretch: Stretch,
    pub envelope: Vec<u8>,
}

impl Record {
    pub fn parse(b: &[u8]) -> Result<Record, Error> {
        let (version, b) = get8(b)?;
        check(Error::Malformed, version == 1)?;
        let (kref, b) = field8(b)?;
        let (handle, b) = take(b, 32)?;
        let (costs, b) = Stretch::read(b)?;
        let (sealed, b) = take(b, ENVELOPE)?;
        end(b)?;
        Ok(Record { kref: kref.to_vec(), handle: handle.to_vec(), stretch: costs, envelope: sealed.to_vec() })
    }

    pub fn bytes(&self) -> Result<Vec<u8>, Error> {
        let mut b = Vec::new();
        b.push(1);
        put8(&mut b, &self.kref)?;
        b.extend_from_slice(&self.handle);
        b.extend_from_slice(&self.stretch.bytes());
        b.extend_from_slice(&self.envelope);
        Ok(b)
    }
}

/// The web server's settings. `keys` are the service's live keys, the current one first; there is one at least.
pub struct Web<K> {
    pub tenant: Vec<u8>,
    pub keys: Vec<Named<K>>,
    pub stretch: Stretch,
    pub decoy: Vec<u8>,
}

/// A call in progress.
pub struct Waiting<S> {
    pub account: Vec<u8>,
    pub x: Vec<u8>,
    pub tag: Vec<u8>,
    pub record: Record,
    pub states: Sessions<S>,
}

/// What a correct password gives. `stale` holds the input if the caller asked for it, which `rekey` needs.
pub struct Opened {
    pub secret: Vec<u8>,
    pub account: Vec<u8>,
    pub handle: Vec<u8>,
    pub stale: Option<Vec<u8>>,
}

fn blank<K>(w: &Web<K>, handle: Vec<u8>) -> Record {
    Record { kref: w.keys[0].kref.clone(), handle, stretch: w.stretch, envelope: alloc::vec![0u8; ENVELOPE] }
}

fn start<H: Host>(
    h: &mut H,
    w: &Web<H::Key>,
    account: &[u8],
    x: Vec<u8>,
    record: Record,
    n: usize,
) -> Result<(Vec<u8>, Waiting<H::State>), Error> {
    let k = need(Error::UnknownKey, find(&w.keys, &record.kref))?;
    let t = tag(b"harden", &w.tenant, &record.handle)?;
    let mut msg = record.handle.clone();
    put8(&mut msg, &record.kref)?;
    let states = ask_n(h, &w.keys[k], &t, &x, n, &mut msg)?;
    Ok((msg, Waiting { account: account.to_vec(), x, tag: t, record, states }))
}

/// `keep`, or `n` random bytes.
pub fn or_random<H: Host>(h: &mut H, keep: Option<Vec<u8>>, n: usize) -> Result<Vec<u8>, Error> {
    match keep {
        Some(s) => Ok(s),
        None => h.rand(n),
    }
}

/// Sets a password under a new handle. `keep` is a data key to keep, which must have 32 bytes. Also returns the data key.
pub fn enrol<H: Host>(
    h: &mut H,
    w: &Web<H::Key>,
    account: &[u8],
    password: &[u8],
    keep: Option<Vec<u8>>,
) -> Result<(Vec<u8>, Waiting<H::State>, Vec<u8>), Error> {
    let secret = or_random(h, keep, 32)?;
    let record = blank(w, h.rand(32)?);
    let n = enrolment(h, &record.kref)?;
    let (msg, p) = start(h, w, account, input(password), record, n)?;
    Ok((msg, p, secret))
}

/// Moves a stale record that has just opened to the current key and costs, under the same handle.
pub fn rekey<H: Host>(
    h: &mut H,
    w: &Web<H::Key>,
    o: Opened,
) -> Result<(Vec<u8>, Waiting<H::State>, Vec<u8>), Error> {
    let record = blank(w, o.handle);
    let n = enrolment(h, &record.kref)?;
    let x = need(Error::Malformed, o.stale)?;
    let (msg, p) = start(h, w, &o.account, x, record, n)?;
    Ok((msg, p, o.secret))
}

fn or_decoy(record: Option<&[u8]>, decoy: Record) -> Result<Record, Error> {
    match record {
        Some(b) => Record::parse(b),
        None => Ok(decoy),
    }
}

/// Checks a password against a record, or against a decoy if there is none. Also says whether the record is stale.
pub fn verify<H: Host>(
    h: &mut H,
    w: &Web<H::Key>,
    account: &[u8],
    password: &[u8],
    record: Option<&[u8]>,
) -> Result<(Vec<u8>, Waiting<H::State>, bool), Error> {
    let decoy = blank(w, frame(b"decoy handle").put(&w.decoy).put(account).hash(32));
    let r = or_decoy(record, decoy)?;
    let stale = !eq(&r.kref, &w.keys[0].kref) || !r.stretch.same(&w.stretch);
    let (msg, p) = start(h, w, account, input(password), r, 1)?;
    Ok((msg, p, stale))
}

/// The record to store.
pub fn enrolled<H: Host>(h: &mut H, p: Waiting<H::State>, secret: &[u8], response: &[u8]) -> Result<Vec<u8>, Error> {
    let y = agree(h, p.states, response)?;
    sealed(h, p.account, p.x, p.tag, p.record, secret, &y)
}

/// The rest of `enrolled`, from the output `y`.
pub fn sealed<H: Host>(
    h: &mut H,
    account: Vec<u8>,
    x: Vec<u8>,
    tag: Vec<u8>,
    record: Record,
    secret: &[u8],
    y: &[u8],
) -> Result<Vec<u8>, Error> {
    let key = rw(h, record.stretch, &record.kref, &tag, &x, y)?;
    let envelope = enclose(h, &key, &[b"harden".to_vec(), account], secret)?;
    Record { envelope, ..record }.bytes()
}

pub fn verified<H: Host>(h: &mut H, p: Waiting<H::State>, stale: bool, response: &[u8]) -> Result<Opened, Error> {
    let y = agree(h, p.states, response)?;
    opened(h, p.account, p.x, p.tag, p.record, stale, &y)
}

/// The rest of `verified`, from the output `y`.
pub fn opened<H: Host>(
    h: &mut H,
    account: Vec<u8>,
    x: Vec<u8>,
    tag: Vec<u8>,
    record: Record,
    stale: bool,
    y: &[u8],
) -> Result<Opened, Error> {
    let key = rw(h, record.stretch, &record.kref, &tag, &x, y)?;
    let secret = disclose(&key, &[b"harden".to_vec(), account.clone()], &record.envelope)?;
    Ok(Opened { secret, account, handle: record.handle, stale: if stale { Some(x) } else { None } })
}
