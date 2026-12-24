//! The client as a state machine. The caller performs each action and passes back what came of it.

use sylvanite_core::params::{DIGEST_BYTES, HW};
use crate::accept::{choose, digest, key_url, request_url, Config};
use crate::auth::{read_offers, write_credential, Credential};
use crate::bytes::{ct_eq, eq, get64, join, put16, put64};
use crate::directory::{current, entry_ok, key_id, shipped, Consistent, Entry};
use crate::error::Error;
use crate::json::{read_directory, MAX_LEN};
use crate::kind::{form, parameters, response_media, GENERIC};
use crate::message::{join_requests, split_responses, token_input, write_request, Token};
use crate::record::{read_times, read_wallet, write_times, write_wallet, Held, Wallet, MAX_HELD};
use alloc::vec::Vec;

/// The stored records.
pub const DONE: u8 = 0;
pub const KEY: u8 = 1;
pub const WALLET: u8 = 2;
pub const FAILURES: u8 = 3;
/// Longer records are refused.
pub const MAX_RECORD: usize = 1 << 24;

/// Answer a challenge with a stored token; replace the tokens of one cell; empty the record WALLET, which desk.rs maps to one shelf.
pub const SHOW: u8 = 0;
pub const REFILL: u8 = 1;
pub const FORGET: u8 = 3;

const TRIES: u8 = 8;
const DAY: u64 = 86400;
/// How far the clocks of operations that overlap may differ.
const SKEW: u64 = 3600;

pub enum Action {
    /// Read a record: Bytes, empty if absent.
    Read(u8),
    /// Replace the record by the second string if it still equals the first, atomically and durably: Flag.
    Swap(u8, Vec<u8>, Vec<u8>),
    /// The list of keys, as `lists::dated` writes it: Bytes.
    List,
    /// Fetch the URL without credentials, at most so many bytes: Bytes.
    Get(Vec<u8>, usize),
    /// Post to the URL with the media types of the form, and read at most so many bytes: Reply.
    Post(Vec<u8>, u8, Vec<u8>, usize),
    /// Random bytes: Bytes.
    Random(usize),
    /// `mac::mac` under the client's key: Bytes.
    Seal(Vec<u8>),
    /// `mac::check`: Flag.
    Check(Vec<u8>, Vec<u8>),
    /// Validate the public key (second) against the token key (first) and hold it for Blind: Bytes, its short form.
    Validate(Vec<u8>, Vec<u8>),
    /// Load a short form (second) without its proof and hold it for Blind: Flag.
    Load(Vec<u8>, Vec<u8>),
    /// Blind the inputs under the tag with the key held, and keep the state: Bytes, the request.
    Blind(Vec<Vec<u8>>, Vec<u8>),
    /// Finalize the oldest state kept, which is then gone: Outputs. A new operation drops all states.
    Finalize(Vec<u8>),
    /// The end. Drop all states kept. The value of the Authorization field, the number of tokens obtained,
    /// or an error.
    Header(Vec<u8>),
    Count(usize),
    Fail(Error),
}

pub enum Event {
    Bytes(Vec<u8>),
    Flag(bool),
    /// Status, media type and body.
    Reply(u16, Vec<u8>, Vec<u8>),
    Outputs(Vec<[u8; DIGEST_BYTES]>),
    /// The action failed.
    Failed(Error),
}

/// What one client object keeps in memory between operations, which it runs one at a time. A visit to a site
/// has an object of its own.
pub struct Memory {
    /// Whether this object has looked for a token.
    pub shown: bool,
    /// The token key of the public key held for Blind, or empty.
    pub loaded: Vec<u8>,
}

/// The cell, and then what the list settles (key and url).
pub struct Plan {
    pub op: u8,
    pub now: u64,
    pub cell: u8,
    /// The end of the next period.
    pub till: u64,
    pub key: Option<Entry>,
    pub url: Vec<u8>,
    pub digest: [u8; 32],
    pub extensions: Vec<u8>,
}

pub enum End {
    Show(Held),
    Count(usize),
    Fail(Error),
}

/// The action that is under way. A u8 counts tries.
pub enum At {
    Idle,
    DueRead(Plan),
    /// The record DONE and what replaces it.
    List(Plan, Vec<u8>, Vec<u8>),
    DueSwap(Plan),
    TakeRead(Plan),
    TakeSwap(Held),
    KeyRead(Plan, Entry),
    KeyCheck(Plan, Entry, Vec<u8>),
    /// The stored key is being loaded or validated.
    KeyOld(Plan, Entry, Vec<u8>),
    KeyGet(Plan, Entry, Vec<u8>),
    KeyNew(Plan, Entry, Vec<u8>, Vec<u8>),
    KeySeal(Plan, Entry, Vec<u8>, Vec<u8>),
    KeySwap(Plan, Entry),
    BeginRead(Plan, Entry, u8),
    BeginSwap(Plan, Entry, u8),
    Nonces(Plan, Entry),
    /// The nonces, and the requests so far.
    Blind(Plan, Entry, Vec<[u8; 32]>, Vec<Vec<u8>>),
    Post(Plan, Entry, Vec<[u8; 32]>),
    /// The nonces, the outputs so far, the responses and the number of the one that is being finalized.
    Finalize(Plan, Entry, Vec<[u8; 32]>, Vec<[u8; DIGEST_BYTES]>, Vec<Vec<u8>>, usize),
    AddRead(Plan, Vec<Held>),
    AddSwap(Plan, Vec<Held>),
    RefundRead(u64, End, u8),
    RefundSwap(u64, End, u8),
    ForgetRead,
    ForgetSwap,
}

pub type Next = (At, Action);

fn fail(e: Error) -> Next {
    (At::Idle, Action::Fail(e))
}

fn finish(end: End) -> Next {
    match end {
        End::Show(x) => {
            let c = Credential { token: x.token, extensions: x.extensions };
            (At::Idle, Action::Header(write_credential(&c)))
        }
        End::Count(n) => (At::Idle, Action::Count(n)),
        End::Fail(e) => fail(e),
    }
}

/// The error of an event that is not the one expected.
fn error(ev: &Event) -> Error {
    match ev {
        Event::Failed(e) => *e,
        _ => Error::Malformed,
    }
}

fn bytes(ev: Event, limit: usize) -> Result<Vec<u8>, Error> {
    match ev {
        Event::Bytes(b) => {
            if b.len() <= limit { Ok(b) } else { Err(Error::Malformed) }
        }
        other => Err(error(&other)),
    }
}

fn flag(ev: &Event) -> Result<bool, Error> {
    match ev {
        Event::Flag(b) => Ok(*b),
        other => Err(error(other)),
    }
}

pub fn memory() -> Memory {
    Memory { shown: false, loaded: Vec::new() }
}

/// The start of the period.
fn begun(c: &Config, now: u64) -> u64 {
    now - now % c.period
}

fn plan(c: &Config, op: u8, i: usize, now: u64) -> Plan {
    let x = &c.cells[i];
    let till = begun(c, now).saturating_add(c.period).saturating_add(c.period);
    Plan { op, now, cell: i as u8, till, key: None, url: Vec::new(), digest: digest(c, x), extensions: x.extensions.clone() }
}

/// One try in a visit, so that a site gets one answer however many cells it may ask for. Nothing but the wallet is read.
fn show(c: &Config, m: &mut Memory, field: &[u8], origin: &[u8], now: u64) -> Next {
    match choose(c, &read_offers(field), origin) {
        Err(e) => fail(e),
        Ok(i) => {
            if m.shown {
                fail(Error::Empty)
            } else {
                m.shown = true;
                (At::TakeRead(plan(c, SHOW, i, now)), Action::Read(WALLET))
            }
        }
    }
}

/// Starts an operation. For SHOW, `field` is the WWW-Authenticate value that `origin` sent in a response that `host::answers` allows;
/// for REFILL it is one byte, the number of the cell; FORGET does not read it.
pub fn start(c: &Config, m: &mut Memory, op: u8, field: &[u8], origin: &[u8], now: u64) -> Next {
    if op == FORGET {
        (At::ForgetRead, Action::Read(WALLET))
    } else if op == SHOW {
        show(c, m, field, origin, now)
    } else if op == REFILL && field.len() == 1 && (field[0] as usize) < c.cells.len() {
        (At::DueRead(plan(c, REFILL, field[0] as usize, now)), Action::Read(DONE))
    } else {
        fail(Error::Malformed)
    }
}

// The schedule and the list. Up to the request, nothing depends on the wallet.

/// One number for each cell: n for this cell, and the stored one (or 0) for the others.
fn marked(done: &[u64], cells: usize, cell: usize, n: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < cells {
        out.push(if i == cell { n } else if i < done.len() { done[i] } else { 0 });
        i += 1;
    }
    out
}

/// The record holds the start of the period in which each cell was last tried, plus one.
fn due_read(c: &Config, p: Plan, ev: Event) -> Next {
    match times(ev) {
        Err(e) => fail(e),
        Ok((old, done)) => {
            let n = begun(c, p.now).saturating_add(1);
            let i = p.cell as usize;
            if i < done.len() && done[i] == n {
                (At::Idle, Action::Count(0))
            } else {
                let new = write_times(&marked(&done, c.cells.len(), i, n));
                (At::List(p, old, new), Action::List)
            }
        }
    }
}

/// A list serves for a window after its date: newer versions give notice of that length.
fn list(c: &Config, text: &[u8], now: u64) -> Result<Consistent, Error> {
    match get64(text) {
        None => Err(Error::Malformed),
        Some((date, rest)) => {
            if date.saturating_add(c.window) < now { Err(Error::Directory) } else { shipped(read_directory(rest)?, c.window) }
        }
    }
}

/// The key at the start of the period, if it lasts as long as the tokens.
fn lasting(c: &Config, p: &Plan, d: &Consistent) -> Option<Entry> {
    match current(d, c.kind.value, begun(c, p.now)) {
        Some(e) => {
            if e.not_after < p.till { None } else { Some(e) }
        }
        None => None,
    }
}

fn listed(c: &Config, p: Plan, old: Vec<u8>, new: Vec<u8>, ev: Event) -> Next {
    match bytes(ev, MAX_LEN) {
        Err(e) => fail(e),
        Ok(text) => match list(c, &text, p.now) {
            Err(e) => fail(e),
            Ok(d) => match request_url(c, &d.listed.uri) {
                Err(e) => fail(e),
                Ok(url) => {
                    let key = lasting(c, &p, &d);
                    (At::DueSwap(Plan { key, url, ..p }), Action::Swap(DONE, old, new))
                }
            },
        },
    }
}

/// One try for each cell and period.
fn due_swap(c: &Config, m: &mut Memory, p: Plan, ev: Event) -> Next {
    match flag(&ev) {
        Err(e) => fail(e),
        Ok(true) => need_key(c, m, p),
        Ok(false) => fail(Error::Store),
    }
}

// Stored tokens.

fn wallet(ev: Event) -> Result<(Vec<u8>, Wallet), Error> {
    let old = bytes(ev, MAX_RECORD)?;
    match read_wallet(&old) {
        Some(w) => {
            if w.version < u64::MAX { Ok((old, w)) } else { Err(Error::Store) }
        }
        None => Err(Error::Store),
    }
}

fn live(c: &Config, p: &Plan, x: &Held) -> bool {
    x.token.kind == c.kind.value && p.now < x.ends
}

fn fit(p: &Plan, x: &Held) -> bool {
    eq(&x.extensions, &p.extensions) && ct_eq(&x.token.digest, &p.digest)
}

/// Tokens serve in the period after their refill only, so that neither its time nor a missed one shows later.
fn takes(p: &Plan, x: &Held) -> bool {
    x.ends < p.till && fit(p, x)
}

/// The first token that serves, and the other tokens of this type that have not ended.
fn pick(c: &Config, p: &Plan, held: &[Held]) -> (Option<Held>, Vec<Held>) {
    let mut found = None;
    let mut rest = Vec::new();
    let mut i = 0;
    while i < held.len() {
        let x = &held[i];
        if live(c, p, x) {
            if found.is_none() && takes(p, x) {
                found = Some(x.clone());
            } else {
                rest.push(x.clone());
            }
        }
        i += 1;
    }
    (found, rest)
}

fn take_read(c: &Config, p: Plan, ev: Event) -> Next {
    match wallet(ev) {
        Err(e) => fail(e),
        Ok((old, w)) => match pick(c, &p, &w.held) {
            (None, _) => fail(Error::Empty),
            (Some(x), held) => {
                let new = write_wallet(&Wallet { version: w.version + 1, held });
                (At::TakeSwap(x), Action::Swap(WALLET, old, new))
            }
        },
    }
}

/// The token is shown only after it has left the store.
fn take_swap(x: Held, ev: Event) -> Next {
    match flag(&ev) {
        Err(e) => fail(e),
        Ok(false) => fail(Error::Store),
        Ok(true) => finish(End::Show(x)),
    }
}

fn forget_read(ev: Event) -> Next {
    match bytes(ev, MAX_RECORD) {
        Err(e) => fail(e),
        Ok(old) => {
            let version = match read_wallet(&old) {
                Some(w) => w.version.saturating_add(1),
                None => 0,
            };
            let new = write_wallet(&Wallet { version, held: Vec::new() });
            (At::ForgetSwap, Action::Swap(WALLET, old, new))
        }
    }
}

fn forget_swap(ev: Event) -> Next {
    match flag(&ev) {
        Err(e) => fail(e),
        Ok(true) => (At::Idle, Action::Count(0)),
        Ok(false) => fail(Error::Store),
    }
}

// The key.

fn need_key(c: &Config, m: &mut Memory, p: Plan) -> Next {
    match &p.key {
        None => fail(Error::NoKey),
        Some(x) => {
            let e = x.clone();
            if !entry_ok(&e) || e.kind != c.kind.value {
                fail(Error::Directory)
            } else if e.key.len() > 0 && eq(&m.loaded, &e.key) {
                have_key(p, e)
            } else {
                m.loaded = Vec::new();
                (At::KeyRead(p, e), Action::Read(KEY))
            }
        }
    }
}

fn have_key(p: Plan, e: Entry) -> Next {
    (At::BeginRead(p, e, 0), Action::Read(FAILURES))
}

/// The text under the MAC of a stored key: this verifier has accepted this reference, against which Load checks the short
/// form. Change the version byte when the key verifier changes.
fn key_text(e: &Entry) -> Vec<u8> {
    let pd = parameters(e.kind);
    let mut out = Vec::new();
    out.push(KEY);
    out.push(1);
    let mut i = 0;
    while i < HW {
        put64(&mut out, pd[i]);
        i += 1;
    }
    put16(&mut out, e.kind);
    out.extend_from_slice(&e.key);
    out
}

fn key_get(c: &Config, p: Plan, e: Entry, old: Vec<u8>) -> Next {
    let a = Action::Get(key_url(c, &e), c.kind.max_public_key);
    (At::KeyGet(p, e, old), a)
}

fn key_read(c: &Config, p: Plan, e: Entry, ev: Event) -> Next {
    match bytes(ev, MAX_RECORD) {
        Err(x) => fail(x),
        Ok(old) => {
            if old.len() < DIGEST_BYTES {
                key_get(c, p, e, old)
            } else if c.sealed {
                let a = Action::Check(key_text(&e), old[old.len() - DIGEST_BYTES..].to_vec());
                (At::KeyCheck(p, e, old), a)
            } else {
                let a = Action::Validate(e.key.clone(), old.clone());
                (At::KeyOld(p, e, old), a)
            }
        }
    }
}

fn key_check(c: &Config, p: Plan, e: Entry, old: Vec<u8>, ev: Event) -> Next {
    match flag(&ev) {
        Err(x) => fail(x),
        Ok(ok) => {
            if ok && old.len() >= DIGEST_BYTES {
                let a = Action::Load(e.key.clone(), old[..old.len() - DIGEST_BYTES].to_vec());
                (At::KeyOld(p, e, old), a)
            } else {
                key_get(c, p, e, old)
            }
        }
    }
}

fn key_old(c: &Config, m: &mut Memory, p: Plan, e: Entry, old: Vec<u8>, ev: Event) -> Next {
    let ok = match ev {
        Event::Bytes(_) => true,
        Event::Flag(b) => b,
        _ => false,
    };
    if ok {
        m.loaded = e.key.clone();
        have_key(p, e)
    } else {
        key_get(c, p, e, old)
    }
}

fn key_fetched(c: &Config, p: Plan, e: Entry, old: Vec<u8>, ev: Event) -> Next {
    match bytes(ev, c.kind.max_public_key) {
        Err(x) => fail(x),
        Ok(pk) => {
            let a = Action::Validate(e.key.clone(), pk.clone());
            (At::KeyNew(p, e, old, pk), a)
        }
    }
}

fn key_new(c: &Config, m: &mut Memory, p: Plan, e: Entry, old: Vec<u8>, pk: Vec<u8>, ev: Event) -> Next {
    match bytes(ev, c.kind.max_public_key) {
        Err(x) => fail(x),
        Ok(short) => {
            m.loaded = e.key.clone();
            if c.sealed {
                let a = Action::Seal(key_text(&e));
                (At::KeySeal(p, e, old, short), a)
            } else {
                (At::KeySwap(p, e), Action::Swap(KEY, old, pk))
            }
        }
    }
}

fn key_seal(p: Plan, e: Entry, old: Vec<u8>, short: Vec<u8>, ev: Event) -> Next {
    match bytes(ev, DIGEST_BYTES) {
        Err(x) => fail(x),
        Ok(tag) => (At::KeySwap(p, e), Action::Swap(KEY, old, join(&short, &tag))),
    }
}

fn key_swap(p: Plan, e: Entry, ev: Event) -> Next {
    match flag(&ev) {
        Err(x) => fail(x),
        Ok(_) => have_key(p, e),
    }
}

// Failed sessions. A session counts as failed from its start. It is refunded unless Blind or Finalize fails, the refund
// cannot be written, or the operation is given up after a deadline (engine.rs, desk.rs).

fn times(ev: Event) -> Result<(Vec<u8>, Vec<u64>), Error> {
    let old = bytes(ev, MAX_RECORD)?;
    match read_times(&old) {
        Some(t) => Ok((old, t)),
        None => Err(Error::Store),
    }
}

/// The times of the last day. Times more than SKEW in the future count as now.
fn recent(open: &[u64], now: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < open.len() {
        let t = if open[i].saturating_sub(now) <= SKEW { open[i] } else { now };
        if now.saturating_sub(t) < DAY {
            out.push(t);
        }
        i += 1;
    }
    out
}

/// Without the first time equal to t.
fn without(open: &[u64], t: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let mut found = false;
    let mut i = 0;
    while i < open.len() {
        if !found && open[i] == t {
            found = true;
        } else {
            out.push(open[i]);
        }
        i += 1;
    }
    out
}

fn begin_read(c: &Config, p: Plan, e: Entry, tries: u8, ev: Event) -> Next {
    match times(ev) {
        Err(x) => fail(x),
        Ok((old, open)) => {
            let mut open = recent(&open, p.now);
            if open.len() >= c.failures {
                fail(Error::Budget)
            } else {
                open.push(p.now);
                (At::BeginSwap(p, e, tries), Action::Swap(FAILURES, old, write_times(&open)))
            }
        }
    }
}

/// Requests in one session.
fn count(c: &Config) -> usize {
    if c.kind.outputs > 1 { 1 } else { c.batch }
}

fn begin_swap(c: &Config, p: Plan, e: Entry, tries: u8, ev: Event) -> Next {
    match flag(&ev) {
        Err(x) => fail(x),
        Ok(true) => (At::Nonces(p, e), Action::Random(32 * c.kind.outputs * count(c))),
        Ok(false) => {
            if tries < TRIES { (At::BeginRead(p, e, tries + 1), Action::Read(FAILURES)) } else { fail(Error::Store) }
        }
    }
}

fn refund(began: u64, end: End) -> Next {
    (At::RefundRead(began, end, 0), Action::Read(FAILURES))
}

fn refund_read(began: u64, end: End, tries: u8, ev: Event) -> Next {
    match times(ev) {
        Err(_) => finish(end),
        Ok((old, open)) => {
            let new = write_times(&without(&open, began));
            (At::RefundSwap(began, end, tries), Action::Swap(FAILURES, old, new))
        }
    }
}

fn refund_swap(began: u64, end: End, tries: u8, ev: Event) -> Next {
    match flag(&ev) {
        Ok(false) => {
            if tries < TRIES { (At::RefundRead(began, end, tries + 1), Action::Read(FAILURES)) } else { finish(end) }
        }
        _ => finish(end),
    }
}

// One session.

fn chunks(random: &[u8]) -> Vec<[u8; 32]> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < random.len() / 32 {
        let mut nonce = [0; 32];
        nonce.copy_from_slice(&random[32 * i..32 * i + 32]);
        out.push(nonce);
        i += 1;
    }
    out
}

fn token(c: &Config, p: &Plan, id: &[u8; 32], nonce: &[u8; 32], auth: &[u8; DIGEST_BYTES]) -> Token {
    Token { kind: c.kind.value, nonce: *nonce, digest: p.digest, key_id: *id, auth: *auth }
}

/// The inputs of request number i.
fn inputs(c: &Config, p: &Plan, e: &Entry, nonces: &[[u8; 32]], i: usize) -> Vec<Vec<u8>> {
    let id = key_id(e);
    let mut out = Vec::new();
    let mut j = 0;
    while j < c.kind.outputs {
        out.push(token_input(&token(c, p, &id, &nonces[i * c.kind.outputs + j], &[0; DIGEST_BYTES])));
        j += 1;
    }
    out
}

fn drawn(c: &Config, p: Plan, e: Entry, ev: Event) -> Next {
    let n = 32 * c.kind.outputs * count(c);
    match bytes(ev, n) {
        Err(x) => refund(p.now, End::Fail(x)),
        Ok(random) => {
            if random.len() != n {
                refund(p.now, End::Fail(Error::Malformed))
            } else {
                let nonces = chunks(&random);
                let a = Action::Blind(inputs(c, &p, &e, &nonces, 0), p.extensions.clone());
                (At::Blind(p, e, nonces, Vec::new()), a)
            }
        }
    }
}

fn session_form(c: &Config) -> u8 {
    if count(c) > 1 { GENERIC } else { form(&c.kind) }
}

fn blinded(c: &Config, p: Plan, e: Entry, nonces: Vec<[u8; 32]>, mut requests: Vec<Vec<u8>>, ev: Event) -> Next {
    match bytes(ev, c.kind.max_request) {
        Err(x) => fail(x),
        Ok(b) => {
            requests.push(write_request(c.kind.value, key_id(&e)[31], &b, &p.extensions));
            if requests.len() < count(c) {
                let a = Action::Blind(inputs(c, &p, &e, &nonces, requests.len()), p.extensions.clone());
                (At::Blind(p, e, nonces, requests), a)
            } else {
                let body = if count(c) > 1 { join_requests(&requests) } else { requests[0].clone() };
                let a = Action::Post(p.url.clone(), session_form(c), body, count(c) * (c.kind.response + 3) + 8);
                (At::Post(p, e, nonces), a)
            }
        }
    }
}

/// All or nothing: the number of tokens must not be the issuer's choice.
fn all_parts(parts: &[Option<Vec<u8>>]) -> Result<Vec<Vec<u8>>, Error> {
    let mut out = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while ok && i < parts.len() {
        match &parts[i] {
            Some(x) => out.push(x.clone()),
            None => ok = false,
        }
        i += 1;
    }
    if ok { Ok(out) } else { Err(Error::Refused) }
}

fn responses(c: &Config, ev: Event) -> Result<Vec<Vec<u8>>, Error> {
    match ev {
        Event::Reply(status, media, body) => {
            if status != 200 {
                Err(Error::Refused)
            } else if !eq(&media, &response_media(session_form(c))) {
                Err(Error::Malformed)
            } else if count(c) > 1 {
                let parts = split_responses(&body, &alloc::vec![c.kind; count(c)])?;
                all_parts(&parts)
            } else {
                let mut out = Vec::new();
                out.push(body);
                Ok(out)
            }
        }
        other => Err(error(&other)),
    }
}

fn posted(c: &Config, p: Plan, e: Entry, nonces: Vec<[u8; 32]>, ev: Event) -> Next {
    match responses(c, ev) {
        Err(x) => refund(p.now, End::Fail(x)),
        Ok(parts) => {
            let a = Action::Finalize(parts[0].clone());
            (At::Finalize(p, e, nonces, Vec::new(), parts, 0), a)
        }
    }
}

fn signed(c: &Config, p: &Plan, e: &Entry, nonces: &[[u8; 32]], auths: &[[u8; DIGEST_BYTES]]) -> Vec<Held> {
    let id = key_id(e);
    let mut out = Vec::new();
    let mut j = 0;
    while j < nonces.len() && j < auths.len() {
        out.push(Held { token: token(c, p, &id, &nonces[j], &auths[j]), extensions: p.extensions.clone(), ends: p.till });
        j += 1;
    }
    out
}

fn finalized(
    c: &Config,
    p: Plan,
    e: Entry,
    nonces: Vec<[u8; 32]>,
    mut auths: Vec<[u8; DIGEST_BYTES]>,
    parts: Vec<Vec<u8>>,
    i: usize,
    ev: Event,
) -> Next {
    match ev {
        Event::Outputs(outputs) => {
            if outputs.len() != c.kind.outputs {
                fail(Error::Malformed)
            } else {
                auths.extend_from_slice(&outputs);
                if i + 1 < parts.len() {
                    let a = Action::Finalize(parts[i + 1].clone());
                    (At::Finalize(p, e, nonces, auths, parts, i + 1), a)
                } else {
                    let got = signed(c, &p, &e, &nonces, &auths);
                    (At::AddRead(p, got), Action::Read(WALLET))
                }
            }
        }
        other => fail(error(&other)),
    }
}

/// Appends the tokens from number `from` on.
fn append(out: &mut Vec<Held>, list: &[Held], from: usize) {
    let mut i = from;
    while i < list.len() {
        out.push(list[i].clone());
        i += 1;
    }
}

fn stays(c: &Config, p: &Plan, x: &Held) -> bool {
    live(c, p, x) && (x.ends < p.till || !fit(p, x))
}

/// The tokens that have not ended, but those of this cell for the next period.
fn others(c: &Config, p: &Plan, held: &[Held]) -> Vec<Held> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < held.len() {
        if stays(c, p, &held[i]) {
            out.push(held[i].clone());
        }
        i += 1;
    }
    out
}

/// The stored tokens and the new ones. The oldest make room, which only a change of configuration can require.
fn add(held: Vec<Held>, got: &[Held]) -> Vec<Held> {
    let mut all = held;
    append(&mut all, got, 0);
    let mut out = Vec::new();
    append(&mut out, &all, all.len().saturating_sub(MAX_HELD));
    out
}

fn add_read(c: &Config, p: Plan, got: Vec<Held>, ev: Event) -> Next {
    match wallet(ev) {
        Err(x) => refund(p.now, End::Fail(x)),
        Ok((old, w)) => {
            let held = add(others(c, &p, &w.held), &got);
            let new = write_wallet(&Wallet { version: w.version + 1, held });
            (At::AddSwap(p, got), Action::Swap(WALLET, old, new))
        }
    }
}

fn add_swap(p: Plan, got: Vec<Held>, ev: Event) -> Next {
    match flag(&ev) {
        Err(x) => refund(p.now, End::Fail(x)),
        Ok(false) => refund(p.now, End::Fail(Error::Store)),
        Ok(true) => refund(p.now, End::Count(got.len())),
    }
}

/// The next action, from the result of the last one.
pub fn step(c: &Config, m: &mut Memory, at: At, ev: Event) -> Next {
    match at {
        At::Idle => fail(Error::Malformed),
        At::DueRead(p) => due_read(c, p, ev),
        At::List(p, old, new) => listed(c, p, old, new, ev),
        At::DueSwap(p) => due_swap(c, m, p, ev),
        At::TakeRead(p) => take_read(c, p, ev),
        At::TakeSwap(x) => take_swap(x, ev),
        At::KeyRead(p, e) => key_read(c, p, e, ev),
        At::KeyCheck(p, e, old) => key_check(c, p, e, old, ev),
        At::KeyOld(p, e, old) => key_old(c, m, p, e, old, ev),
        At::KeyGet(p, e, old) => key_fetched(c, p, e, old, ev),
        At::KeyNew(p, e, old, pk) => key_new(c, m, p, e, old, pk, ev),
        At::KeySeal(p, e, old, short) => key_seal(p, e, old, short, ev),
        At::KeySwap(p, e) => key_swap(p, e, ev),
        At::BeginRead(p, e, n) => begin_read(c, p, e, n, ev),
        At::BeginSwap(p, e, n) => begin_swap(c, p, e, n, ev),
        At::Nonces(p, e) => drawn(c, p, e, ev),
        At::Blind(p, e, nonces, requests) => blinded(c, p, e, nonces, requests, ev),
        At::Post(p, e, nonces) => posted(c, p, e, nonces, ev),
        At::Finalize(p, e, nonces, auths, parts, i) => finalized(c, p, e, nonces, auths, parts, i, ev),
        At::AddRead(p, got) => add_read(c, p, got, ev),
        At::AddSwap(p, got) => add_swap(p, got, ev),
        At::RefundRead(t, end, n) => refund_read(t, end, n, ev),
        At::RefundSwap(t, end, n) => refund_swap(t, end, n, ev),
        At::ForgetRead => forget_read(ev),
        At::ForgetSwap => forget_swap(ev),
    }
}

#[cfg(test)]
mod tests {
    use sylvanite_core::params::REF_LEN;
    use super::*;
    use crate::accept::{config_ok, Cell};
    use crate::auth::{write_offer, Offer};
    use crate::directory::Directory;
    use crate::json::write_directory;
    use crate::kind::kind;
    use crate::message::Challenge;
    use alloc::vec;

    fn config() -> Config {
        Config {
            kind: kind(0x5303).unwrap(),
            issuer: b"i.example".to_vec(),
            base: b"https://i.example".to_vec(),
            request_url: vec![],
            key_base: vec![],
            origins: None,
            cells: vec![Cell { info: b"o.example".to_vec(), extensions: vec![] }],
            batch: 1,
            window: 100,
            period: 10,
            failures: 1,
            sealed: false,
        }
    }

    /// Runs one operation over the records; Finalize fails if `bad`. Returns the last action and the number of posts.
    fn run(c: &Config, m: &mut Memory, records: &mut [Vec<u8>; 4], op: u8, now: u64, bad: bool) -> (Action, usize) {
        let challenge = Challenge { kind: 0x5303, issuer: c.issuer.clone(), context: vec![], origin_info: b"o.example".to_vec() };
        let offer = write_offer(&Offer { challenge, token_key: None, max_age: None, extensions: vec![] });
        let field = if op == REFILL { vec![0] } else { offer };
        let keys = vec![Entry { kind: 0x5303, key: vec![3; REF_LEN], not_before: 0, not_after: 1 << 24 }];
        let (mut at, mut a) = start(c, m, op, &field, b"o.example", now);
        let mut posts = 0;
        loop {
            let ev = match &a {
                Action::Read(r) => Event::Bytes(records[*r as usize].clone()),
                Action::Swap(r, old, new) => {
                    assert_eq!(&records[*r as usize], old);
                    records[*r as usize] = new.clone();
                    Event::Flag(true)
                }
                Action::List => Event::Bytes(crate::lists::dated(now, &write_directory(&Directory { uri: b"/r".to_vec(), keys: keys.clone() }))),
                Action::Get(..) | Action::Validate(..) | Action::Blind(..) => Event::Bytes(vec![1; 64]),
                Action::Random(n) => Event::Bytes(vec![now as u8; *n]),
                Action::Post(url, form, ..) => {
                    assert_eq!(url, b"https://i.example/r");
                    posts += 1;
                    Event::Reply(200, response_media(*form), vec![])
                }
                Action::Finalize(_) if !bad => Event::Outputs(vec![[7; DIGEST_BYTES]]),
                Action::Finalize(_) => Event::Failed(Error::Oprf(0)),
                _ => return (a, posts),
            };
            (at, a) = step(c, m, at, ev);
        }
    }

    #[test]
    fn operations() {
        let c = config();
        assert!(config_ok(&c) && !config_ok(&Config { period: 0, ..config() }));
        let (mut m, mut r) = (memory(), [vec![], vec![], vec![], vec![]]);
        assert!(matches!(run(&c, &mut memory(), &mut r, SHOW, 1, false), (Action::Fail(Error::Empty), 0)));
        assert!(matches!(run(&c, &mut m, &mut r, REFILL, 1, false), (Action::Count(1), 1)));
        assert!(matches!(run(&c, &mut m, &mut r, REFILL, 9, false), (Action::Count(0), 0)));
        assert!(matches!(run(&c, &mut memory(), &mut r, SHOW, 9, false), (Action::Fail(Error::Empty), 0)));
        assert!(matches!(run(&c, &mut m, &mut r, REFILL, 10, false), (Action::Count(1), 1)));
        assert_eq!(read_wallet(&r[WALLET as usize]).unwrap().held.len(), 2);
        assert!(matches!(run(&c, &mut m, &mut r, SHOW, 11, false), (Action::Header(_), 0)));
        assert!(matches!(run(&c, &mut m, &mut r, REFILL, 20, false), (Action::Count(1), 1)));
        assert!(matches!(run(&c, &mut m, &mut r, SHOW, 21, false), (Action::Fail(Error::Empty), 0)));
        assert!(matches!(run(&c, &mut m, &mut r, REFILL, 30, true), (Action::Fail(Error::Oprf(0)), 1)));
        assert!(matches!(run(&c, &mut m, &mut r, REFILL, 40, false), (Action::Fail(Error::Budget), 0)));
        assert!(matches!(run(&c, &mut memory(), &mut r, SHOW, 40, false), (Action::Fail(Error::Empty), 0)));
        assert!(matches!(run(&c, &mut memory(), &mut r, SHOW, 39, false), (Action::Header(_), 0)));
        assert!(matches!(run(&c, &mut m, &mut r, REFILL, 30 + DAY, false), (Action::Count(1), 1)));
        assert!(matches!(run(&c, &mut m, &mut r, FORGET, 31 + DAY, false), (Action::Count(0), 0)));
        assert!(matches!(run(&c, &mut memory(), &mut r, SHOW, 40 + DAY, false), (Action::Fail(Error::Empty), 0)));
        assert!(matches!(run(&c, &mut m, &mut r, 2, 1, false), (Action::Fail(Error::Malformed), 0)));
    }

    #[test]
    fn nonces_of_a_session() {
        let with = |outputs| Config { kind: crate::kind::Kind { outputs, ..config().kind }, batch: 3, ..config() };
        assert_eq!([1, 2, 31].map(|n| count(&with(n))), [3, 1, 1]);
        let (c, e) = (with(2), Entry { kind: 0x5303, key: vec![3; REF_LEN], not_before: 0, not_after: 1 });
        let (p, nonces) = (plan(&c, REFILL, 0, 0), [[0; 32], [1; 32], [2; 32], [3; 32]]);
        assert_eq!(inputs(&c, &p, &e, &nonces, 1).iter().map(|x| x[2]).collect::<Vec<_>>(), [2, 3]);
        let tokens = |n, m| signed(&c, &p, &e, &nonces[..n], &vec![[0; DIGEST_BYTES]; m]).len();
        assert_eq!([tokens(2, 2), tokens(1, 2), tokens(2, 1)], [2, 1, 1]);
    }
}
