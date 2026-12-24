//! The client object with its rules on names of records, deadlines, the times of refills, one refill at a time, forgetting
//! and the list of keys. The caller performs each `Io` and passes back what came of it, with the clock at that moment.
//! The limit of 16 KiB on the header, the turns of visits and the pass over the cells (SPEC.md 11.4) are the caller's.

use crate::accept::Config;
use crate::bytes::{eq, get64, join, put16, put64, put_vec16};
use crate::engine::{self, Client, SLACK};
use crate::error::Error;
use crate::machine::{Action, Event, DONE, FAILURES, FORGET, REFILL, SHOW, WALLET};
use crate::sha256::sha256;
use alloc::vec::Vec;
use sylvanite_core::scheme::Scheme;

/// Further records: a version and the time until which a refill is at work; whether tokens were forgotten since it took the lease.
pub const LEASE: u8 = 4;
pub const BAR: u8 = 5;

const DAY: u64 = 86400;
/// Refills start from OPEN seconds after the start of a period until CLOSE seconds before its end, and last LIFE seconds.
pub const OPEN: u64 = 3600;
pub const CLOSE: u64 = 7200;
pub const LIFE: u64 = 3600;

/// A u64 is the last second for the step: later, the caller writes and sends nothing, and the event that it passes is ignored.
pub enum Io {
    /// The record of this name: Bytes, empty if absent.
    Read(Vec<u8>, u64),
    /// Replace the record by the second string if it still equals the first, atomically and durably: Flag.
    Swap(Vec<u8>, u64, Vec<u8>, Vec<u8>),
    /// Replace the record, durably: Flag(true).
    Put(Vec<u8>, u64, Vec<u8>),
    /// The list of keys bundled with the client: Bytes.
    File,
    /// As in `Action`.
    Get(Vec<u8>, usize, u64),
    Post(Vec<u8>, u8, Vec<u8>, usize, u64),
    /// Draw so many random bytes and call `inner`.
    Coins(usize),
    Header(Vec<u8>),
    Count(usize),
    Fail(Error),
}

/// What is under way. In the stages from BARRING on, the action of the engine waits.
pub const IDLE: u8 = 0;
pub const PASS: u8 = 1;
pub const WORK: u8 = 2;
pub const LIST: u8 = 3;
pub const BARRING: u8 = 4;
pub const PEEK: u8 = 5;
pub const TAKE: u8 = 6;
pub const UNBAR: u8 = 7;
pub const BARRED: u8 = 8;
pub const RELEASE: u8 = 9;

/// The state of the rules. It holds no secret.
pub struct Clerk {
    pub op: u8,
    pub started: bool,
    pub shelf: u8,
    pub began: u64,
    pub last: u64,
    pub stage: u8,
    /// Whether this object has the lease; the record as read, and its version.
    pub holds: bool,
    pub lease: Vec<u8>,
    pub version: u64,
}

pub struct Desk<K, St> {
    pub client: Client<K, St>,
    pub site: Vec<u8>,
    pub clerk: Clerk,
    pub todo: Action,
}

/// One try for each cell and period cannot use up the failures of a day, so their count never shows.
pub fn roomy(c: &Config) -> bool {
    DAY <= c.period && c.period <= 1 << 32 && c.cells.len() <= c.failures / 2
}

/// An object for one visit to a site (SHOW), one refill of a cell, or the forgetting of one shelf.
pub fn open<S: Scheme>(
    config: Config,
    secret: [u8; 32],
    op: u8,
    site: Vec<u8>,
) -> Result<Desk<S::Key, S::State>, Error> {
    if !roomy(&config) || (op != SHOW && op != REFILL && op != FORGET) {
        return Err(Error::Malformed);
    }
    let client = engine::new::<S>(config, secret)?;
    let clerk = Clerk { op, started: false, shelf: 0, began: 0, last: 0, stage: IDLE, holds: false, lease: Vec::new(), version: 0 };
    Ok(Desk { client, site, clerk, todo: Action::List })
}

/// Whether a response may be answered with a token. `name` is the host of the URL, and `site` the same with the port.
pub fn answers<K, St>(d: &Desk<K, St>, status: u64, redirected: bool, scheme: &[u8], name: &[u8], site: &[u8]) -> bool {
    crate::host::answers(status, redirected, scheme, name) && eq(site, &d.site)
}

/// A digest of the period and the cells.
fn layout(c: &Config) -> [u8; 32] {
    let mut text = Vec::new();
    put64(&mut text, c.period);
    let mut i = 0;
    while i < c.cells.len() {
        put_vec16(&mut text, &c.cells[i].info);
        put_vec16(&mut text, &c.cells[i].extensions);
        i += 1;
    }
    sha256(&text)
}

/// The name of a record. Objects share records if they have the same issuer, type, period and cells.
pub fn name(c: &Config, r: u8, shelf: u8) -> Vec<u8> {
    let mut head = Vec::new();
    head.push(r);
    head.push(if r == WALLET { shelf } else { 0 });
    put16(&mut head, c.kind.value);
    head.extend_from_slice(&layout(c));
    join(&head, &c.issuer)
}

/// The wallet has three shelves. A visit uses that of its period, and a refill that of the next.
pub fn shelf(c: &Config, op: u8, now: u64) -> u8 {
    let n = now / c.period % 3;
    (if op == REFILL { (n + 1) % 3 } else { n }) as u8
}

/// Whether a refill may start. So all steps of refills lie well inside a period.
pub fn due(c: &Config, now: u64) -> bool {
    let x = now % c.period;
    OPEN <= x && x < c.period - CLOSE
}

/// Whether a pass over the cells that began at `began` may start its next cell. So a stalled cell cannot move the start
/// of the next one to the end of the time for refills.
pub fn opens(c: &Config, began: u64, now: u64) -> bool {
    let end = began.saturating_add(LIFE);
    due(c, began) && due(c, end) && now <= end
}

/// The date of a bundled list is tested against the period, so that the test does not show the clock.
fn timely(c: &Config, began: u64, text: &[u8]) -> bool {
    let end = (began - began % c.period).saturating_add(c.period);
    match get64(text) {
        Some((date, _)) => end - CLOSE <= date.saturating_add(c.window) && date <= end.saturating_add(DAY),
        None => false,
    }
}

fn lease_text(version: u64, until: u64) -> Vec<u8> {
    let mut out = Vec::new();
    put64(&mut out, version);
    put64(&mut out, until);
    out
}

fn read_lease(b: &[u8]) -> Option<(u64, u64)> {
    if b.len() == 0 {
        return Some((0, 0));
    }
    let Some((version, rest)) = get64(b) else { return None };
    let Some((until, rest)) = get64(rest) else { return None };
    if rest.len() == 0 && version < u64::MAX - 1 { Some((version, until)) } else { None }
}

fn ends(a: &Action) -> bool {
    match a {
        Action::Header(_) => true,
        Action::Count(_) => true,
        Action::Fail(_) => true,
        _ => false,
    }
}

fn swaps(a: &Action, record: u8) -> bool {
    match a {
        Action::Swap(r, _, _) => *r == record,
        _ => false,
    }
}

fn outer(a: &Action) -> bool {
    match a {
        Action::Read(_) => true,
        Action::Swap(_, _, _) => true,
        Action::Get(_, _) => true,
        Action::Post(_, _, _, _) => true,
        _ => false,
    }
}

fn lists(a: &Action) -> bool {
    match a {
        Action::List => true,
        _ => false,
    }
}

/// The stage and the deadline for a new action of the engine.
pub fn plan(k: &mut Clerk, a: &Action, drawn: bool, now: u64) {
    let end = k.began.saturating_add(if k.op == REFILL { LIFE } else { SLACK });
    let soon = now.saturating_add(SLACK);
    k.last = if swaps(a, FAILURES) && !drawn && soon < end { soon } else { end };
    k.stage = if ends(a) {
        if k.holds { RELEASE } else { IDLE }
    } else if swaps(a, DONE) {
        PEEK
    } else if swaps(a, WALLET) && k.op == REFILL {
        BARRED
    } else if lists(a) {
        LIST
    } else if outer(a) {
        PASS
    } else {
        WORK
    };
}

pub enum Heard {
    /// The stage has changed, and the action of the engine is still to come.
    Next,
    /// The result of that action.
    Give(Event),
    /// The operation is given up.
    Quit,
}

fn yes(ev: &Event) -> bool {
    match ev {
        Event::Flag(b) => *b,
        _ => false,
    }
}

fn refuse() -> Heard {
    Heard::Give(Event::Failed(Error::Store))
}

fn goes(k: &mut Clerk, ok: bool, stage: u8) -> Heard {
    if ok {
        k.stage = stage;
        Heard::Next
    } else {
        refuse()
    }
}

fn peeked(k: &mut Clerk, ev: Event, now: u64) -> Heard {
    match ev {
        Event::Bytes(b) => match read_lease(&b) {
            Some((version, until)) => {
                k.lease = b;
                k.version = version;
                goes(k, until < now, TAKE)
            }
            None => refuse(),
        },
        _ => refuse(),
    }
}

fn unbarred(ev: &Event) -> bool {
    match ev {
        Event::Bytes(b) => b.len() == 0,
        _ => false,
    }
}

fn filed(c: &Config, began: u64, ev: Event) -> Event {
    match ev {
        Event::Bytes(text) => {
            if timely(c, began, &text) { Event::Bytes(text) } else { Event::Failed(Error::Directory) }
        }
        other => other,
    }
}

/// What follows from the result of a step of the caller.
pub fn heard(c: &Config, k: &mut Clerk, ev: Event, now: u64) -> Heard {
    let stage = k.stage;
    if k.last < now || stage == IDLE || stage == WORK {
        k.stage = IDLE;
        Heard::Quit
    } else if stage == PASS {
        Heard::Give(ev)
    } else if stage == LIST {
        Heard::Give(filed(c, k.began, ev))
    } else if stage == PEEK {
        peeked(k, ev, now)
    } else if stage == TAKE {
        k.holds = yes(&ev);
        goes(k, yes(&ev), UNBAR)
    } else if stage == BARRED {
        goes(k, unbarred(&ev), PASS)
    } else if stage == RELEASE {
        k.stage = IDLE;
        Heard::Next
    } else {
        goes(k, yes(&ev), PASS)
    }
}

/// The steps of the clerk's own stages.
pub fn own(c: &Config, k: &Clerk) -> Io {
    if k.stage == PEEK {
        Io::Read(name(c, LEASE, 0), k.last)
    } else if k.stage == TAKE {
        let until = k.began.saturating_add(LIFE + SLACK);
        Io::Swap(name(c, LEASE, 0), k.last, k.lease.clone(), lease_text(k.version + 1, until))
    } else if k.stage == RELEASE {
        Io::Put(name(c, LEASE, 0), k.last, lease_text(k.version + 2, 0))
    } else if k.stage == BARRED {
        Io::Read(name(c, BAR, 0), k.last)
    } else if k.stage == UNBAR {
        Io::Put(name(c, BAR, 0), k.last, Vec::new())
    } else {
        Io::Put(name(c, BAR, 0), k.last, alloc::vec![1; 1])
    }
}

fn pass(c: &Config, k: &Clerk, a: Action) -> Io {
    match a {
        Action::Read(r) => Io::Read(name(c, r, k.shelf), k.last),
        Action::Swap(r, old, new) => Io::Swap(name(c, r, k.shelf), k.last, old, new),
        Action::Get(url, limit) => Io::Get(url, limit, k.last),
        Action::Post(url, form, body, limit) => Io::Post(url, form, body, limit, k.last),
        Action::Header(value) => Io::Header(value),
        Action::Count(n) => Io::Count(n),
        Action::Fail(e) => Io::Fail(e),
        _ => Io::Fail(Error::Malformed),
    }
}

fn wanted<S: Scheme>(d: &Desk<S::Key, S::State>) -> Io {
    match engine::coins::<S>(&d.client, &d.todo) {
        Some(n) => Io::Coins(n),
        None => Io::Fail(Error::Malformed),
    }
}

/// The step for the stage.
pub fn emit<S: Scheme>(d: &mut Desk<S::Key, S::State>) -> Io {
    let stage = d.clerk.stage;
    if stage == IDLE || stage == PASS {
        let a = core::mem::replace(&mut d.todo, Action::List);
        pass(&d.client.config, &d.clerk, a)
    } else if stage == WORK {
        wanted::<S>(d)
    } else if stage == LIST {
        Io::File
    } else {
        own(&d.client.config, &d.clerk)
    }
}

fn enter<S: Scheme>(d: &mut Desk<S::Key, S::State>, a: Action, now: u64) -> Io {
    plan(&mut d.clerk, &a, d.client.engine.drawn, now);
    d.todo = a;
    emit::<S>(d)
}

/// Whether the operation starts, and on which shelf.
pub fn admit(c: &Config, k: &mut Clerk, field: &[u8], now: u64) -> bool {
    let again = k.started && k.op != SHOW;
    let picks = field.len() == 1 && field[0] < 3;
    if again || (k.op == REFILL && !due(c, now)) || (k.op == FORGET && !picks) {
        false
    } else {
        k.started = true;
        k.began = now;
        k.shelf = if k.op == FORGET { field[0] } else { shelf(c, k.op, now) };
        true
    }
}

/// For SHOW, `field` is the WWW-Authenticate value that the site sent, and an earlier operation is given up. Otherwise it is
/// one byte, the number of the cell or the shelf, and the object serves once. Count(0) if the operation does not start.
pub fn start<S: Scheme>(d: &mut Desk<S::Key, S::State>, field: &[u8], now: u64) -> Io {
    if !admit(&d.client.config, &mut d.clerk, field, now) {
        return Io::Count(0);
    }
    let a = engine::begin(&mut d.client, d.clerk.op, field, &d.site, now);
    plan(&mut d.clerk, &a, false, now);
    if d.clerk.op == FORGET {
        d.clerk.stage = BARRING;
    }
    d.todo = a;
    emit::<S>(d)
}

fn follow<S: Scheme>(d: &mut Desk<S::Key, S::State>, h: Heard, now: u64) -> Io {
    match h {
        Heard::Next => emit::<S>(d),
        Heard::Give(ev) => {
            let a = engine::resume(&mut d.client, ev, now);
            enter::<S>(d, a, now)
        }
        Heard::Quit => Io::Fail(Error::Store),
    }
}

/// After any step but Coins.
pub fn resume<S: Scheme>(d: &mut Desk<S::Key, S::State>, ev: Event, now: u64) -> Io {
    let h = heard(&d.client.config, &mut d.clerk, ev, now);
    follow::<S>(d, h, now)
}

/// After Coins. None means that the generator failed.
pub fn inner<S: Scheme>(d: &mut Desk<S::Key, S::State>, coins: Option<Vec<u8>>, now: u64) -> Io {
    let a = core::mem::replace(&mut d.todo, Action::List);
    let next = engine::inner::<S>(&mut d.client, a, coins, now);
    enter::<S>(d, next, now)
}
