//! The client: performs the steps of desk.rs, one after the other. It splits URLs, keeps the deadlines and repeats a failed forget.

use super::logic::accept::{self, Cell, Config};
use super::logic::auth::read_offers;
use super::logic::desk::{self, Io};
use super::logic::kind::{request_media, response_media};
use super::logic::machine::{Event, FORGET, REFILL, SHOW, WALLET};
use super::logic::{bytes, record, sha256::sha256};
use super::store::private_dir;
use super::{Error, Reply, Steps, TokenType, defaults, failures, now, text};
use crate::{Coins, guarded};
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::PathBuf;
use std::thread::{sleep, spawn};
use std::{sync::mpsc::sync_channel, time::Duration};
use zeroize::Zeroizing;

/// The client's records. Names and contents are secret, and nobody else may write, restore or erase them. The client ends each
/// record with a check value, which detects damage, not tampering.
pub trait Records {
    /// Empty only if there is no such record. A read that fails is an error.
    fn read(&mut self, name: &[u8]) -> io::Result<Vec<u8>>;
    /// Excludes other writers of this record, passes it to `allow`, and if that gives true replaces it atomically and durably.
    fn update(&mut self, name: &[u8], new: &[u8], allow: &mut dyn FnMut(&[u8]) -> bool) -> io::Result<()>;
    /// Waits up to five seconds for other visits to this record, which then wait until the call with None. Sites could see them overlap.
    fn turn(&mut self, name: Option<&[u8]>);
}

/// The way to the issuer: a new connection for each call, no redirects, cookies or cache, and a relay if the issuer
/// must not see addresses. A call sends nothing after `seconds` and returns by then. Errors are `Network`, or `Malformed` for a
/// body over the limit.
pub trait Http {
    /// The body of a 200.
    fn get(&mut self, url: &str, limit: usize, seconds: u64) -> Result<Vec<u8>, Error>;
    /// Posts a token request, once, with the client's credentials.
    fn post(&mut self, url: &str, content_type: &str, accept: &str, body: &[u8], limit: usize, seconds: u64) -> Result<Reply, Error>;
    /// Whether loopback is this machine, so that plain HTTP to it is safe. False through a proxy.
    fn loopback(&self) -> bool;
}

/// All clients of an application must have the same settings, with a `secret` each or none at all.
pub struct Settings {
    pub token_type: TokenType,
    /// The name in challenges.
    pub issuer: String,
    /// Scheme, host and port of the issuer.
    pub base: String,
    /// From `publish`, distributed with the application.
    pub list: Vec<u8>,
    /// What is requested in each period and shown in the next: at most 16.
    pub cells: Vec<Cell>,
    /// A MAC key that writers of the records cannot read. Without it each refill validates the public key again.
    pub secret: Option<Zeroizing<[u8; 32]>>,
    /// Relays: where requests go and keys are fetched, if not empty.
    pub request_url: String,
    pub key_base: String,
    /// The sites whose challenges are answered; None for any.
    pub origins: Option<Vec<String>>,
    /// Requests per refill, for V192 and V192T.
    pub batch: usize,
    /// Seconds, at least a day.
    pub period: u64,
}

impl Settings {
    /// One cell, for this origin_info and no extensions.
    pub fn new(token_type: TokenType, issuer: &str, base: &str, list: Vec<u8>, origin_info: &str) -> Self {
        let (cells, none) = (vec![Cell { info: origin_info.into(), extensions: Vec::new() }], String::new);
        let (issuer, base) = (issuer.into(), base.into());
        Settings { token_type, issuer, base, list, cells, secret: None, request_url: none(), key_base: none(), origins: None, batch: 1, period: 86400 }
    }
}

/// Scheme, host, and host with port.
fn parts(url: &str) -> Option<(&str, &str, &str)> {
    let (scheme, rest) = url.split_once("://").filter(|x| ["http", "https"].contains(&x.0))?;
    let site = rest.split(['/', '?', '#']).next().filter(|s| !s.contains(['@', '\\']))?;
    let port = site.rfind(':').filter(|&i| !site[i..].contains(']'));
    Some((scheme, &site[..port.unwrap_or(site.len())], site))
}

pub(super) fn secure(url: &str, loopback: bool) -> bool {
    parts(url).is_some_and(|p| accept::secure(p.0.as_bytes(), if loopback { p.1.as_bytes() } else { b"" }))
}

/// Bytes of the check value.
const CHECK: usize = 16;
/// What the steps get for a damaged record: too short to be read as any record, and never written.
const DAMAGED: &[u8] = &[0];

fn check(name: &[u8], record: &[u8]) -> [u8; 32] {
    sha256(&Zeroizing::new([&sha256(name), record].concat()))
}

/// The record and its check value. An empty record is absent, and has none.
fn sealed(name: &[u8], record: &[u8]) -> Zeroizing<Vec<u8>> {
    guarded(|| Zeroizing::new(if record.is_empty() { Vec::new() } else { [record, &check(name, record)[..CHECK]].concat() }))
}

/// The record, if it matches its check value. A parser would take bytes of tokens for lengths after a damaged length. Call it in a guard.
fn opened<'a>(name: &[u8], stored: &'a [u8]) -> &'a [u8] {
    let (record, value) = stored.split_at(stored.len().saturating_sub(CHECK));
    if stored.is_empty() || bytes::ct_eq(&check(name, record)[..CHECK], value) { record } else { DAMAGED }
}

/// Fetches tokens a period ahead, when the application calls `refill`, and shows one at each visit. Keep one object for refills
/// and another for visits, on the same records, or the issuer can hold up a visit. Open a new one for a new list.
pub struct Client<R, H> {
    steps: Steps,
    list: Vec<u8>,
    records: R,
    http: H,
    clock: Box<dyn Fn() -> u64 + Send>,
}

impl<R: Records, H: Http> Client<R, H> {
    /// `Malformed` if a setting is out of range, or if a URL is neither https nor a loopback address that `http` allows.
    /// Names are hosts, not URLs, and must be those of the origin byte for byte.
    pub fn new(s: Settings, records: R, http: H) -> Result<Self, Error> {
        if ![&s.base, &s.request_url, &s.key_base].into_iter().all(|u| u.is_empty() || secure(u, http.loopback()))
            || s.base.ends_with('/') || s.issuer.contains('/') || s.cells.iter().any(|c| c.info.contains(&b'/'))
        {
            return Err(Error::Malformed);
        }
        let config = Config {
            request_url: s.request_url.into(),
            key_base: s.key_base.into(),
            origins: s.origins.map(|all| all.into_iter().map(Into::into).collect()),
            failures: failures(s.cells.len()),
            cells: s.cells,
            batch: s.batch,
            period: s.period,
            sealed: s.secret.is_some(),
            ..defaults(s.token_type.kind, &s.issuer, &s.base)
        };
        let steps = Steps::open(config, s.secret.as_deref().unwrap_or(&[0; 32]), SHOW, b"")?;
        Ok(Client { steps, list: s.list, records, http, clock: Box::new(now) })
    }

    /// For tests: seconds since 1970.
    pub fn with_clock(mut self, clock: impl Fn() -> u64 + Send + 'static) -> Self {
        self.clock = Box::new(clock);
        self
    }

    /// The tokens for this period and for the next. Older ones stay in the records until `forget`, or until a refill
    /// obtains tokens three periods, or a multiple of three, after the one that fetched them.
    pub fn held(&mut self) -> Result<[usize; 2], Error> {
        let (c, now) = (self.steps.config(), (self.clock)());
        let mut count = |op, after| {
            let name = desk::name(c, WALLET, desk::shelf(c, op, now));
            let stored = Zeroizing::new(self.records.read(&name).or(Err(Error::Store))?);
            // One word leaves the guard.
            let n = guarded(|| record::read_wallet(opened(&name, &stored)).map_or(usize::MAX, |w| w.held.iter().filter(|x| x.ends > after).count()));
            if n == usize::MAX { Err(Error::Store) } else { Ok(n) }
        };
        Ok([count(SHOW, now)?, count(REFILL, now.saturating_add(c.period))?])
    }

    /// Requests tokens for each cell that has not been tried in this period. It does nothing in the first hour and the last
    /// three. Call it at random times, never because of a visit. Returns the number of tokens fetched, or the first error after trying all
    /// cells. A try that fails after the list was accepted uses up the period. Zero means closed hours, or tried already.
    pub fn refill(&mut self, rng: &mut impl Coins) -> Result<usize, Error> {
        let (began, mut all) = ((self.clock)(), Vec::new());
        for i in 0..self.steps.config().cells.len() {
            if desk::opens(self.steps.config(), began, (self.clock)()) {
                all.push(self.once(REFILL, i as u8, rng));
            }
        }
        all.into_iter().sum()
    }

    /// Drops the tokens stored under these settings, and those of the cell that is being requested. For a change of user,
    /// call it again after a refill that was at work.
    pub fn forget(&mut self, rng: &mut impl Coins) -> Result<(), Error> {
        let mut tries = 0;
        for shelf in 0..3 {
            while let Err(e) = self.once(FORGET, shelf, rng) {
                tries += 1;
                if tries > 40 {
                    return Err(e);
                }
                sleep(Duration::from_millis(250));
            }
        }
        Ok(())
    }

    /// The Authorization value for the response to a request for `url` that was not redirected, or None if it asks for no
    /// token. Call it once a visit, and send the value to that URL at once and only once.
    pub fn authorize(&mut self, url: &str, status: u16, www_authenticate: &[u8], rng: &mut impl Coins) -> Result<Option<Zeroizing<String>>, Error> {
        let (scheme, name, site) = parts(url).ok_or(Error::Malformed)?;
        let name = if self.http.loopback() { name } else { "" };
        self.steps.renew(SHOW, site.as_bytes())?;
        let asked = self.steps.answers(status.into(), false, scheme.as_bytes(), name.as_bytes(), site.as_bytes());
        if !asked || www_authenticate.len() > 16384 || read_offers(www_authenticate).is_empty() {
            return Ok(None);
        }
        let value = self.run(www_authenticate, true, rng);
        self.records.turn(None);
        value.map(|v| Some(v.0))
    }

    fn once(&mut self, op: u8, field: u8, rng: &mut impl Coins) -> Result<usize, Error> {
        self.steps.renew(op, b"")?;
        self.run(&[field], false, rng).map(|v| v.1)
    }

    /// Not after `last`. A write that ends later counts as failed.
    fn write(&mut self, name: &[u8], last: u64, old: Option<&[u8]>, new: &[u8], at: &mut u64) -> Result<Event, Error> {
        let (mut same, clock) = (false, &self.clock);
        let done = self.records.update(name, &sealed(name, new), &mut |stored| {
            same = old.is_none_or(|old| guarded(|| bytes::ct_eq(opened(name, stored), old)));
            *at = clock();
            same && *at <= last
        });
        if done.is_err() || *at > last || clock() > last { Err(Error::Store) } else { Ok(Event::Flag(same)) }
    }

    fn run(&mut self, field: &[u8], visit: bool, rng: &mut impl Coins) -> Result<(Zeroizing<String>, usize), Error> {
        let mut io = self.steps.start(field, (self.clock)(), rng);
        loop {
            let mut at = (self.clock)();
            let url = |u| String::from_utf8(u).or(Err(Error::Malformed));
            let fault = |e| if e == Error::Malformed { e } else { Error::Network };
            let result = match io {
                Io::Get(.., last) | Io::Post(.., last) if at > last => Err(Error::Network),
                Io::Read(name, _) => {
                    self.records.turn(visit.then_some(&name));
                    let r = self.records.read(&name).map(Zeroizing::new);
                    at = (self.clock)();
                    r.map(|stored| Event::Bytes(guarded(|| opened(&name, &stored).to_vec()))).or(Err(Error::Store))
                }
                Io::Swap(name, last, old, new) => self.write(&name, last, Some(&Zeroizing::new(old)), &Zeroizing::new(new), &mut at),
                Io::Put(name, last, new) => self.write(&name, last, None, &new, &mut at),
                Io::File => Ok(Event::Bytes(self.list.clone())),
                Io::Get(to, limit, last) => {
                    let r = self.http.get(&url(to)?, limit, last - at);
                    at = (self.clock)();
                    r.map(Event::Bytes).map_err(fault)
                }
                Io::Post(to, form, body, limit, last) => {
                    let r = self.http.post(&url(to)?, &text(request_media(form)), &text(response_media(form)), &body, limit, last - at);
                    at = (self.clock)();
                    r.map(|r| Event::Reply(r.status, r.content_type.into(), r.body)).map_err(fault)
                }
                Io::Header(value) => {
                    // Public: it goes to the site.
                    sylvanite_ct::public_slice(&value);
                    let value = Zeroizing::new(guarded(|| text(value)));
                    return if at > self.steps.last() { Err(Error::Store) } else { Ok((value, 0)) };
                }
                Io::Fail(e) => return Err(e.into()),
                Io::Count(n) => return Ok((Zeroizing::default(), n)),
                _ => return Err(Error::Malformed),
            };
            io = self.steps.step(result.unwrap_or_else(|e| Event::Failed(e.into())), at, rng);
        }
    }
}

/// One file for each record, in a directory that several processes may share. Tested on Linux only.
pub struct RecordFiles(PathBuf, Option<File>);

impl RecordFiles {
    /// On Unix only the owner has access to the directory, or it fails.
    pub fn open(dir: impl Into<PathBuf>) -> io::Result<Self> {
        let dir = dir.into();
        private_dir(&dir).map(|()| RecordFiles(dir, None))
    }

    fn path(&self, name: &[u8]) -> PathBuf {
        self.0.join(text(bytes::hex(&sha256(name))))
    }
}

impl Records for RecordFiles {
    fn read(&mut self, name: &[u8]) -> io::Result<Vec<u8>> {
        match fs::read(self.path(name)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => self.0.metadata().map(|_| Vec::new()),
            other => other,
        }
    }

    fn update(&mut self, name: &[u8], new: &[u8], allow: &mut dyn FnMut(&[u8]) -> bool) -> io::Result<()> {
        let path = self.path(name);
        let lock = File::create(path.with_extension("lock"))?;
        lock.lock()?;
        if allow(&Zeroizing::new(self.read(name)?)) {
            let mut fresh = File::create(path.with_extension("new"))?;
            fresh.write_all(new)?;
            fresh.sync_all()?;
            fs::rename(path.with_extension("new"), path)?;
            File::open(&self.0)?.sync_all()?;
        }
        Ok(())
    }

    fn turn(&mut self, name: Option<&[u8]>) {
        self.1 = name.and_then(|name| {
            let (file, (to, from)) = (File::create(self.path(name).with_extension("turn")).ok()?, sync_channel(1));
            spawn(move || file.lock().map(|()| to.send(file).is_ok()));
            from.recv_timeout(Duration::from_secs(5)).ok()
        });
    }
}
