//! The web server's side. sylvanite-pw decides enrolment, check, change and renewal (a move to the current key and costs);
//! import and reset are added here.

use super::keys::{apart, key_of};
use super::limit::Slots;
use super::{Error, Failures, Key, Local, Result, Rng, Route, Secret, Store, Stretch, guarded, legacy, run, small};
use crate::scheme::State;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, RwLock};
use crate::Coins;
use sylvanite_pw::porter::{self, Errand, Next, Visit};
use sylvanite_pw::{fail, gate::find, harden::Web, hashing::frame, host::Host, ready::ready, vault};
use zeroize::Zeroizing;
use sylvanite_core::params::DIGEST_BYTES;

/// A web server with its records. Share one value among threads.
pub struct Door<S> {
    web: RwLock<Arc<Web<Key>>>,
    failures: Failures,
    slots: Slots,
    imports: Option<Stretch>,
    records: S,
    retired: AtomicU64,
}

/// What the store held when a call began, and what goes in front of the record that the call writes.
#[derive(Default)]
struct Note {
    seen: Option<Vec<u8>>,
    prefix: Vec<u8>,
    /// The name and password to enrol once the check of an imported record has passed.
    then: Option<(Vec<u8>, Vec<u8>)>,
}

/// A call that waits for the service.
pub struct Call(Box<Errand<State>>, Note);

/// A record that is still to be written. It holds the password, and the data key if that stays.
pub struct Renewal(Option<Box<porter::Renewal>>, Note);

pub enum Step {
    /// Send the message to the service and pass its answer to `resume`.
    Send(Route, Vec<u8>, Call),
    /// The password was right, and its record is under an old key or old costs. `renew` moves it; if that fails,
    /// the next check leaves a move again.
    Passed(Secret, Renewal),
    /// A change, or the first check of an imported record, goes on with `renew`. Until that ends in `Done`, the new
    /// password does not open, unless the store failed after writing.
    Changing(Renewal),
    /// The data key.
    Done(Secret),
}

/// A step as it leaves the guard. The unused bytes of a `Step` would hold what was on the erased stack.
struct Parts(Vec<u8>, Option<Box<Errand<State>>>, Option<Secret>, Option<Box<porter::Renewal>>);

impl Parts {
    fn step(self, route: Route, note: Note) -> Step {
        match self {
            Parts(m, Some(job), ..) => Step::Send(route, m, Call(job, note)),
            Parts(_, None, None, n) => Step::Changing(Renewal(n, note)),
            Parts(_, None, Some(k), None) => Step::Done(k),
            Parts(_, None, Some(k), n) => Step::Passed(k, Renewal(n, note)),
        }
    }
}

/// The record that was read for a first step, which writes none.
struct Seen<'a>(Option<&'a [u8]>);

impl porter::Records for Seen<'_> {
    fn get(&mut self, _: &[u8]) -> std::result::Result<Option<Vec<u8>>, fail::Error> {
        Ok(self.0.map(<[u8]>::to_vec))
    }

    fn swap(&mut self, _: &[u8], _: &Option<Vec<u8>>, _: &[u8]) -> std::result::Result<(), fail::Error> {
        Err(fail::Error::Host)
    }
}

/// The store, without the settings in front of imported records.
struct Shelf<'a>(&'a dyn Store, &'a Note, &'a RwLock<Arc<Web<Key>>>);

impl porter::Records for Shelf<'_> {
    fn get(&mut self, account: &[u8]) -> std::result::Result<Option<Vec<u8>>, fail::Error> {
        let stored = self.0.get(account).map_err(|_| fail::Error::Host)?;
        Ok(stored.map(|s| legacy::split(&s).1.to_vec()))
    }

    /// `seen` is the old record with its settings, or the one that an enrolment replaces. Nothing is written under a key that has left the list.
    fn swap(&mut self, account: &[u8], _: &Option<Vec<u8>>, new: &[u8]) -> std::result::Result<(), fail::Error> {
        let (web, new) = (self.2.read().expect("lock"), [&self.1.prefix, new].concat());
        key_of(&new).ok().and_then(|k| find(&web.keys, &k)).ok_or(fail::Error::Host)?;
        self.0.swap(account, self.1.seen.as_deref(), Some(&new)).map_err(|e| match e {
            Error::Conflict => fail::Error::Conflict,
            _ => fail::Error::Host,
        })
    }
}

struct Hidden<'a>(&'a dyn Store);

impl vault::Cell for Hidden<'_> {
    fn read(&mut self) -> std::result::Result<Option<Vec<u8>>, fail::Error> {
        self.0.get(b"").map_err(|_| fail::Error::Host)
    }

    fn write(&mut self, new: Option<Vec<u8>>) -> std::result::Result<(), fail::Error> {
        self.0.swap(b"", None, new.as_deref()).map_err(|_| fail::Error::Host)
    }
}

/// The length of the answer that a call waits for.
fn expected(job: &Errand<State>) -> usize {
    let (Errand::Check { p, .. } | Errand::Set { p, .. }) = job;
    p.states.iter().flatten().map(|s| s.len).sum()
}

/// What an imported record has in place of a password. It takes the decoy secret to enrol it at the web server.
fn stand_in(w: &Web<Key>, account: &[u8], settings: &[u8], hash: &[u8]) -> Vec<u8> {
    frame(b"imported").put(&w.decoy).put(account).put(settings).put(hash).hash(DIGEST_BYTES)
}

fn web(tenant: &[u8], keys: Vec<Key>, stretch: Stretch, decoy: &[u8]) -> Result<Arc<Web<Key>>> {
    if keys.is_empty() {
        return Err(Error::UnknownKey);
    }
    apart(keys.iter().map(Key::key_ref))?;
    let keys = keys.into_iter().map(Key::named).collect();
    Ok(Arc::new(Web { tenant: tenant.to_vec(), keys, stretch: stretch.0, decoy: guarded(|| decoy.to_vec()) }))
}

/// Makes the secret of `local`, once, before the first `Door::open`. Fails with `Conflict` if there is one.
pub fn init(local: &dyn Store, rng: &mut impl Coins) -> Result<()> {
    if local.get(b"")?.map(Zeroizing::new).is_some() {
        return Err(Error::Conflict);
    }
    run(Some(rng), &[], |h| porter::local(h, &mut Hidden(local)).map(|d| drop(Zeroizing::new(d))))
}

/// A limit that the service did not name is the web server's.
fn own(e: Error) -> Error {
    if let Error::Limited(s) = e { Error::Halted(s) } else { e }
}

impl<S: Store> Door<S> {
    /// `keys` are the service's live keys, the current one first. `local` keeps the secret behind the handles of unknown
    /// names and behind imported records: keep it apart from the records and as long as them, and give it to every web
    /// server that shares them. Fails with `Storage` before `init`. After its loss imported records need `reset`, and
    /// under another `tenant` all records do; both show as `Denied` only.
    pub fn open(
        tenant: &[u8],
        keys: Vec<Key>,
        stretch: Stretch,
        records: S,
        local: &dyn Store,
        failures: Failures,
    ) -> Result<Self> {
        local.get(b"").ok().flatten().map(Zeroizing::new).ok_or(Error::Storage)?;
        let decoy = run(None, &[tenant], |h| porter::local(h, &mut Hidden(local)).map(|d| Secret::copy(&d)))?;
        if decoy == Secret::default() || records.get(b"").or(Err(Error::Storage))?.map(Zeroizing::new).is_some() {
            return Err(Error::Malformed);
        }
        let web = RwLock::new(web(tenant, keys, stretch, &decoy[..])?);
        Ok(Door { web, failures, slots: Slots::default(), imports: None, records, retired: AtomicU64::new(0) })
    }

    /// At most `n` steps compute at once, each with the memory of Argon2id; the others wait. The default is one per core.
    pub fn with_slots(self, n: usize) -> Self {
        Door { slots: Slots::new(n), ..self }
    }

    /// Opens imported records whose old hashes cost no more than this. Every other check then computes such a hash
    /// too, so that time does not show which accounts are imported at these costs. Without this, or beyond these
    /// costs, imported records count as retired.
    pub fn with_imports(self, old: Stretch) -> Self {
        Door { imports: Some(old), ..self }
    }

    /// New keys and costs for the calls that begin from now on. Store the list for the next start first. New records take the first key, so add a key last on
    /// all web servers that share records, then make it first on all at once: each moves records to its own first key and costs. Records under a key that leaves the list no longer
    /// open: count them with `key_of` first, when no call that began with that key first is left.
    pub fn set_keys(&self, keys: Vec<Key>, stretch: Stretch) -> Result<()> {
        let mut now = self.web.write().expect("lock");
        *now = web(&now.tenant, keys, stretch, &now.decoy)?;
        Ok(())
    }

    pub fn records(&self) -> &S {
        &self.records
    }

    /// Checks that met a record whose key has left the list, or an import that is no longer opened. No password passes these; the count is for the operator.
    pub fn retired(&self) -> u64 {
        self.retired.load(Ordering::Relaxed)
    }

    /// The seconds to wait if the count of refused answers has stopped all calls. For the operator's alarm: it also
    /// counts the units that running steps hold, and is None if the store fails.
    pub fn stopped(&self) -> Option<u64> {
        if let Err(Error::Limited(s)) = self.failures.unit() { Some(s) } else { None }
    }

    fn step(&self, a: Next<State>, note: &Note) -> std::result::Result<Parts, fail::Error> {
        match a {
            Next::Send(m, job) => Ok(Parts(m, Some(Box::new(job)), None, None)),
            Next::Passed(_) | Next::Done(Ok(_)) if note.then.is_some() => Ok(Parts(Vec::new(), None, None, None)),
            Next::Passed(n) => Ok(Parts(Vec::new(), None, n.handle.is_some().then(|| Secret::copy(&n.secret)), Some(Box::new(n)))),
            Next::Done(r) => r.map(|k| Parts(Vec::new(), None, Some(Secret::copy(&k)), None)),
            Next::Retired => {
                self.retired.fetch_add(1, Ordering::Relaxed);
                Err(fail::Error::Denied)
            }
        }
    }

    fn read(&self, account: &[u8]) -> Result<Note> {
        small(account)?;
        if account.is_empty() {
            return Err(Error::Malformed);
        }
        Ok(Note { seen: self.records.get(account).map_err(|_| Error::Storage)?, ..Note::default() })
    }

    /// `record` is what the machine finds under the name.
    fn begin(
        &self,
        rng: Rng,
        note: Note,
        record: fn(&Note) -> Option<&[u8]>,
        ask: impl FnOnce(&mut Local, &Web<Key>, &Note) -> std::result::Result<Visit, fail::Error>,
    ) -> Result<Step> {
        let (_slot, w) = (self.slots.wait(), self.web.read().expect("lock").clone());
        run(Some(rng), &[], |h| {
            let ask = ask(h, &w, &note)?;
            let next = porter::begin(h, &w, &mut self.failures.now(1), &mut Seen(record(&note)), ask);
            self.step(next, &note)
        })
        .map(|p| p.step(Route::Evaluate, note))
        .map_err(own)
    }

    fn set(&self, account: &[u8], password: &[u8], note: Note, record: fn(&Note) -> Option<&[u8]>, rng: Rng) -> Result<Step> {
        self.begin(rng, note, record, |_, _, _| Ok(Visit::Enrol { account: account.to_vec(), password: password.to_vec() }))
    }

    fn test(&self, account: &[u8], password: &[u8], new: Option<&[u8]>, rng: Rng) -> Result<Step> {
        [password, new.unwrap_or_default()].iter().try_for_each(|x| small(x))?;
        let mut note = self.read(account)?;
        if note.seen.as_deref().is_some_and(legacy::is_imported) {
            note.then = Some((account.to_vec(), guarded(|| new.unwrap_or(password).to_vec())));
        }
        self.begin(rng, note, |n| Some(legacy::split(n.seen.as_deref()?).1), |h, w, note| {
            let settings = note.seen.as_deref().and_then(|s| legacy::split(s).0);
            if settings.is_some() || self.imports.is_some() {
                ready(&mut self.failures.now(1), 0)?;
                let open = settings.filter(|s| legacy::read(s, self.imports).is_ok());
                let hash = self.imports.map(|most| h.legacy(open, most, password)).transpose()?;
                if let (Some(s), Some(hash)) = (open, hash) {
                    return Ok(Visit::Check { account: account.to_vec(), password: stand_in(w, account, s, &hash) });
                } else if settings.is_some() {
                    // Without its key it is counted at the last step.
                    let live = note.seen.as_deref().and_then(|s| key_of(s).ok()).and_then(|k| find(&w.keys, &k)).is_some();
                    self.retired.fetch_add(live as u64, Ordering::Relaxed);
                    return Ok(Visit::Check { account: account.to_vec(), password: h.rand(DIGEST_BYTES)? });
                }
            }
            let (account, password) = (account.to_vec(), password.to_vec());
            Ok(match new {
                Some(new) => Visit::Change { account, password, new: new.to_vec() },
                None => Visit::Check { account, password },
            })
        })
    }

    /// Fails with `Conflict` if the account exists.
    pub fn enrol(&self, account: &[u8], password: &[u8], rng: &mut impl Coins) -> Result<Step> {
        self.set(account, password, self.read(account)?, |n| n.seen.as_deref(), rng)
    }

    /// Enrols an account from its hash `$argon2id$v=19$m=..,t=..,p=..$salt$hash`, without the password. Needs
    /// `with_imports` and costs within it, else `Malformed`. Do not use the data key of this call: the first check that passes enrols the password itself,
    /// with a new one; if the old site did not normalise, call `change(raw, normalised)` for it. Hashes with a pepper never
    /// open. Refuse `enrol` for names that are still to be imported. After trial logins destroy the old hashes, which allow
    /// a search offline.
    pub fn import(&self, account: &[u8], phc: &str, rng: &mut impl Coins) -> Result<Step> {
        let (prefix, hash) = legacy::parse(phc, self.imports)?;
        self.begin(rng, Note { prefix, ..self.read(account)? }, |n| n.seen.as_deref(), |_, w, n| {
            Ok(Visit::Enrol { account: account.to_vec(), password: stand_in(w, account, &n.prefix[2..], &hash) })
        })
    }

    /// Sets a password in place of the record, whatever it is, with a new data key. For users who proved
    /// themselves in another way, since they forgot the password or the record's key is gone. Fails with `Conflict` if
    /// the record changes meanwhile (hold the account's other calls and repeat), and with `Denied` if there is none.
    pub fn reset(&self, account: &[u8], password: &[u8], rng: &mut impl Coins) -> Result<Step> {
        let note = self.read(account)?;
        note.seen.as_ref().ok_or(Error::Denied)?;
        self.set(account, password, note, |_| None, rng)
    }

    pub fn check(&self, account: &[u8], password: &[u8], rng: &mut impl Coins) -> Result<Step> {
        self.test(account, password, None, rng)
    }

    /// Keeps the data key, unless the record is imported. After an error the new password is not set, unless the store failed after writing.
    /// `Conflict` means that another call wrote or deleted the record: check again, and treat it as a possible takeover.
    pub fn change(&self, account: &[u8], password: &[u8], new: &[u8], rng: &mut impl Coins) -> Result<Step> {
        self.test(account, password, Some(new), rng)
    }

    pub fn renew(&self, Renewal(n, mut note): Renewal, rng: &mut impl Coins) -> Result<Step> {
        let Some(n) = n else {
            let (account, password) = note.then.take().expect("one of the two");
            return self.set(&account, &Zeroizing::new(password), note, |_| None, rng);
        };
        let (_slot, w) = (self.slots.wait(), self.web.read().expect("lock").clone());
        let route = if n.handle.is_some() { Route::Move } else { Route::Evaluate };
        run(Some(rng), &[], |h| self.step(porter::renew(h, &w, &mut self.failures.now(1), *n), &note)).map(|p| p.step(route, note)).map_err(own)
    }

    /// `answer` is the service's reply, or why there is none. A reply of the wrong length counts as none. `UnknownKey` is
    /// passed on: the answer says that the service lacks the key. No verdict; treat it as `Unreachable` and drop no key on it.
    pub fn resume(&self, Call(job, note): Call, answer: Result<Vec<u8>>, rng: &mut impl Coins) -> Result<Step> {
        let (limited, unknown) = (matches!(answer, Err(Error::Limited(_))), answer == Err(Error::UnknownKey));
        let answer = match answer {
            Ok(a) if a.len() == expected(&job) => Ok(a),
            Err(Error::Limited(s)) => Err(fail::Error::Limited(s)),
            _ => Err(fail::Error::Host),
        };
        let lost = answer == Err(fail::Error::Host);
        let _slot = self.slots.wait();
        run(Some(rng), &[], |h| {
            let next = porter::resume(h, &mut self.failures.now(2), &mut Shelf(&self.records, &note, &self.web), *job, answer);
            self.step(next, &note)
        })
        .map(|p| p.step(Route::Evaluate, note))
        .map_err(|e| if unknown { Error::UnknownKey } else if lost { Error::Unreachable } else if limited { e } else { own(e) })
    }

    /// Runs a call up to its data key. `service` carries a message and returns the reply. If a move is left, pass
    /// it to `renew` and the result to `finish`.
    pub fn finish(
        &self,
        mut at: Step,
        mut service: impl FnMut(Route, &[u8]) -> Result<Vec<u8>>,
        rng: &mut impl Coins,
    ) -> Result<(Secret, Option<Renewal>)> {
        loop {
            match at {
                Step::Send(route, m, call) => at = self.resume(call, service(route, &m), rng)?,
                Step::Passed(k, n) => return Ok((k, Some(n))),
                Step::Changing(n) => at = self.renew(n, rng)?,
                Step::Done(k) => return Ok((k, None)),
            }
        }
    }
}
