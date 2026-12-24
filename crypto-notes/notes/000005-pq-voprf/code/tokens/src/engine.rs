//! The client object: the machine with the calls of the MAC and the OPRF. The caller performs an action itself if
//! `coins` gives None for it; otherwise it draws that many random bytes and calls `inner`.

use crate::accept::{config_ok, Config};
use crate::error::Error;
use crate::kind::kind;
use crate::mac;
use crate::machine::{self, Action, At, Event, Memory};
use alloc::vec::Vec;
use sylvanite_core::erase;
use sylvanite_core::error::ApiError;
use sylvanite_core::scheme::Scheme;

/// The key held for Blind, and the sessions of this operation; those before `next` are finalized.
pub struct Engine<K, St> {
    pub code: u8,
    pub secret: [u8; 32],
    pub key: Option<K>,
    pub states: Vec<St>,
    pub next: usize,
    /// Whether this operation has asked for its nonces.
    pub drawn: bool,
    /// The last error of the OPRF. The machine sees only that a call failed.
    pub error: ApiError,
}

fn failed<K, St>(e: &mut Engine<K, St>, x: ApiError) -> Event {
    e.error = x;
    Event::Failed(Error::Oprf(0))
}

fn clear<K, St>(e: &mut Engine<K, St>) {
    e.states = Vec::new();
    e.next = 0;
}

fn validate<S: Scheme>(e: &mut Engine<S::Key, S::State>, key_ref: &[u8], pk: &[u8]) -> Event {
    match S::validate(e.code, pk, key_ref) {
        Err(x) => failed(e, x),
        Ok(k) => {
            e.key = Some(k);
            match S::shorten(e.code, pk) {
                Ok(short) => Event::Bytes(short),
                Err(x) => failed(e, x),
            }
        }
    }
}

fn load<S: Scheme>(e: &mut Engine<S::Key, S::State>, key_ref: &[u8], short: &[u8]) -> Event {
    match S::from_short(e.code, short, key_ref) {
        Err(x) => failed(e, x),
        Ok(k) => {
            e.key = Some(k);
            Event::Flag(true)
        }
    }
}

fn blind<S: Scheme>(e: &mut Engine<S::Key, S::State>, inputs: Vec<Vec<u8>>, info: &[u8], coins: &[u8]) -> Event {
    let r = match &e.key {
        Some(k) => S::blind(k, inputs, info, coins),
        None => Err(ApiError::InvalidKey),
    };
    match r {
        Ok((request, state)) => {
            e.states.push(state);
            Event::Bytes(request)
        }
        Err(x) => failed(e, x),
    }
}

fn finalize<S: Scheme>(e: &mut Engine<S::Key, S::State>, response: &[u8]) -> Event {
    if e.next >= e.states.len() {
        return failed(e, ApiError::Verify);
    }
    let i = e.next;
    e.next = i + 1;
    let r = match &e.key {
        Some(k) => S::finalize(k, &mut e.states[i], response),
        None => Err(ApiError::Verify),
    };
    match r {
        Ok(outputs) => Event::Outputs(outputs),
        Err(x) => failed(e, x),
    }
}

/// The result of an action for which `coins` gives a number.
pub fn perform<S: Scheme>(e: &mut Engine<S::Key, S::State>, a: Action, coins: Vec<u8>) -> Event {
    match a {
        Action::Random(_) => Event::Bytes(coins),
        Action::Seal(m) => Event::Bytes(mac::mac(&e.secret, &m).to_vec()),
        Action::Check(m, tag) => Event::Flag(mac::check(&e.secret, &m, &tag)),
        Action::Validate(key_ref, pk) => validate::<S>(e, &key_ref, &pk),
        Action::Load(key_ref, short) => load::<S>(e, &key_ref, &short),
        Action::Blind(inputs, info) => {
            let mut coins = coins;
            let ev = blind::<S>(e, inputs, &info, &coins);
            erase::bytes(&mut coins);
            ev
        }
        Action::Finalize(response) => finalize::<S>(e, &response),
        _ => Event::Failed(Error::Malformed),
    }
}

pub struct Client<K, St> {
    pub config: Config,
    pub memory: Memory,
    pub at: At,
    /// The clock at the start of the operation.
    pub began: u64,
    pub engine: Engine<K, St>,
}

/// `secret` is the MAC key for stored records. `config.kind` is taken from the table again.
pub fn new<S: Scheme>(mut config: Config, secret: [u8; 32]) -> Result<Client<S::Key, S::State>, Error> {
    let code = config.kind.value as u8;
    let Some(k) = kind(config.kind.value) else { return Err(Error::Unsupported) };
    config.kind = k;
    if !config_ok(&config) {
        return Err(Error::Malformed);
    }
    let engine = Engine { code, secret, key: None, states: Vec::new(), next: 0, drawn: false, error: ApiError::Fault };
    Ok(Client { config, memory: machine::memory(), at: At::Idle, began: 0, engine })
}

fn enter<K, St>(c: &mut Client<K, St>, at: At, a: Action) -> Action {
    c.at = at;
    let done = match &a {
        Action::Header(_) => true,
        Action::Count(_) => true,
        Action::Fail(_) => true,
        _ => false,
    };
    if done {
        clear(&mut c.engine);
    }
    a
}

/// Starts an operation, and gives up any other.
pub fn begin<K, St>(c: &mut Client<K, St>, op: u8, field: &[u8], origin: &[u8], now: u64) -> Action {
    clear(&mut c.engine);
    c.began = now;
    c.engine.drawn = false;
    let (at, a) = machine::start(&c.config, &mut c.memory, op, field, origin, now);
    enter(c, at, a)
}

fn step<K, St>(c: &mut Client<K, St>, ev: Event) -> Action {
    let at = core::mem::replace(&mut c.at, At::Idle);
    let (at, a) = machine::step(&c.config, &mut c.memory, at, ev);
    enter(c, at, a)
}

/// The longest time, in seconds, from the start of an operation to a request or to the raising of the failure count.
pub const PATIENCE: u64 = 3000;

fn stale(began: u64, now: u64) -> bool {
    if began < now { now - began > PATIENCE } else { began - now > PATIENCE }
}

fn timed(a: &Action, drawn: bool) -> bool {
    match a {
        Action::Swap(r, _, _) => *r == machine::FAILURES && !drawn,
        Action::Post(_, _, _, _) => true,
        _ => false,
    }
}

/// The caller must change the failure count within so many seconds of the clock that it last passed in, or fail.
pub const SLACK: u64 = 300;

/// Goes on with the result of an action that the caller has performed. An operation that has stalled sends nothing
/// and does not raise the failure count, since its directory and times are old: it is given up instead.
pub fn resume<K, St>(c: &mut Client<K, St>, ev: Event, now: u64) -> Action {
    let a = step(c, ev);
    if stale(c.began, now) && timed(&a, c.engine.drawn) { enter(c, At::Idle, Action::Fail(Error::Network)) } else { a }
}

/// The random bytes that `inner` needs for the action; None if the action is the caller's.
pub fn coins<S: Scheme>(c: &Client<S::Key, S::State>, a: &Action) -> Option<usize> {
    match a {
        Action::Random(n) => Some(*n),
        Action::Blind(_, _) => match &c.engine.key {
            Some(k) => Some(S::blind_coins(k)),
            None => Some(0),
        },
        Action::Seal(_) => Some(0),
        Action::Check(_, _) => Some(0),
        Action::Validate(_, _) => Some(0),
        Action::Load(_, _) => Some(0),
        Action::Finalize(_) => Some(0),
        _ => None,
    }
}

/// Performs the action and goes on. None means that the generator failed.
pub fn inner<S: Scheme>(c: &mut Client<S::Key, S::State>, a: Action, coins: Option<Vec<u8>>, now: u64) -> Action {
    if let Action::Random(_) = &a {
        c.engine.drawn = true;
    }
    let ev = match coins {
        Some(x) => perform::<S>(&mut c.engine, a, x),
        None => failed(&mut c.engine, ApiError::Rng),
    };
    resume(c, ev, now)
}
