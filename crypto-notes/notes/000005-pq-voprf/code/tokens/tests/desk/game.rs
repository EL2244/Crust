//! The games of lean/Sylvanite/Spec/Tokens/Desk{,Swap}.lean, with the OPRF replaced by its simulation: a request depends
//! on key, tag and the number of inputs only. Runs are deterministic, so an adversary wins if its views differ.
//! Real puts desk.rs, through client.rs, behind the trait Face, and ideal.rs does the same for the ideal client.

use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};
use crate::client::{self, Obj, Side};
use std::collections::{BTreeMap, BTreeSet};
use sylvanite_core::error::ApiError;
use sylvanite_core::scheme::Scheme;
use sylvanite_tokens::auth::{Offer, read_credential, write_offer};
use sylvanite_tokens::directory::{Directory, Entry};
use sylvanite_tokens::json::write_directory;
use sylvanite_tokens::kind::kind;
use sylvanite_tokens::message::{Challenge, challenge_digest};
use sylvanite_tokens::mirror;
use sylvanite_tokens::sha256::sha256;

pub const H: u64 = 3600;
pub const P: u64 = 86400;
pub const W: u64 = 7 * P;
pub const T0: u64 = 20000 * P;
/// The largest lead of a clock.
pub const D: u64 = 3000;
pub const SHOW: u8 = 0;
pub const REFILL: u8 = 1;
pub const FORGET: u8 = 3;

pub struct Sim;
pub type St = (Vec<u8>, Vec<Vec<u8>>);
pub fn public(kref: &[u8]) -> Vec<u8> { [kref, &[1; DIGEST_BYTES]].concat() }
pub fn request(k: &[u8], info: &[u8], n: usize) -> Vec<u8> { [k, info, &vec![98; n]].concat() }
impl Scheme for Sim {
    type Key = Vec<u8>;
    type State = St;
    type Secret = ();
    type Eval = ();
    fn validate(_: u8, pk: &[u8], r: &[u8]) -> Result<Vec<u8>, ApiError> {
        if pk == public(r) { Ok(r.to_vec()) } else { Err(ApiError::InvalidKey) }
    }
    fn shorten(_: u8, pk: &[u8]) -> Result<Vec<u8>, ApiError> { Ok(pk[..pk.len() - DIGEST_BYTES].to_vec()) }
    fn from_short(_: u8, s: &[u8], r: &[u8]) -> Result<Vec<u8>, ApiError> {
        if s == r { Ok(r.to_vec()) } else { Err(ApiError::InvalidKey) }
    }
    fn blind_coins(_: &Vec<u8>) -> usize { DIGEST_BYTES }
    fn blind(k: &Vec<u8>, xs: Vec<Vec<u8>>, info: &[u8], _: &[u8]) -> Result<(Vec<u8>, St), ApiError> {
        Ok((request(k, info, xs.len()), (info.to_vec(), xs)))
    }
    fn finalize(_: &Vec<u8>, s: &mut St, r: &[u8]) -> Result<Vec<[u8; DIGEST_BYTES]>, ApiError> {
        if r.first() == Some(&1) { Ok(vec![[7; DIGEST_BYTES]; s.1.len()]) } else { Err(ApiError::Verify) }
    }
    fn generate_coins(_: u8) -> usize { unreachable!() }
    fn generate(_: u8, _: &[u8]) -> Result<((), Vec<u8>), ApiError> { unreachable!() }
    fn load(_: u8, _: &[u8]) -> Result<(), ApiError> { unreachable!() }
    fn secret_ref(_: &()) -> Vec<u8> { unreachable!() }
    fn secret_bytes(_: &()) -> Vec<u8> { unreachable!() }
    fn evaluation_key(_: &()) -> Vec<u8> { unreachable!() }
    fn blind_evaluate(_: &(), _: &[u8], _: &[u8]) -> Result<Vec<u8>, ApiError> { unreachable!() }
    fn evaluator(_: u8, _: &[u8]) -> Result<(), ApiError> { unreachable!() }
    fn eval_ref(_: &()) -> Vec<u8> { unreachable!() }
    fn evaluate(_: &(), _: &[u8], _: &[u8]) -> Result<[u8; DIGEST_BYTES], ApiError> { unreachable!() }
    fn verify(_: &(), _: &[u8], _: &[u8], _: &[u8]) -> bool { unreachable!() }
}

/// The cells are the first sites. All else is the default of the client.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Setup { pub ty: u16, pub sealed: bool, pub batch: usize, pub cells: usize }
pub fn site(i: usize) -> String { format!("s{i}.example") }
pub fn extensions(ty: u16) -> Vec<u8> { if kind(ty).unwrap().tagged { vec![0, 0] } else { vec![] } }
fn challenge(ty: u16, info: &str) -> Challenge {
    Challenge { kind: ty, issuer: b"i.example".to_vec(), context: vec![], origin_info: info.into() }
}
pub fn field(ty: u16, info: &str) -> Vec<u8> {
    write_offer(&Offer { challenge: challenge(ty, info), token_key: None, max_age: None, extensions: vec![] })
}
pub fn digest(ty: u16, cell: usize) -> [u8; 32] { challenge_digest(&challenge(ty, &site(cell))) }
pub fn entry(ty: u16, id: u32, a: u64, b: u64) -> Entry {
    let n = kind(ty).map_or(REF_LEN, |k| k.key_len);
    let mut key = vec![0u8; n];
    (key[0], key[5]) = ((ty % 16) as u8, (ty >> 4) as u8);
    key[1..5].copy_from_slice(&id.to_be_bytes());
    if n > REF_LEN {
        key[REF_LEN + 1..REF_LEN + 5].copy_from_slice(&id.to_be_bytes());
        key[54] = ty as u8;
    }
    Entry { kind: ty, key, not_before: a, not_after: b }
}
pub fn dir(uri: &str, keys: &[Entry]) -> Directory {
    let mut keys = keys.to_vec();
    keys.sort_by(|a, b| b.not_before.cmp(&a.not_before));
    Directory { uri: uri.into(), keys }
}
pub fn tag(b: &[u8]) -> String { sha256(b)[..4].iter().map(|x| format!("{x:02x}")).collect() }
pub fn era(t: u64) -> u64 { t.saturating_sub(300) / P }

/// A step of an object, as desk::Io.
#[allow(dead_code)]
pub enum Step {
    Read(Vec<u8>, u64), Swap(Vec<u8>, u64, Vec<u8>, Vec<u8>), Put(Vec<u8>, u64, Vec<u8>), File,
    Get(Vec<u8>, usize, u64), Post(Vec<u8>, u8, Vec<u8>, usize, u64), Header(Vec<u8>), Count(usize), Fail(String),
}
#[derive(Clone, Debug)]
#[allow(dead_code)]
pub enum Ev { Bytes(Vec<u8>), Flag(bool), Reply(u16, Vec<u8>, Vec<u8>), Store, Network }
#[derive(Clone, Debug)]
pub struct Reply { pub ev: Ev, pub fault: Option<bool>, pub broken: Option<usize>, pub jitter: u64 }

#[derive(Clone, Debug, PartialEq)]
pub enum Out {
    Read(u8), Swap(u8), Put(u8), File, Get(Vec<u8>, usize, u64), Post(Vec<u8>, u8, String, usize, u64),
    /// Digest, key id, extensions, and whether the nonce is new.
    Header(String, String, Vec<u8>, bool), Count(usize), Fail(String),
}
impl Out {
    pub fn ends(&self) -> bool { matches!(self, Out::Header(..) | Out::Count(_) | Out::Fail(_)) }
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Mem { pub lead: u64, pub tried: [bool; 16], pub kept: bool, pub purse: [[usize; 16]; 2], pub lease: u64 }

/// The versions that the honest party has taken, by the rules of mirror.rs.
pub struct Lists { m: mirror::Mirror, pub served: Vec<(u64, Directory)> }
impl Lists {
    pub fn new(d: Directory) -> Lists { Lists { m: mirror::first(d.clone(), T0 - P, W).ok().unwrap(), served: vec![(T0 - P, d)] } }
    pub fn publish(&mut self, d: Directory, now: u64) -> bool {
        let Ok(m) = mirror::next(&self.m, d.clone(), now, W) else { return false };
        self.served.push((now, d));
        self.m = m;
        true
    }
    /// The version in service at that time.
    pub fn at(&self, t: u64) -> Vec<u8> { write_directory(&self.served.iter().rev().find(|x| x.0 <= t).unwrap_or(&self.served[0]).1) }
    pub fn file(&self, date: u64) -> Vec<u8> { [&date.to_be_bytes()[..], &self.at(date)].concat() }
}

pub trait Face {
    fn setup(&mut self, n: usize, s: Setup, lead: u64) -> bool;
    fn make(&mut self, n: usize, h: usize, op: u8, site: &str) -> bool;
    fn start(&mut self, h: usize, field: &[u8], jitter: u64) -> Option<Out>;
    fn go(&mut self, h: usize, x: &Reply) -> Option<Out>;
    fn tick(&mut self, t: u64);
    fn look(&self, n: usize) -> Option<(Setup, Mem)>;
    fn issued(&self) -> BTreeMap<u64, Vec<u8>>;
}

pub type Store = BTreeMap<Vec<u8>, Vec<u8>>;
struct User { s: Setup, lead: u64, store: Store, key: Option<Vec<u8>>, side: Side, coins: u64 }
struct Tab { owner: usize, op: u8, o: Obj, todo: Option<Step> }
#[derive(Default)]
pub struct Real {
    users: BTreeMap<usize, User>, tabs: BTreeMap<usize, Tab>, now: u64, issued: BTreeMap<u64, Vec<u8>>, newest: Option<Vec<u8>>,
    shown: BTreeSet<[u8; 32]>,
}

impl Real {
    fn enter(&mut self, h: usize, step: Step, now: u64) -> Option<Out> {
        let t = self.tabs.get_mut(&h).unwrap();
        if let Some((period, key)) = client::selected(&mut t.o) {
            self.issued.insert(period + 1, key.clone());
            self.newest = Some(key);
        }
        let out = match &step {
            Step::Read(r, _) => Out::Read(r[0]),
            Step::Swap(r, ..) => Out::Swap(r[0]),
            Step::Put(r, ..) => Out::Put(r[0]),
            Step::File => Out::File,
            Step::Get(u, n, last) => Out::Get(u.clone(), *n, last.saturating_sub(now)),
            Step::Post(u, f, b, n, last) => Out::Post(u.clone(), *f, tag(b), *n, last.saturating_sub(now)),
            Step::Header(h) => {
                let c = read_credential(h).ok().unwrap();
                Out::Header(tag(&c.token.digest), tag(&c.token.key_id), c.extensions, self.shown.insert(c.token.nonce))
            }
            Step::Count(n) => Out::Count(*n),
            Step::Fail(e) => Out::Fail(e.clone()),
        };
        t.todo = (!out.ends()).then_some(step);
        Some(out)
    }
}

fn coins(n: usize, x: &Reply, count: &mut u64) -> impl FnMut(usize, bool) -> Option<Vec<u8>> {
    let mut round = 0;
    move |len, draws| {
        round += 1;
        if draws && x.broken == Some(round - 1) { return None }
        let mut out = vec![0; len];
        for c in out.chunks_mut(32) {
            *count += 1;
            c.copy_from_slice(&sha256(&[count.to_be_bytes(), n.to_be_bytes()].concat())[..c.len()]);
        }
        Some(out)
    }
}

impl Face for Real {
    fn setup(&mut self, n: usize, s: Setup, lead: u64) -> bool {
        let ok = !self.users.contains_key(&n) && lead <= D && client::make(&mut Side::default(), s, [1; 32], SHOW, "", 0).is_some();
        if ok { self.users.insert(n, User { s, lead, store: Store::new(), key: None, side: Side::default(), coins: 0 }); }
        ok
    }
    fn make(&mut self, n: usize, h: usize, op: u8, site: &str) -> bool {
        let Some(u) = self.users.get_mut(&n).filter(|_| !self.tabs.contains_key(&h)) else { return false };
        let Some(o) = client::make(&mut u.side, u.s, [n as u8 + 1; 32], op, site, h) else { return false };
        self.tabs.insert(h, Tab { owner: n, op, o, todo: None });
        true
    }
    fn start(&mut self, h: usize, field: &[u8], jitter: u64) -> Option<Out> {
        let t = self.tabs.get_mut(&h).filter(|t| t.todo.is_none() || t.op == SHOW)?;
        let u = self.users.get_mut(&t.owner)?;
        let now = self.now + u.lead + jitter;
        let step = client::start(&mut u.side, &mut t.o, field, now);
        self.enter(h, step, now)
    }
    fn go(&mut self, h: usize, x: &Reply) -> Option<Out> {
        let t = self.tabs.get_mut(&h)?;
        let u = self.users.get_mut(&t.owner)?;
        let now = self.now + u.lead + x.jitter;
        let mut write = |r: Vec<u8>, old: Option<Vec<u8>>, new| {
            let hit = old.is_none_or(|old| u.store.get(&r).unwrap_or(&vec![]) == &old);
            if hit && x.fault != Some(false) {
                if r[0] == 1 { u.key = client::keeping(&t.o) }
                u.store.insert(r, new);
            }
            if x.fault.is_some() { Ev::Store } else { Ev::Flag(hit) }
        };
        let ev = match t.todo.take()? {
            Step::Read(_, last) | Step::Swap(_, last, ..) | Step::Put(_, last, _) if last < now => Ev::Store,
            Step::Swap(r, _, old, new) => write(r, Some(old), new),
            Step::Put(r, _, new) => write(r, None, new),
            Step::Read(..) if x.fault.is_some() => Ev::Store,
            Step::Read(r, _) => Ev::Bytes(u.store.get(&r).cloned().unwrap_or_default()),
            _ => x.ev.clone(),
        };
        let step = client::go(&mut u.side, &mut t.o, ev, now, &mut coins(t.owner, x, &mut u.coins));
        self.enter(h, step, now)
    }
    fn tick(&mut self, t: u64) { self.now = self.now.max(t) }
    fn look(&self, n: usize) -> Option<(Setup, Mem)> {
        let u = self.users.get(&n)?;
        let m = client::mem(u.s, &u.store, self.now, u.lead);
        Some((u.s, Mem { lead: u.lead, kept: u.key.is_some() && u.key == self.newest, ..m }))
    }
    fn issued(&self) -> BTreeMap<u64, Vec<u8>> { self.issued.clone() }
}

pub fn turn(t: u64) -> bool { t % P < 300 || P <= t % P + D + 300 }
pub fn gate(t: u64) -> bool { [3600, P - 7200].iter().any(|&b| t % P < b && b <= t % P + D + 300) }

#[derive(Clone)]
struct Name { now: usize, rest: usize, veiled: bool, left: usize, blurred: bool, age: [u64; 2] }

/// No limit on the visits under an exchanged name.
pub const ALL: usize = usize::MAX;
/// The challenger of the exchange.
pub struct Veil<F> { b: bool, pub f: F, pub time: u64, names: Vec<Name>, tabs: BTreeMap<usize, (usize, u64, u8)> }

impl<F: Face> Veil<F> {
    pub fn new(b: bool, f: F, n: usize) -> Self {
        let names = (0..n).map(|n| Name { now: n, rest: n, veiled: false, left: ALL, blurred: false, age: [0; 2] }).collect();
        Veil { b, f, time: 0, names, tabs: BTreeMap::new() }
    }
    fn live(&self, h: usize) -> Option<(usize, u8)> {
        self.tabs.get(&h).filter(|x| self.names[x.0].age[(x.2 == REFILL) as usize] == x.1).map(|x| (x.0, x.2))
    }
    pub fn visits(&mut self, n: usize, k: usize, q: usize) -> bool {
        let (x, y) = (self.names[n].clone(), self.names[k].clone());
        let now = |i| self.f.look(i).map(|c| (c.0, c.1.purse[0].map(|x| x.min(q))));
        let ok = n != k && !turn(self.time) && q <= x.left && q <= y.left && now(x.now).is_some() && now(x.now) == now(y.now);
        for (i, x, y) in [(n, &x, &y), (k, &y, &x)].into_iter().filter(|_| ok) {
            self.names[i] = Name { now: if self.b { y.now } else { x.now }, veiled: true, left: q, age: [x.age[0] + 1, x.age[1]], ..x.clone() };
        }
        ok
    }
    pub fn rest(&mut self, n: usize, k: usize) -> bool {
        let (x, y) = (self.names[n].clone(), self.names[k].clone());
        let (Some(a), Some(c)) = (self.f.look(x.rest), self.f.look(y.rest)) else { return false };
        let rest = |c: &(Setup, Mem)| (c.0, c.1.tried, c.1.kept, c.1.lease, c.1.purse[1]);
        let ok = n != k && !turn(self.time) && rest(&a) == rest(&c);
        let blurred = x.blurred || y.blurred || a.1.lead != c.1.lead;
        for (i, x, y) in [(n, &x, &y), (k, &y, &x)].into_iter().filter(|_| ok) {
            self.names[i] = Name { rest: if self.b { y.rest } else { x.rest }, veiled: true, blurred, age: x.age.map(|a| a + 1), ..x.clone() };
        }
        ok
    }
}

impl<F: Face> Face for Veil<F> {
    fn setup(&mut self, n: usize, s: Setup, lead: u64) -> bool { self.f.setup(self.names[n].rest, s, lead) }
    fn make(&mut self, n: usize, h: usize, op: u8, site: &str) -> bool {
        let x = self.names[n].clone();
        if x.veiled && (op == FORGET || op == SHOW && x.left == 0) || !self.f.make(if op == SHOW { x.now } else { x.rest }, h, op, site) {
            return false;
        }
        if op == SHOW && x.left != ALL { self.names[n].left -= 1 }
        self.tabs.insert(h, (n, x.age[(op == REFILL) as usize], op));
        true
    }
    fn start(&mut self, h: usize, field: &[u8], jitter: u64) -> Option<Out> {
        let (n, op) = self.live(h)?;
        let x = &self.names[n];
        if op == SHOW && (x.veiled || x.blurred) && turn(self.time) || op == REFILL && x.blurred && gate(self.time) { return None }
        self.f.start(h, field, jitter)
    }
    fn go(&mut self, h: usize, x: &Reply) -> Option<Out> { self.live(h).and_then(|_| self.f.go(h, x)) }
    fn tick(&mut self, t: u64) {
        let t = t.max(self.time);
        for y in self.names.iter_mut().filter(|y| y.veiled && era(t) != era(self.time)) {
            (y.now, y.veiled, y.left, y.age[0]) = (y.rest, false, ALL, y.age[0] + 1);
        }
        self.time = t;
        self.f.tick(t)
    }
    fn look(&self, n: usize) -> Option<(Setup, Mem)> {
        let x = &self.names[n];
        if x.veiled || x.blurred { None } else { self.f.look(x.rest) }
    }
    fn issued(&self) -> BTreeMap<u64, Vec<u8>> { self.f.issued() }
}
