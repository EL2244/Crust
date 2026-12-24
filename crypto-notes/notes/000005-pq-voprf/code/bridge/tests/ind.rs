//! The games of lean/Sylvanite/Spec/Ind/{Shipped,ShippedExchange}.lean on holder.rs, with the OPRF replaced by its
//! simulation. An adversary wins if its views with the two bits differ. IND_RUNS sets the random search.

#[path = "ind/early_count.rs"]
mod early_count;

use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};
use std::collections::{BTreeMap, BTreeSet};
use sylvanite_bridge::holder::{self, Call, Reply, Turn};
use sylvanite_core::error::{ApiError, Rand};
use sylvanite_core::scheme::Scheme;

type B = Vec<u8>;
type R<T> = Result<T, ApiError>;
/// The first byte of a key without a valid proof. Requests under it show the input.
const BAD: u8 = 0xee;

/// A request shows the first byte of the reference and the length. An output holds the first and last bytes of the
/// reference, and the input.
struct Sim;
impl Scheme for Sim {
    type Key = B;
    type State = B;
    type Secret = ();
    type Eval = ();
    fn validate(_: u8, pk: &[u8], r: &[u8]) -> R<B> { if pk == r && r[0] != BAD { Ok(r.into()) } else { Err(ApiError::InvalidKey) } }
    fn shorten(_: u8, pk: &[u8]) -> R<B> { Ok(pk.into()) }
    fn from_short(_: u8, s: &[u8], r: &[u8]) -> R<B> { if s == r { Ok(r.into()) } else { Err(ApiError::InvalidKey) } }
    fn blind_coins(_: &B) -> usize { 1 }
    fn blind(k: &B, x: Vec<B>, _: &[u8], _: &[u8]) -> R<(B, B)> {
        let shown = if k[0] == BAD { x[0].clone() } else { vec![x[0].len() as u8] };
        Ok(([&k[..1], &shown].concat(), x[0].clone()))
    }
    fn finalize(k: &B, x: &mut B, r: &[u8]) -> R<Vec<[u8; DIGEST_BYTES]>> {
        let mut y = [0; DIGEST_BYTES];
        (y[0], y[1]) = (k[0], k[DIGEST_BYTES]);
        y[2..2 + x.len()].copy_from_slice(x);
        if r == [1] { Ok(vec![y]) } else { Err(ApiError::Verify) }
    }
    fn generate_coins(_: u8) -> usize { 0 }
    fn generate(_: u8, _: &[u8]) -> R<((), B)> { Err(ApiError::KeyGen) }
    fn load(_: u8, _: &[u8]) -> R<()> { Err(ApiError::Deserialize) }
    fn secret_ref(_: &()) -> B { vec![] }
    fn secret_bytes(_: &()) -> B { vec![] }
    fn evaluation_key(_: &()) -> B { vec![] }
    fn blind_evaluate(_: &(), _: &[u8], _: &[u8]) -> R<B> { Err(ApiError::Fault) }
    fn evaluator(_: u8, _: &[u8]) -> R<()> { Err(ApiError::Deserialize) }
    fn eval_ref(_: &()) -> B { vec![] }
    fn evaluate(_: &(), _: &[u8], _: &[u8]) -> R<[u8; DIGEST_BYTES]> { Err(ApiError::Fault) }
    fn verify(_: &(), _: &[u8], _: &[u8], _: &[u8]) -> bool { false }
}
struct Coins(bool);
impl Rand for Coins {
    fn draw(&mut self, n: usize) -> Option<B> { self.0.then(|| vec![0; n]) }
}

/// Weaknesses are added around the calls of holder.rs. EarlyCount is a weakened variant, which counts at Blind, with its lock
/// for the life of an object; EarlyCountOpen is the same without the lock.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Weak { No, EarlyCount, EarlyCountOpen, LockHeld, CountShown, NoBurst, PinsKept, KeysKept, RenewsBack, CountLost, BlindWrite, FallsBack, NamesCheck, ShortUnproved, PrefixOnly }

#[derive(Clone, Copy)]
struct Config { weak: Weak, limit: u64, burst: u64, trusted: bool }
const PERIOD: u64 = 10;
const CODE: u8 = 3;

/// For each write: reported durable, took effect all the same.
#[derive(Clone, Copy, Debug)]
struct Host { read: bool, coins: bool, writes: [(bool, bool); 2] }
const FINE: Host = Host { read: true, coins: true, writes: [(true, true); 2] };

#[derive(Clone, Debug)]
enum Ask { Validate(B), Load(B), Blind(u64), Finalize(u64, B), Cancel(u64) }
#[derive(Clone, Debug)]
enum Move { Open(u64), Close(u64), On(u64, Ask, Host), Clock(u64), Stop, Collect(u64), Tell(u64, B) }
use {Ask::*, Move::*};

#[derive(Clone, Debug, PartialEq)]
enum Stage { Sent(u64), Got(B), Over }
enum Object { Real(holder::Holder<B, B>), Early(early_count::Holder<B, B>), Closed }

#[derive(Default)]
struct Client {
    obj: BTreeMap<u64, Object>, record: B, inputs: BTreeMap<u64, B>, clock: u64, job: BTreeMap<u64, Stage>,
    /// What weakened clients keep, and the failed calls of Finalize.
    kept: Vec<B>, seen: BTreeMap<u64, B>, failed: bool, errors: u64,
}

fn word(r: &[u8], i: usize) -> u64 { r.get(8 * i..8 * i + 8).map_or(0, |x| u64::from_le_bytes(x.try_into().unwrap())) }
const NAMES: [&str; 7] = ["Key", "Unknown", "Input", "Limit", "Store", "Blind", "Verify"];

/// A reply: an error, or the kind with its strings.
type Got = Result<(&'static str, B), &'static str>;

fn call_real(h: &mut holder::Holder<B, B>, read: &B, record: &mut B, c: Call, e: Host) -> (usize, Got) {
    let (mut t, mut w) = (holder::begin::<Sim, _>(h, e.read.then(|| read.clone()), c, &mut Coins(e.coins)), 0);
    let r = loop {
        match t {
            Turn::End(r) => break r,
            Turn::Save(x) => {
                if e.writes[w].0 || e.writes[w].1 { *record = x }
                t = holder::resume::<Sim>(h, e.writes[w].0);
                w += 1;
            }
        }
    };
    (w, match r {
        Reply::Key(s) => Ok(("key", s.unwrap())), Reply::Request(q) => Ok(("request", q)),
        Reply::Outputs(y) => Ok(("outputs", y[0].to_vec())), Reply::Done => Ok(("done", vec![])), Reply::Fail(e) => Err(NAMES[e as usize]),
    })
}

fn call_early(h: &mut early_count::Holder<B, B>, record: &mut B, c: early_count::Call, e: Host) -> (usize, Got) {
    use early_count::{Reply, Turn};
    let (w, r) = match early_count::begin::<Sim>(h, e.read.then(|| record.clone()), c) {
        Turn::End(r) => (0, r),
        Turn::Save(x) => {
            if e.writes[0].0 || e.writes[0].1 { *record = x }
            (1, early_count::resume::<Sim, _>(h, e.writes[0].0, &mut Coins(e.coins)))
        }
    };
    (w, match r {
        Reply::Key(s) => Ok(("key", s.unwrap())), Reply::Request(q) => Ok(("request", q)),
        Reply::Outputs(y) => Ok(("outputs", y[0].to_vec())), Reply::Done => Ok(("done", vec![])), Reply::Fail(e) => Err(NAMES[e as usize]),
    })
}

impl Client {
    fn count(&self) -> u64 { if word(&self.record, 0) / PERIOD < self.clock / PERIOD { 0 } else { word(&self.record, 1) } }
    fn open(&self, v: u64) -> bool { matches!(self.obj.get(&v), Some(Object::Real(_) | Object::Early(_))) }
    fn peek(&self) -> String {
        let job: Vec<_> = self.job.iter().map(|(c, p)| match p { Stage::Got(_) => format!("{c} got"), p => format!("{c} {p:?}") }).collect();
        let lens: Vec<_> = self.inputs.iter().map(|(c, x)| (*c, x.len())).collect();
        format!("{} {} {lens:?} {job:?} {:?}", self.clock / PERIOD, self.count(), self.obj.keys().map(|v| (*v, self.open(*v))).collect::<Vec<_>>())
    }

    fn call(&mut self, g: Config, v: u64, a: &Ask, e: Host) -> (usize, Got) {
        let input = |c: &u64| self.inputs.get(c).cloned().into_iter().collect::<Vec<B>>();
        let count = self.count();
        let h = match self.obj.get_mut(&v).unwrap() {
            Object::Early(h) => {
                let r = h.list[0].clone();
                return call_early(h, &mut self.record, match a.clone() {
                    Validate(p) => early_count::Call::Validate(p, r), Load(s) => early_count::Call::Load(s, r),
                    Blind(c) => early_count::Call::Blind(c, r, vec![], input(&c), self.clock),
                    Finalize(c, y) => early_count::Call::Finalize(c, y), Cancel(c) => early_count::Call::Cancel(c),
                }, e)
            }
            Object::Real(h) => h,
            Object::Closed => panic!(),
        };
        if g.weak == Weak::RenewsBack && self.clock / PERIOD < word(&self.record, 0) / PERIOD { self.record.clear() }
        let c = match a.clone() {
            Validate(p) if g.weak == Weak::PrefixOnly && h.key.is_none() && p[0] == h.key_ref[0] => { h.key = Some(p.clone()); return (0, Ok(("key", p))) }
            Validate(p) => Call::Validate(p),
            Load(s) => { if g.weak == Weak::PinsKept { h.trusted = self.kept.contains(&h.key_ref) } Call::Load(s) }
            Blind(c) => Call::Blind(c, vec![], input(&c), self.clock),
            Finalize(c, y) => Call::Finalize(c, y, self.clock),
            Cancel(c) => Call::Cancel(c),
        };
        let read = if g.weak == Weak::BlindWrite { self.seen[&v].clone() } else { self.record.clone() };
        let (w, mut r) = call_real(h, &read, &mut self.record, c, e);
        if w > 0 { self.seen.insert(v, self.record.clone()); }
        match (a, &mut r, g.weak) {
            (Blind(..), Ok((_, q)), Weak::CountShown) => q.push(count as u8),
            (Validate(_), Ok(_), Weak::PinsKept | Weak::KeysKept) => self.kept.push(h.key_ref.clone()),
            (Finalize(c, _), Err("Verify"), Weak::NamesCheck) if self.inputs[c][0] % 2 == 1 => r = Err("Verify slot"),
            _ => {}
        }
        (w, r)
    }

    /// What the adversary sees.
    fn step(&mut self, g: Config, m: &Move, list: &[B]) -> String {
        let done = || Some(Ok(("done", vec![])));
        let locked = matches!(g.weak, Weak::EarlyCount | Weak::LockHeld) && self.obj.keys().any(|v| self.open(*v));
        let (w, seen): (usize, Option<Got>) = match m {
            Tell(c, x) => { self.inputs.entry(*c).or_insert(x.clone()); (0, None) }
            Clock(t) => { self.clock = if g.weak == Weak::RenewsBack { *t } else { self.clock.max(*t) }; (0, done()) }
            Open(v) if !self.obj.contains_key(v) && !list.is_empty() && !locked => {
                self.obj.insert(*v, if matches!(g.weak, Weak::EarlyCount | Weak::EarlyCountOpen) {
                    Object::Early(early_count::new::<Sim>(CODE, g.limit, g.burst, PERIOD, g.trusted, list.to_vec()).unwrap())
                } else {
                    let burst = if g.weak == Weak::NoBurst { g.limit } else { g.burst };
                    let list = if g.weak == Weak::FallsBack && self.failed && list.len() > 1 { &list[1..] } else { list };
                    let mut h = holder::new::<Sim>(CODE, g.limit, burst, PERIOD, g.trusted || g.weak == Weak::ShortUnproved, list).unwrap();
                    if g.weak == Weak::KeysKept && self.kept.contains(&h.key_ref) { h.key = Some(h.key_ref.clone()) }
                    Object::Real(h)
                });
                self.seen.insert(*v, self.record.clone());
                (0, done())
            }
            Close(v) if self.open(*v) => {
                self.obj.insert(*v, Object::Closed);
                for p in self.job.values_mut() { if *p == Stage::Sent(*v) { *p = Stage::Over } }
                (0, done())
            }
            Stop => {
                self.obj.clear();
                self.job.clear();
                self.inputs.clear();
                if g.weak == Weak::CountLost { self.record.clear() }
                (0, done())
            }
            Collect(c) => match self.job.get(c).cloned() {
                Some(Stage::Got(y)) => { self.job.insert(*c, Stage::Over); (0, Some(Ok(("shown", y)))) }
                _ => (0, None),
            },
            On(v, a, e) if self.open(*v) && !matches!(a, Blind(c) if self.job.get(c).is_some_and(|p| *p != Stage::Sent(*v))) => {
                let (w, mut r) = self.call(g, *v, a, *e);
                match (a, &mut r) {
                    (Blind(c), Ok(_)) => { self.job.insert(*c, Stage::Sent(*v)); }
                    (Finalize(c, _), Ok((_, y))) => { self.job.insert(*c, Stage::Got(std::mem::take(y))); }
                    (Finalize(c, _), Err(x)) if x.starts_with("Verify") => {
                        self.job.insert(*c, Stage::Over);
                        (self.failed, self.errors) = (true, self.errors + 1);
                    }
                    (Blind(c), Err("Blind")) | (Cancel(c), Ok(_)) => { self.job.insert(*c, Stage::Over); }
                    (Blind(c), Err("Store")) if w > 0 => { self.job.insert(*c, Stage::Over); }
                    _ => {}
                }
                (w, Some(r))
            }
            _ => (0, None),
        };
        format!("{w} {:?}", seen.map(|r| r.map(|x| x.1)))
    }
}

enum Query { To(usize, Move), Hide(u64, Vec<u64>), Peek(usize), Publish(Vec<B>) }
use Query::*;

/// The object and jobs that follow the aliases; what other objects may still add to each count; the key
/// of each alias; and the jobs that it has accepted.
struct Window { v: u64, jobs: Vec<u64>, left: [u64; 2], key: [B; 2], accepted: [BTreeSet<u64>; 2] }

/// The challenger with bit b for clients 0 and 1. Returns the view, whether a window opened, and the outputs shown in it.
fn play(g: Config, b: bool, script: &[Query]) -> (Vec<String>, bool, usize) {
    let mut c: Vec<Client> = (0..2).map(|_| Client::default()).collect();
    let (mut list, mut window, mut view, mut shown) = (vec![], None::<Window>, vec![], 0);
    for q in script {
        view.push(match (q, &mut window) {
            (Publish(l), _) => { if !g.trusted || l.iter().all(|r| r[0] != BAD) { list = l.clone() } String::new() }
            (Hide(v, jobs), None) => {
                let len = |n: usize, j| c[n].inputs.get(j).map(|x: &B| x.len());
                let most = c[0].count().max(c[1].count()) + g.burst;
                if c.iter().all(|x| !x.obj.contains_key(v) && jobs.iter().all(|j| !x.job.contains_key(j))) && most < g.limit
                    && jobs.iter().all(|j| len(0, j) == len(1, j)) && c[0].clock / PERIOD == c[1].clock / PERIOD {
                    window = Some(Window { v: *v, jobs: jobs.clone(), left: [0, 1].map(|n| g.limit - g.burst - 1 - c[n].count()), key: Default::default(), accepted: Default::default() });
                    "hidden".into()
                } else { "refused".into() }
            }
            (Peek(n), None) => c[*n].peek(),
            (To(n, m), None) => c[*n].step(g, m, &list),
            (To(n, m), Some(w)) => {
                let job = match m { On(_, Blind(j) | Finalize(j, _) | Cancel(j), _) | Tell(j, _) | Collect(j) => Some(w.jobs.contains(j)), _ => None };
                match m {
                    Open(u) | Close(u) | On(u, ..) if *u == w.v => if job == Some(false) { "refused".into() } else {
                        let y = c[n ^ b as usize].step(g, m, &list);
                        if matches!(m, Open(_)) && y.contains("Ok") { w.key[*n] = list[0].clone() }
                        if let On(_, Finalize(j, _), _) = m { if y.contains("Ok") { w.accepted[*n].insert(*j); } }
                        y
                    },
                    Collect(j) if job == Some(true) && w.key[0] == w.key[1] && w.accepted.iter().all(|a| a.contains(j)) => {
                        let y = c[*n].step(g, m, &list);
                        shown += y.contains("Ok") as usize;
                        y
                    }
                    Clock(t) => {
                        if c[0].clock / PERIOD < t / PERIOD { w.left = [g.limit - g.burst - 1; 2] }
                        c[1 - n].step(g, m, &list);
                        c[*n].step(g, m, &list)
                    }
                    On(_, Finalize(..), _) if w.left[*n] == 0 => "refused".into(),
                    Stop => "refused".into(),
                    _ if job == Some(true) => "refused".into(),
                    _ => {
                        let before = c[*n].count();
                        let y = c[*n].step(g, m, &list);
                        w.left[*n] = w.left[*n].saturating_sub(c[*n].count().saturating_sub(before));
                        y
                    }
                }
            }
            _ => "refused".into(),
        });
    }
    (view, window.is_some(), shown)
}
fn wins(g: Config, script: &[Query]) -> bool {
    let (x, y) = (play(g, false, script), play(g, true, script));
    assert!(x.1, "no window");
    x.0 != y.0
}

fn key(k: u8) -> B { vec![k; REF_LEN] }
fn on(a: Ask) -> Move { On(1, a, FINE) }
fn valid(k: u8) -> Move { on(Validate(key(k))) }
/// An object in which one job fails.
fn failing() -> Vec<Move> { vec![Tell(0, vec![0]), Open(1), valid(1), on(Blind(0)), on(Finalize(0, vec![0])), Stop] }
fn times(n: u64, m: Vec<Move>) -> Vec<Move> { (0..n).flat_map(|_| m.clone()).collect() }
fn to(n: usize, ms: Vec<Move>) -> impl Iterator<Item = Query> { ms.into_iter().map(move |m| To(n, m)) }

/// Two histories, inputs of equal lengths, and a hidden object of alias 0.
fn attack(list: Vec<B>, a: Vec<Move>, b: Vec<Move>, visit: Vec<Move>) -> Vec<Query> {
    let give = |x: u8| vec![Tell(0, vec![x]), Tell(1, vec![x]), Tell(2, vec![x])];
    [Publish(list)].into_iter().chain(to(0, a)).chain(to(1, b)).chain(to(0, give(2))).chain(to(1, give(3)))
        .chain([Hide(1, vec![0, 1, 2]), To(0, Open(1))]).chain(to(0, visit)).collect()
}

fn attacks() -> Vec<(Weak, bool, Vec<Query>)> {
    let (one, two) = (|| vec![key(1)], || vec![key(1), key(2)]);
    let visit = |ms: &[Move]| [&[Open(1)], ms, &[Stop]].concat();
    let (blind, bad) = (|c| on(Blind(c)), |c| on(Finalize(c, vec![0])));
    let planted = |x| { let mut r = key(1); r[DIGEST_BYTES] = x; vec![Open(1), on(Validate(r)), blind(0), on(Finalize(0, vec![1]))] };
    let mut prefix = attack(one(), vec![], vec![], planted(7)[1..].to_vec());
    prefix.extend(to(1, planted(8)).chain([To(0, Collect(0))]));
    // The server holds named sessions of client 0 open.
    let named = |k: u64| { let mut m = vec![Open(9), On(9, Validate(key(1)), FINE)]; m.extend((5..5 + k).flat_map(|c| [Tell(c, vec![0]), On(9, Blind(c), FINE)])); m };
    let held = || attack(one(), named(1), vec![], vec![valid(1), blind(0)]);
    let mut crowded = attack(one(), vec![], vec![], vec![valid(1)]);
    for v in 7..11 { crowded.extend(to(0, vec![Tell(v, vec![0]), Open(v), On(v, Validate(key(1)), FINE), On(v, Blind(v), FINE)])) }
    crowded.push(To(0, blind(0)));
    vec![
        (Weak::EarlyCount, false, held()), (Weak::LockHeld, false, held()), (Weak::EarlyCountOpen, false, crowded),
        (Weak::CountShown, false, attack(one(), vec![], failing(), vec![valid(1), blind(0)])),
        (Weak::NoBurst, false, attack(one(), vec![], times(2, failing()), vec![valid(1), blind(0), bad(0), blind(1), bad(1), blind(2)])),
        (Weak::PinsKept, false, attack(one(), visit(&[valid(1)]), vec![], vec![on(Load(key(1)))])),
        (Weak::KeysKept, false, attack(one(), visit(&[valid(1)]), vec![], vec![blind(0)])),
        (Weak::FallsBack, false, attack(two(), vec![], failing(), vec![valid(1)])),
        (Weak::NamesCheck, false, attack(one(), vec![], vec![], vec![valid(1), blind(0), bad(0)])),
        (Weak::ShortUnproved, false, attack(vec![key(BAD)], vec![], vec![], vec![on(Load(key(BAD))), blind(0)])),
        (Weak::PrefixOnly, true, prefix),
    ]
}

#[test]
fn weakened_clients_lose_the_exchange() {
    for (weak, trusted, script) in attacks() {
        let g = Config { weak, limit: 4, burst: 1, trusted };
        assert!(wins(g, &script), "{weak:?}");
        assert!(!wins(Config { weak: Weak::No, ..g }, &script), "{weak:?} on holder.rs");
    }
}

fn after(weak: Weak, limit: u64, ms: Vec<Move>) -> Client {
    let (mut c, g) = (Client::default(), Config { weak, limit, burst: 1, trusted: false });
    for m in &ms { c.step(g, m, &[key(1)]); }
    c
}

#[test]
fn weakened_clients_pass_the_limit() {
    let errors = |weak, ms| after(weak, 1, ms).errors;
    let swings = || times(4, [vec![Clock(10)], failing(), vec![Clock(20)], failing()].concat());
    assert_eq!((errors(Weak::RenewsBack, swings()), errors(Weak::No, swings())), (8, 2));
    assert_eq!((errors(Weak::CountLost, times(5, failing())), errors(Weak::No, times(5, failing()))), (5, 1));
    let start = |v| vec![Tell(v, vec![0]), Open(v), On(v, Validate(key(1)), FINE), On(v, Blind(v), FINE)];
    let many = || (0..5).flat_map(start).chain((0..5).map(|v| On(v, Finalize(v, vec![0]), FINE))).collect::<Vec<_>>();
    assert_eq!((errors(Weak::BlindWrite, many()), errors(Weak::No, many())), (5, 1));
}

/// Sessions that get no response.
#[test]
fn dropped_sessions_do_not_count() {
    let dropped = || times(3, vec![Tell(0, vec![0]), Open(1), valid(1), on(Blind(0)), Stop]);
    assert_eq!((after(Weak::EarlyCount, 3, dropped()).count(), after(Weak::No, 3, dropped()).count()), (3, 0));
}

/// The code itself keeps the period when the host's clock goes back.
#[test]
fn the_period_does_not_fall() {
    let (mut c, g) = (Client::default(), Config { weak: Weak::No, limit: 1, burst: 1, trusted: false });
    for t in [20, 10, 20, 0, 25] { c.clock = t; for m in failing() { c.step(g, &m, &[key(1)]); } }
    assert_eq!(c.errors, 1);
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Rng { Rng(seed.wrapping_mul(0x9e3779b97f4a7c15) | 1) }
    fn below(&mut self, n: u64) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 % n }
    fn key(&mut self) -> B {
        let mut r = key([1, 1, 1, 2, 2, BAD][self.below(6) as usize]);
        if self.below(8) == 0 { r[DIGEST_BYTES] = self.below(3) as u8 }
        r
    }
    /// An input of object v, on the jobs from 'first' on.
    fn within(&mut self, v: u64, first: u64) -> Move {
        let mut fine = || self.below(6) != 0;
        let e = Host { read: fine(), coins: fine(), writes: [(fine(), fine()), (fine(), fine())] };
        let (r, c) = (self.key(), first + self.below(8));
        match self.below(16) {
            0 => Open(v), 1 if self.below(4) == 0 => Close(v),
            1 | 2 => On(v, Validate(r), e), 3 => On(v, Load(r), e),
            4..=8 => On(v, Blind(c), e), 9..=13 => On(v, Finalize(c, vec![self.below(2) as u8]), e),
            _ => On(v, Cancel(c), e),
        }
    }
    fn give(&mut self) -> Vec<Move> { (0..16).map(|c| Tell(c, (0..1 + c % 2).map(|_| self.below(256) as u8).collect())).collect() }
    /// Any input under the client's own name. The clock stays below 'time'.
    fn any(&mut self, time: u64) -> Vec<Move> {
        let v = self.below(4);
        match self.below(60) / 2 {
            0 if self.below(3) == 0 => [vec![Stop], self.give()].concat(),
            1 => vec![Clock(self.below(time))],
            2 => vec![Collect(self.below(16))],
            3 | 4 => vec![Open(v), On(v, Validate(key(1)), FINE)],
            _ => vec![self.within(v, 0)],
        }
    }
}

fn random(seed: u64, weak: Weak) -> (bool, bool, usize) {
    let mut z = Rng::new(seed);
    let limit = 3 + z.below(5);
    let g = Config { weak, limit, burst: 1 + z.below(limit / 2), trusted: z.below(2) == 0 };
    let lists = [vec![key(1)], vec![key(1), key(2)], vec![key(2), key(1)], vec![key(BAD)]];
    let mut s = vec![Publish(lists[z.below(2) as usize].clone())];
    for n in 0..2 {
        s.extend(to(n, z.give()));
        for _ in 0..z.below(80) { s.extend(to(n, z.any(15))) }
        if z.below(2) == 0 { s.push(To(n, Clock(14))) }
        s.push(Peek(n));
    }
    s.extend([To(0, Clock(10)), To(1, Clock(10)), Hide(5, (8..16).collect()), To(0, Open(5)), To(0, On(5, Validate(key(1)), FINE))]);
    let alike = z.below(2) == 0;
    if alike { s.extend([To(1, Open(5)), To(1, On(5, Validate(key(1)), FINE))]) }
    for _ in 0..z.below(200) {
        let n = z.below(2) as usize;
        match z.below(40) {
            0 => s.push(Publish(lists[z.below(4) as usize].clone())),
            1..=19 => { let m = z.within(5, 8); if alike { s.push(To(1 - n, m.clone())) } s.push(To(n, m)) }
            _ => s.extend(to(n, z.any(40))),
        }
    }
    for c in 0..16 { s.extend([To(0, Collect(c)), To(1, Collect(c))]) }
    let (x, y) = (play(g, false, &s), play(g, true, &s));
    (x.0 != y.0, x.1, x.2)
}
fn runs() -> u64 { std::env::var("IND_RUNS").map_or(500, |x| x.parse().unwrap()) }

#[test]
fn random_search() {
    let all: Vec<_> = (0..runs()).map(|s| random(s, Weak::No)).collect();
    let (windows, shown) = (all.iter().filter(|x| x.1).count(), all.iter().map(|x| x.2).sum::<usize>());
    println!("{} runs, {windows} windows, {shown} outputs shown", all.len());
    assert_eq!(all.iter().position(|x| x.0), None);
    assert!(windows as u64 > runs() / 2 && shown as u64 > runs() / 4);
    for weak in [Weak::EarlyCount, Weak::EarlyCountOpen, Weak::LockHeld, Weak::CountShown, Weak::NoBurst, Weak::PinsKept, Weak::KeysKept, Weak::FallsBack, Weak::NamesCheck] {
        let n = (0..500).filter(|s| random(*s, weak).0).count();
        println!("{weak:?}: {n} of 500");
        assert!(n > 0, "{weak:?}");
    }
}

/// What remains after stop, and the bound on errors, with four objects at a time.
#[test]
fn kinds_and_errors() {
    let g = Config { weak: Weak::No, limit: 4, burst: 2, trusted: true };
    let mut kinds = BTreeSet::new();
    for seed in 0..10 * runs() {
        let (mut z, mut c) = (Rng::new(seed), Client::default());
        let mut ms = z.give();
        for _ in 0..z.below(300) { ms.extend(z.any(30)) }
        ms.extend([Stop, Clock(29)]);
        for m in &ms { c.step(g, m, &[key(1), key(2)]); }
        assert!(c.errors <= g.limit * 3);
        kinds.insert(c.peek());
    }
    assert_eq!(kinds.len(), 5);
}
