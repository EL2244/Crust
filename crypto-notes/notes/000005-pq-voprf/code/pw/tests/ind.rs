//! The swap games of lean/Sylvanite/Spec/Passwords on porter.rs, with the OPRF replaced by its simulation.
//! Two clients are told other names and passwords, with the same equalities among names and among the passwords of one
//! account; the adversary's views must agree.

use sylvanite_core::params::REF_LEN;
use std::collections::BTreeMap;
use sylvanite_pw::fail::Error;
use sylvanite_pw::harden::Web;
use sylvanite_pw::hashing::frame;
use sylvanite_pw::host::{Host, Named, Shape};
use sylvanite_pw::limit::{Ledger, Limit};
use sylvanite_pw::quota::Rate;
use sylvanite_pw::stretch::Stretch;
use sylvanite_pw::porter::{Errand, Next, Records, Renewal, Visit, begin, renew, resume};
use sylvanite_core::params::DIGEST_BYTES;

/// The call number 'fault' of generator, Argon2id, ledger and records fails.
struct Faults { calls: u64, fault: u64 }
impl Faults {
    fn next(&mut self) -> Result<(), Error> { self.calls += 1; if self.calls == self.fault { Err(Error::Host) } else { Ok(()) } }
}
type Shared = std::rc::Rc<std::cell::RefCell<Faults>>;
struct Sim { coins: u64, verifiable: bool, f: Shared }
impl Host for Sim {
    type Key = u8;
    type State = Vec<u8>;
    type Secret = ();
    fn rand(&mut self, n: usize) -> Result<Vec<u8>, Error> {
        self.f.borrow_mut().next()?;
        self.coins += 1;
        Ok(frame(b"coins").put(&self.coins.to_be_bytes()).hash(n))
    }
    fn hard(&mut self, c: Stretch, salt: &[u8], x: &[u8]) -> Result<Vec<u8>, Error> {
        assert!(Stretch::new(c.kib, c.passes, c.lanes).is_ok() && salt.len() == 32, "the library's host refuses this call");
        self.f.borrow_mut().next()?;
        Ok(frame(b"hard").put(salt).put(x).hash(32))
    }
    fn shape(&self, _: &[u8]) -> Option<Shape> { Some(Shape { verifiable: self.verifiable, min_request: 1, max_request: 9, response: 1 }) }
    fn blind(&mut self, k: &u8, tag: &[u8], x: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> { Some((vec![*k, x.len() as u8], [&[*k], tag, x].concat())) }
    /// In a plain suite the response names a deviation.
    fn finalize(&mut self, s: Vec<u8>, r: &[u8]) -> Option<Vec<u8>> {
        (r[0] == 1 || (r[0] > 1 && !self.verifiable)).then(|| frame(b"f").put(&s).put(r).hash(DIGEST_BYTES))
    }
    fn evaluate(&mut self, _: &(), _: &[u8], _: &[u8]) -> Option<Vec<u8>> { Some(vec![1]) }
}
/// Takes the calls handled by the library's ledger: server 0, and reads and writes in turn.
struct Book(u64, Vec<u64>, Shared, bool);
impl Ledger for Book {
    fn read(&mut self, server: usize) -> Result<u64, Error> {
        assert!(server == 0 && !self.3, "the library's ledger waits for its own lock");
        self.2.borrow_mut().next()?;
        self.3 = true;
        Ok(self.0)
    }
    fn write(&mut self, server: usize, x: u64) -> Result<(), Error> {
        assert!(server == 0 && std::mem::take(&mut self.3), "the library's ledger refuses this call");
        self.2.borrow_mut().next()?;
        self.0 = x;
        Ok(self.1.push(x))
    }
}
struct Shelf(BTreeMap<Vec<u8>, Vec<u8>>, bool, Shared);
impl Records for Shelf {
    fn get(&mut self, a: &[u8]) -> Result<Option<Vec<u8>>, Error> { self.2.borrow_mut().next().map(|()| self.0.get(a).cloned()) }
    fn swap(&mut self, a: &[u8], old: &Option<Vec<u8>>, new: &[u8]) -> Result<(), Error> {
        self.2.borrow_mut().next()?;
        if self.0.get(a) != old.as_ref() { return Err(Error::Conflict) }
        self.1 = true;
        self.0.insert(a.to_vec(), new.to_vec());
        Ok(())
    }
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 % n }
}

/// 'name' and 'word' give the strings that the numbers stand for.
fn play(seed: u64, name: impl Fn(u64) -> Vec<u8>, word: impl Fn(u64, u64) -> Vec<u8>) -> Vec<String> {
    let mut z = Rng(seed.wrapping_mul(0x9e3779b97f4a7c15) | 1);
    let f = Shared::new(Faults { calls: 0, fault: 0 }.into());
    let mut h = Sim { coins: 0, verifiable: z.below(2) == 0, f: f.clone() };
    let key = |k: u8| Named { kref: vec![k; REF_LEN], key: k };
    let mut w = Web { tenant: b"t".to_vec(), keys: vec![key(1)], stretch: Stretch::new(19 << 10, 2, 1).unwrap(), decoy: vec![9; 32] };
    let mut l = Limit { ledger: Book(0, vec![], f.clone(), false), rate: Rate { burst: 4, every_ms: 1000 }, now: 1 << 20 };
    let mut r = Shelf(BTreeMap::new(), false, f.clone());
    let (mut jobs, mut handles, mut view): (Vec<(usize, Errand<Vec<u8>>)>, Vec<Vec<u8>>, _) = (vec![], vec![], vec![]);
    let mut left = vec![];
    for _ in 0..120 {
        *f.borrow_mut() = Faults { calls: 0, fault: if z.below(8) == 0 { 1 + z.below(8) } else { 0 } };
        l.now += z.below(700);
        let (a, p, q) = (z.below(4), z.below(3), z.below(3));
        let (account, password) = (name(a), word(a, p));
        let next = match z.below(12) {
            0 => begin(&mut h, &w, &mut l, &mut r, Visit::Enrol { account, password }),
            1 | 2 => begin(&mut h, &w, &mut l, &mut r, Visit::Check { account, password }),
            3 => begin(&mut h, &w, &mut l, &mut r, Visit::Change { account, password, new: word(a, q) }),
            4 if z.below(4) == 0 => {
                match z.below(4) {
                    0 => { r.0.remove(&account); }
                    1 => w.keys.insert(0, key(w.keys[0].key + 1)),
                    2 => w.keys.truncate(1),
                    _ => w.stretch = Stretch::new(19 << 10, 2 + z.below(2) as u32, 1).unwrap(),
                }
                continue;
            }
            5 if !left.is_empty() => renew(&mut h, &w, &mut l, left.remove(z.below(left.len() as u64) as usize)),
            _ if jobs.is_empty() => continue,
            _ => {
                let (n, job) = jobs.remove(z.below(jobs.len() as u64) as usize);
                let errors = [Error::Malformed, Error::Denied, Error::Limited(5), Error::UnknownKey,
                    Error::Conflict, Error::BadServer, Error::Oprf, Error::Host];
                let answer = match z.below(12) {
                    0 => Err(errors[z.below(8) as usize]),
                    1 => Ok((0..z.below(4)).map(|_| z.below(3) as u8).collect()),
                    2 => Ok(vec![z.below(3) as u8; n]),
                    _ => Ok(vec![1; n]),
                };
                resume(&mut h, &mut l, &mut r, job, answer)
            }
        };
        let seen = match next {
            Next::Done(x) => format!("{x:?}"),
            Next::Retired => "Err(Denied)".into(),
            Next::Passed(n) => { left.push(n); "passed".into() }
            Next::Send(m, job) => {
                // A handle is random to the adversary: only repeats show.
                let i = handles.iter().position(|x| x == &m[..32]).unwrap_or(handles.len());
                if i == handles.len() { handles.push(m[..32].to_vec()) }
                jobs.push(((m.len() - 33 - REF_LEN) / 6, job));
                format!("send {i} {:?}", &m[32..])
            }
        };
        view.push(format!("{seen} {:?} {}", std::mem::take(&mut l.ledger.1), std::mem::take(&mut r.1)));
    }
    view
}

fn won(name: impl Fn(u64) -> Vec<u8> + Copy, word: impl Fn(u64, u64) -> Vec<u8> + Copy) -> usize {
    let runs = std::env::var("IND_RUNS").map_or(200, |x| x.parse().unwrap());
    (1..=runs).filter(|&s| play(s, |a| vec![a as u8], |_, p| vec![p as u8]) != play(s, name, word)).count()
}

#[test]
fn random_adversaries_lose() {
    // Other lengths, and passwords that equal names or are shared between accounts in one world only.
    assert_eq!(won(|a| vec![7; 300 * a as usize], |a, p| vec![7; (300 * (a + p) + 70000 * (a % 2)) as usize]), 0);
    assert!(play(1, |a| vec![a as u8], |_, p| vec![p as u8]).iter().any(|x| x.starts_with("Ok")));
}

/// A name tried at the web server shows whether it equals a hidden one. A password shows whether it was set.
#[test]
fn each_item_leaks() {
    assert!(won(|a| vec![a.min(2) as u8], |_, p| vec![p as u8]) > 0);
    assert!(won(|a| vec![a as u8], |_, p| vec![p.min(1) as u8]) > 0);
}

/// The game of Spec/Passwords/WebProbe.lean: whether a name has a record that was made before the adversary watched.
mod probe {
    use super::*;

    #[derive(Clone, Copy, PartialEq)]
    enum Flaw { None, NoDecoy, NewDecoy, Retry }

    fn play(seed: u64, record: bool, flaw: Flaw) -> Vec<String> {
        let mut z = Rng(seed.wrapping_mul(0x9e3779b97f4a7c15) | 1);
        let f = Shared::new(Faults { calls: 0, fault: 0 }.into());
        let mut h = Sim { coins: 0, verifiable: seed % 2 == 0, f: f.clone() };
        let stretch = Stretch::new(19 << 10, 2, 1).unwrap();
        let mut w = Web { tenant: b"t".to_vec(), keys: vec![Named { kref: vec![1; REF_LEN], key: 1 }], stretch, decoy: vec![9; 32] };
        let mut l = Limit { ledger: Book(0, vec![], f.clone(), false), rate: Rate { burst: 4, every_ms: 1000 }, now: 1 << 20 };
        let mut r = Shelf(BTreeMap::new(), false, f.clone());
        if let Next::Send(m, job) = begin(&mut h, &w, &mut l, &mut r, Visit::Enrol { account: vec![0], password: vec![0] }) {
            resume(&mut h, &mut l, &mut r, job, Ok(vec![1; (m.len() - 33 - REF_LEN) / 6]));
        }
        assert!(std::mem::take(&mut r.1));
        if !record { r.0.clear() }
        l.ledger.1.clear();
        let (mut handles, mut view) = (vec![], vec![]);
        let mut sent = |m: &[u8]| {
            let i = handles.iter().position(|x| x == &m[..32]).unwrap_or(handles.len());
            if i == handles.len() { handles.push(m[..32].to_vec()) }
            format!("send {i} {:?}", &m[32..])
        };
        for n in 0..30u64 {
            *f.borrow_mut() = Faults { calls: 0, fault: if z.below(8) == 0 { 1 + z.below(8) } else { 0 } };
            l.now += z.below(700);
            let check = |a: u64| Visit::Check { account: vec![a as u8], password: vec![1] };
            let (a, answer) = (z.below(2), [Err(Error::Host), Ok(vec![0]), Ok(vec![1]), Ok(vec![2])][z.below(4) as usize].clone());
            if flaw == Flaw::NewDecoy { w.decoy = vec![n as u8; 32] }
            if flaw == Flaw::NoDecoy && !r.0.contains_key(&vec![a as u8]) {
                view.push("Err(Denied)".into());
                continue;
            }
            let mut next = begin(&mut h, &w, &mut l, &mut r, check(a));
            if let Next::Send(m, job) = next {
                view.push(sent(&m));
                next = if flaw == Flaw::Retry && answer.is_err() {
                    begin(&mut h, &w, &mut l, &mut Shelf(BTreeMap::new(), false, f.clone()), check(a))
                } else {
                    resume(&mut h, &mut l, &mut r, job, answer)
                };
            }
            let seen = match next {
                Next::Done(x) => format!("{x:?}"),
                Next::Send(m, _) => sent(&m),
                Next::Retired => "Err(Denied)".into(),
                Next::Passed(_) => "passed".into(),
            };
            view.push(format!("{seen} {:?}", std::mem::take(&mut l.ledger.1)));
        }
        view
    }

    fn won(flaw: Flaw) -> usize { (1..=50).filter(|&s| play(s, true, flaw) != play(s, false, flaw)).count() }

    #[test]
    fn a_record_does_not_show() { assert_eq!(won(Flaw::None), 0) }

    /// Each weakened server loses the game.
    #[test]
    fn weaker_servers_lose() {
        for flaw in [Flaw::NoDecoy, Flaw::NewDecoy, Flaw::Retry] { assert!(won(flaw) > 40) }
    }
}

/// A class `since` of Spec/Passwords/AccountInd.lean: two accounts with other histories are exchanged at the start of an era.
mod accounts {
    use super::*;
    use sylvanite_pw::harden::Record;

    /// Weakened machines: the handle stays, a lost answer is retried without the record, a retired record
    /// is checked like none, a renewal keeps the key of the old record, messages carry the data key.
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Flaw { None, Life, Retry, Retired, Mark, Key }
    /// What differs between the accounts at the start, against the rule of equal leakage.
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Unequal { No, Held, Next, Size, Same, Number, Base, Unknown, Old }

    struct Pinned<'a>(&'a mut Sim, Vec<u8>);
    impl Host for Pinned<'_> {
        type Key = u8;
        type State = Vec<u8>;
        type Secret = ();
        fn rand(&mut self, n: usize) -> Result<Vec<u8>, Error> { self.0.rand(n).map(|_| self.1.clone()) }
        fn hard(&mut self, c: Stretch, s: &[u8], x: &[u8]) -> Result<Vec<u8>, Error> { self.0.hard(c, s, x) }
        fn shape(&self, k: &[u8]) -> Option<Shape> { self.0.shape(k) }
        fn blind(&mut self, k: &u8, t: &[u8], x: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> { self.0.blind(k, t, x) }
        fn finalize(&mut self, s: Vec<u8>, r: &[u8]) -> Option<Vec<u8>> { self.0.finalize(s, r) }
        fn evaluate(&mut self, k: &(), t: &[u8], r: &[u8]) -> Option<Vec<u8>> { self.0.evaluate(k, t, r) }
    }

    struct Site { flaw: Flaw, f: Shared, h: Sim, w: Web<u8>, l: Limit<Book>, r: Shelf, seen: Vec<Vec<u8>>, view: Vec<String> }
    #[derive(Default)]
    struct Account { name: Vec<u8>, words: [Vec<u8>; 3], left: Option<Renewal>, jobs: Vec<(usize, bool, Errand<Vec<u8>>)>, new: bool }
    fn key(k: u8) -> Named<u8> { Named { kref: vec![k; REF_LEN], key: k } }

    impl Site {
        fn index(&mut self, x: &[u8]) -> usize {
            self.seen.iter().position(|y| y == x).unwrap_or_else(|| { self.seen.push(x.to_vec()); self.seen.len() - 1 })
        }
        fn show(&mut self, a: &mut Account, quiet: bool, keep: bool, next: Next<Vec<u8>>) {
            let seen = match next {
                Next::Send(m, job) => {
                    let told = match &job { Errand::Set { secret, .. } if self.flaw == Flaw::Key => self.index(secret), _ => 0 };
                    a.jobs.push(((m.len() - 33 - REF_LEN) / 6, quiet, job));
                    format!("send {} {told} {:?}", self.index(&m[..32]), &m[32..])
                }
                Next::Passed(n) => { if keep && !quiet { a.left = Some(n) } if quiet { "done" } else { "passed" }.into() }
                Next::Done(Err(e)) if !(quiet && e == Error::Denied) => format!("{e:?}"),
                Next::Retired if !quiet => "Denied".into(),
                Next::Done(_) | Next::Retired => "done".into(),
            };
            let stored = std::mem::take(&mut self.r.1);
            a.new |= stored;
            self.view.push(format!("{seen} {:?} {stored}", std::mem::take(&mut self.l.ledger.1)));
        }
        fn record(&self, a: &Account) -> Option<Record> { Record::parse(self.r.0.get(&a.name)?).ok() }
        fn visit(&mut self, a: &mut Account, v: Visit, quiet: bool) {
            let retired = self.record(a).is_some_and(|r| self.w.keys.iter().all(|k| k.kref != r.kref));
            let mut none = Shelf(BTreeMap::new(), false, self.f.clone());
            let r = if self.flaw == Flaw::Retired && retired { &mut none } else { &mut self.r };
            let next = begin(&mut self.h, &self.w, &mut self.l, r, v);
            self.show(a, quiet, false, next)
        }
        fn check(&mut self, a: &mut Account, p: usize, quiet: bool) {
            self.visit(a, Visit::Check { account: a.name.clone(), password: a.words[p].clone() }, quiet)
        }
        fn enrol(&mut self, a: &mut Account, p: usize) {
            self.visit(a, Visit::Enrol { account: a.name.clone(), password: a.words[p].clone() }, false)
        }
        fn renew(&mut self, a: &mut Account) {
            let Some(n) = a.left.take() else { return self.view.push("idle".into()) };
            let old = Record::parse(&n.old).unwrap();
            let kept = Web { tenant: b"t".to_vec(), keys: vec![key(old.kref[0])], stretch: self.w.stretch, decoy: vec![] };
            let next = match self.flaw {
                Flaw::Life => renew(&mut Pinned(&mut self.h, old.handle), &self.w, &mut self.l, n),
                Flaw::Mark => renew(&mut self.h, &kept, &mut self.l, n),
                _ => renew(&mut self.h, &self.w, &mut self.l, n),
            };
            self.show(a, false, false, next)
        }
        fn answer(&mut self, a: &mut Account, j: usize, x: Option<Result<Vec<u8>, Error>>, keep: bool) {
            let (n, quiet, job) = a.jobs.remove(j);
            let x = x.unwrap_or(Ok(vec![1; n]));
            let next = if self.flaw == Flaw::Retry && x.is_err() && matches!(job, Errand::Check { .. }) {
                let v = Visit::Check { account: a.name.clone(), password: a.words[0].clone() };
                begin(&mut self.h, &self.w, &mut self.l, &mut Shelf(BTreeMap::new(), false, self.f.clone()), v)
            } else {
                resume(&mut self.h, &mut self.l, &mut self.r, job, x)
            };
            self.show(a, quiet, keep, next)
        }
        fn last(&mut self, a: &mut Account, keep: bool) { self.answer(a, a.jobs.len() - 1, None, keep) }
        fn change(&mut self, a: &mut Account, p: usize, q: usize) {
            self.visit(a, Visit::Change { account: a.name.clone(), password: a.words[p].clone(), new: a.words[q].clone() }, false);
            self.last(a, true)
        }
    }

    fn site(flaw: Flaw, verifiable: bool) -> Site {
        let f = Shared::new(Faults { calls: 0, fault: 0 }.into());
        let h = Sim { coins: 0, verifiable, f: f.clone() };
        let w = Web { tenant: b"t".to_vec(), keys: vec![key(1)], stretch: Stretch::new(19 << 10, 2, 1).unwrap(), decoy: vec![9; 32] };
        let l = Limit { ledger: Book(0, vec![], f.clone(), false), rate: Rate { burst: 4, every_ms: 1000 }, now: 1 << 20 };
        Site { flaw, h, w, l, r: Shelf(BTreeMap::new(), false, f.clone()), f, seen: vec![], view: vec![] }
    }

    fn play(seed: u64, swap: bool, flaw: Flaw, odd: Unequal) -> Vec<String> {
        let mut z = Rng(seed.wrapping_mul(0x9e3779b97f4a7c15) | 1);
        let mut s = site(flaw, z.below(2) == 0);
        let f = s.f.clone();
        let mut a = Account { name: b"ann".to_vec(), words: [vec![1], vec![2], vec![3]], ..Default::default() };
        let mut b = Account { name: vec![7; 900], words: [vec![4; 30], vec![1], vec![5; 70000]], ..Default::default() };
        if odd == Unequal::Size { b.words[2] = vec![0; 1 << 20] }
        if odd == Unequal::Same { b.words[2] = b.words[1].clone() }
        // The history: tries before the enrolment, other keys, and an earlier change for one of them.
        let tried = z.below(2) == 0 || odd == Unequal::Unknown;
        if tried { s.check(&mut a, 0, false); s.last(&mut a, false) }
        if tried && odd != Unequal::Unknown { s.check(&mut b, 1, true); s.last(&mut b, false) }
        if z.below(3) > 0 && odd != Unequal::Unknown {
            s.enrol(&mut a, 2);
            s.last(&mut a, false);
            s.change(&mut a, 2, 0);
            s.renew(&mut a);
            s.last(&mut a, false);
            s.w.keys.insert(0, key(2));
            s.enrol(&mut b, 0);
            s.last(&mut b, false);
            s.change(&mut a, 0, 1);
            s.change(&mut b, 0, 1);
        }
        match odd {
            Unequal::Held => { s.r.0.remove(&b.name); }
            Unequal::Next => b.left = None,
            Unequal::Base => if let Some(n) = &mut b.left { n.old = s.r.0[&a.name].clone() },
            Unequal::Number => for x in [&mut a, &mut b] { s.renew(x); if !x.jobs.is_empty() { s.last(x, false) } },
            _ => {}
        }
        (a.new, b.new) = (odd == Unequal::Number, odd == Unequal::Number);
        let (free, mut pair) = (matches!(odd, Unequal::Old | Unequal::Unknown), if swap { [b, a] } else { [a, b] });
        for _ in 0..90 {
            *f.borrow_mut() = Faults { calls: 0, fault: if z.below(10) == 0 { 1 + z.below(8) } else { 0 } };
            s.l.now += z.below(900);
            let (x, p, q) = (&mut pair[z.below(2) as usize], z.below(3) as usize, z.below(2) == 0);
            let open = free || if s.r.0.contains_key(&x.name) { x.new } else { !tried };
            match z.below(12) {
                0 => s.enrol(x, p),
                1 | 5 => s.renew(x),
                2 | 3 if open => s.check(x, p, q),
                6 if open => s.visit(x, Visit::Change { account: x.name.clone(), password: x.words[p].clone(), new: x.words[q as usize].clone() }, false),
                7 if q && p == 0 => { s.r.0.remove(&x.name); }
                4 if q => if p == 0 { s.w.keys.truncate(1) } else { s.w.keys.insert(0, key(s.w.keys[0].key + 1)) },
                _ if x.jobs.is_empty() => {}
                _ => {
                    let j = z.below(x.jobs.len() as u64) as usize;
                    let n = x.jobs[j].0;
                    let answer = match z.below(8) {
                        0 => Some(Err([Error::Denied, Error::UnknownKey, Error::Limited(5)][p])),
                        1 => Some(Ok(vec![p as u8; n])),
                        _ => None,
                    };
                    s.answer(x, j, answer, q)
                }
            }
        }
        s.view
    }

    fn won(flaw: Flaw, odd: Unequal) -> usize {
        let runs = std::env::var("IND_RUNS").map_or(100, |x| x.parse().unwrap());
        (1..=runs).filter(|&s| play(s, false, flaw, odd) != play(s, true, flaw, odd)).count()
    }

    #[test]
    fn random_adversaries_lose() {
        assert_eq!(won(Flaw::None, Unequal::No), 0);
        assert!((1..9).any(|s| play(s, false, Flaw::None, Unequal::No).iter().filter(|x| x.ends_with("true")).count() > 4));
    }

    #[test]
    fn weaker_servers_lose() {
        for flaw in [Flaw::Life, Flaw::Retry, Flaw::Retired, Flaw::Mark, Flaw::Key] { assert!(won(flaw, Unequal::No) > 10, "{flaw:?}") }
    }

    #[test]
    fn each_item_leaks() {
        use Unequal::*;
        for odd in [Held, Next, Size, Same, Number, Base, Unknown, Old] { assert!(won(Flaw::None, odd) > 10, "{odd:?}") }
    }

    /// No class hides these: the old handle shows again after a renewal that fails or is withheld, a renewal at once
    /// follows its check, and tries of the name show the handles before and after.
    #[test]
    fn links_that_stay() {
        let mut s = site(Flaw::None, true);
        let mut a = Account { name: b"ann".to_vec(), words: [vec![1], vec![2], vec![3]], ..Default::default() };
        let handle = |s: &Site| s.view.iter().rev().find_map(|x| x.strip_prefix("send ")?.split(' ').next().map(String::from)).unwrap();
        s.enrol(&mut a, 0);
        s.last(&mut a, false);
        s.change(&mut a, 0, 1);
        s.check(&mut a, 2, true);
        assert_eq!(handle(&s), "0");
        s.renew(&mut a);
        s.answer(&mut a, 1, Some(Err(Error::Host)), false);
        s.check(&mut a, 2, true);
        assert_eq!(handle(&s), "0");
        s.change(&mut a, 0, 1);
        s.renew(&mut a);
        assert!(s.view[s.view.len() - 2].starts_with("passed") && handle(&s) == "2");
        s.last(&mut a, false);
        s.check(&mut a, 2, false);
        assert_eq!(handle(&s), "2");
    }
}

/// The wins of Spec/Passwords/PorterRules.lean, on the machine and on weakened rules.
mod rules {
    use super::*;

    struct Site { h: Sim, w: Web<u8>, l: Limit<Book>, r: Shelf, weak: bool }
    fn key(k: u8) -> Named<u8> { Named { kref: vec![k; REF_LEN], key: k } }
    fn check(p: u8) -> Visit { Visit::Check { account: vec![0], password: vec![p] } }

    impl Site {
        fn new(weak: bool) -> Site {
            let f = Shared::new(Faults { calls: 0, fault: 0 }.into());
            let w = Web { tenant: b"t".to_vec(), keys: vec![key(1)], stretch: Stretch::new(19 << 10, 2, 1).unwrap(), decoy: vec![9; 32] };
            let l = Limit { ledger: Book(0, vec![], f.clone(), false), rate: Rate { burst: 4, every_ms: 1000 }, now: 1 << 20 };
            let mut s = Site { h: Sim { coins: 0, verifiable: true, f: f.clone() }, w, l, r: Shelf(BTreeMap::new(), false, f), weak };
            let first = s.begin(Visit::Enrol { account: vec![0], password: vec![1] });
            s.answer(first);
            s
        }
        fn begin(&mut self, v: Visit) -> Next<Vec<u8>> { begin(&mut self.h, &self.w, &mut self.l, &mut self.r, v) }
        /// The weakened rule does not read the record again.
        fn answer(&mut self, a: Next<Vec<u8>>) -> Next<Vec<u8>> {
            let Next::Send(_, job) = a else { return a };
            if let (true, Errand::Check { record: Some(b), .. }) = (self.weak, &job) {
                let mut then = Shelf(BTreeMap::from([(vec![0], b.clone())]), false, self.h.f.clone());
                return resume(&mut self.h, &mut self.l, &mut then, job, Ok(vec![1]));
            }
            resume(&mut self.h, &mut self.l, &mut self.r, job, Ok(vec![1]))
        }
        /// The weakened rule draws a handle for a move.
        fn renew(&mut self, a: Next<Vec<u8>>) -> Next<Vec<u8>> {
            let Next::Passed(mut n) = a else { return a };
            if self.weak { n.handle = None }
            let a = renew(&mut self.h, &self.w, &mut self.l, n);
            self.answer(a)
        }
        fn handle(&self) -> Vec<u8> { sylvanite_pw::harden::Record::parse(&self.r.0[&vec![0]]).unwrap().handle }
    }

    fn stale_pass(weak: bool, delete: bool) -> bool {
        let mut s = Site::new(weak);
        let held = s.begin(check(1));
        if delete {
            s.r.0.clear();
        } else {
            let a = s.begin(Visit::Change { account: vec![0], password: vec![1], new: vec![2] });
            let a = s.answer(a);
            assert!(matches!(s.renew(a), Next::Done(Ok(_))));
        }
        matches!(s.answer(held), Next::Done(Ok(_)))
    }

    fn new_handle(weak: bool) -> bool {
        let mut s = Site::new(weak);
        let before = s.handle();
        s.w.keys.insert(0, key(2));
        let a = s.begin(check(1));
        let a = s.answer(a);
        assert!(matches!(s.renew(a), Next::Done(Ok(_))));
        s.handle() != before
    }

    #[test]
    fn only_the_weakened_rules_lose() {
        for weak in [false, true] {
            assert_eq!([stale_pass(weak, false), stale_pass(weak, true), new_handle(weak)], [weak; 3]);
        }
    }

    #[test]
    fn a_retired_key_is_no_wrong_password() {
        let mut s = Site::new(false);
        s.w.keys = vec![key(2)];
        let a = s.begin(check(1));
        assert!(matches!(s.answer(a), Next::Retired));
    }
}

/// Two links on web.rs, a weaker variant of porter.rs: a move keeps the handle, as on porter.rs, and a retired record
/// sends the handle of tries before the enrolment.
mod weakened {
    use super::*;
    use sylvanite_pw::harden;
    #[path = "web.rs"]
    mod web;

    impl web::Records for Shelf {
        fn get(&mut self, a: &[u8]) -> Result<Option<Vec<u8>>, Error> { Records::get(self, a) }
        fn swap(&mut self, a: &[u8], old: &Option<Vec<u8>>, new: &[u8]) -> Result<(), Error> { Records::swap(self, a, old, new) }
    }
    struct Site(Sim, Web<u8>, Limit<Book>, Shelf);
    impl Site {
        fn new() -> Site {
            let (f, stretch) = (Shared::new(Faults { calls: 0, fault: 0 }.into()), Stretch::new(19 << 10, 2, 1).unwrap());
            let l = Limit { ledger: Book(0, vec![], f.clone(), false), rate: Rate { burst: 4, every_ms: 1000 }, now: 1 << 20 };
            let w = Web { tenant: b"t".to_vec(), keys: vec![], stretch, decoy: vec![9; 32] };
            Site(Sim { coins: 0, verifiable: true, f: f.clone() }, w, l, Shelf(BTreeMap::new(), false, f))
        }
        fn keys(&mut self, k: &[u8]) { self.1.keys = k.iter().map(|&k| Named { kref: vec![k; REF_LEN], key: k }).collect() }
        /// The handles sent.
        fn visit(&mut self, name: &[u8], enrol: bool) -> Vec<Vec<u8>> {
            let (account, password, mut sent) = (name.to_vec(), vec![1], vec![]);
            let v = if enrol { web::Visit::Enrol { account, password } } else { web::Visit::Check { account, password } };
            let mut next = web::begin(&mut self.0, &self.1, &mut self.2, &mut self.3, v);
            while let web::Next::Send(m, job) = next {
                sent.push(m[..32].to_vec());
                next = web::resume(&mut self.0, &self.1, &mut self.2, &mut self.3, job, Ok(vec![1]));
            }
            sent
        }
    }

    #[test]
    fn a_move_keeps_the_handle() {
        let mut s = Site::new();
        s.keys(&[1]);
        let first = s.visit(b"ann", true);
        s.keys(&[2, 1]);
        assert_eq!(s.visit(b"ann", false), [&first[0][..]; 2]);
        assert_eq!(s.visit(b"ann", false), first);
    }

    /// With web.rs, the handle of a try before the enrolment comes back.
    #[test]
    fn the_decoy_names_the_account() {
        let mut s = Site::new();
        s.keys(&[1]);
        let before = s.visit(b"ann", false);
        s.visit(b"ann", true);
        assert!(s.3.0.len() == 1 && s.visit(b"ann", false) != before);
        assert_eq!(harden::verify(&mut s.0, &s.1, b"ann", &[1], None).unwrap().0[..32], before[0]);
        s.keys(&[2]);
        assert_eq!(s.visit(b"ann", false), before);
    }
}
