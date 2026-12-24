//! Known limits of the clients and servers, each with a control.
mod common;
use common::Rng;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use sylvanite::passwords::{self as pw, Door, Failures, Key, Memory, Quota, Rate, SecretKey, Service, Step, Stretch};
use sylvanite::tokens::{SpentMemory, SpentStore};
use sylvanite::{Client, Limits, MemoryStore, P192T, Server, Store, V192T};

const DAY: u64 = 86_400;

/// The stored day and count after an object has checked bad responses, read the next day at a blind, and checked more at `late`.
fn record(late: u64) -> (u64, u64) {
    let rng = &mut Rng::new(1);
    let (srv, pk) = Server::<P192T>::generate(rng).unwrap();
    let mut c = Client::<P192T, _>::open(MemoryStore::default(), Limits::default(), &[srv.key_ref().as_bytes()]).unwrap();
    c.validate(&pk).unwrap();
    let jobs: Vec<_> = (0..8).map(|_| c.blind(&[b"x"], b"", DAY, rng).unwrap().1).collect();
    jobs[..4].iter().for_each(|j| _ = c.finalize(j, b"", DAY));
    _ = c.blind(&[b"x"], b"", 2 * DAY, rng).unwrap();
    jobs[4..].iter().for_each(|j| _ = c.finalize(j, b"", late));
    let r = c.into_store().read().unwrap();
    (u64::from_le_bytes(r[..8].try_into().unwrap()) / DAY, r[8] as u64)
}

#[test]
fn a_reused_reading_adds_a_burst() {
    let burst = Limits::default().burst;
    assert_eq!((record(2 * DAY), record(DAY)), ((2, burst), (1, 2 * burst)));
}

#[test]
fn a_reading_far_ahead_stops_renewal() {
    let rng = &mut Rng::new(2);
    let (srv, pk) = Server::<P192T>::generate(rng).unwrap();
    // One bad response a month, each in a new object; the month in which blind is first refused.
    let mut refused = |first: u64| {
        let mut store = MemoryStore::default();
        (0..12).find(|month| {
            let mut c = Client::<P192T, _>::open(std::mem::take(&mut store), Limits::default(), &[srv.key_ref().as_bytes()]).unwrap();
            c.validate(&pk).unwrap();
            let now = if *month == 0 { first } else { month * 30 * DAY };
            let stop = c.blind(&[b"x"], b"", now, rng).map(|(_, job)| c.finalize(&job, b"", now).err()).is_err();
            store = c.into_store();
            stop
        })
    };
    assert_eq!((refused(0), refused(10_000 * DAY)), (None, Some(Limits::default().limit)));
}

/// A token that was never shown counts as spent if it ends before a time that the clock once showed.
#[test]
fn an_origin_clock_that_ran_ahead_spends_good_tokens() {
    for ahead in [0, 30 * DAY] {
        let s = SpentMemory::default();
        s.insert(&[1; 32], ahead + 120, ahead).unwrap();
        s.insert(&[2; 32], ahead + 4120, ahead + 4000).unwrap();
        assert_eq!(s.insert(&[3; 32], DAY + 120, DAY).is_ok(), ahead == 0);
    }
}

fn key(seed: u64) -> (SecretKey, Key) {
    let (sk, pk) = SecretKey::generate::<V192T>(&mut Rng::new(seed)).unwrap();
    let key = Key::validate::<V192T>(&pk, sk.key_ref()).unwrap();
    (sk, key)
}

fn parties(failures: Failures) -> (Service, Door<Memory>) {
    let ((sk, key), local) = (key(3), Memory::default());
    pw::init(&local, &mut Rng::new(0)).unwrap();
    let door = Door::open(b"shop", vec![key], Stretch::MIN, Memory::default(), &local, failures).unwrap().with_imports(Stretch::MIN);
    (Service::new(b"shop", vec![sk], Quota::accounts().with_clock(|| 0), Quota::moves()).unwrap(), door)
}

fn run(s: &Service, d: &Door<Memory>, first: pw::Result<Step>) -> pw::Result<()> {
    d.finish(first?, |route, m| s.answer(route, m), &mut Rng::new(4)).map(drop)
}

#[test]
fn a_stranger_takes_a_name_before_its_import() {
    let phc = "$argon2id$v=19$m=256,t=2,p=2$c29tZXNhbHQ$bQk8UB/VmZZF4Oo79iDXuL5/0ttZwg2f/5U52iv1cDc";
    let ((s, d), rng) = (parties(Failures::in_memory()), &mut Rng::new(5));
    run(&s, &d, d.enrol(b"ann", b"stranger", rng)).unwrap();
    assert_eq!(run(&s, &d, d.import(b"ann", phc, rng)), Err(pw::Error::Conflict));
    assert_eq!(run(&s, &d, d.check(b"ann", b"password", rng)), Err(pw::Error::Denied));
    run(&s, &d, d.import(b"bob", phc, rng)).unwrap();
    assert_eq!(run(&s, &d, d.enrol(b"bob", b"stranger", rng)), Err(pw::Error::Conflict));
}

#[test]
fn right_passwords_use_up_the_quota() {
    let ((s, d), rng) = (parties(Failures::in_memory()), &mut Rng::new(6));
    run(&s, &d, d.enrol(b"ann", b"pw", rng)).unwrap();
    let passed = (0..20).take_while(|_| run(&s, &d, d.check(b"ann", b"pw", rng)).is_ok()).count();
    assert!(passed == 9 && matches!(run(&s, &d, d.check(b"ann", b"pw", rng)), Err(pw::Error::Limited(_))));
}

/// Both parties with the default rates, a table for so many handles and a clock, after "ann" has enrolled at time 0.
fn enrolled(plain: bool, room: usize) -> (Service, Door<Memory>, Arc<AtomicU64>) {
    let (sk, key) = if plain {
        let (sk, pk) = SecretKey::generate::<P192T>(&mut Rng::new(3)).unwrap();
        let key = Key::validate::<P192T>(&pk, sk.key_ref()).unwrap();
        (sk, key)
    } else {
        key(3)
    };
    let (local, now) = (Memory::default(), Arc::new(AtomicU64::new(0)));
    pw::init(&local, &mut Rng::new(0)).unwrap();
    let d = Door::open(b"shop", vec![key], Stretch::MIN, Memory::default(), &local, Failures::in_memory()).unwrap();
    let rates = [Rate { burst: 10, every_ms: 360_000 }, Rate { burst: 30, every_ms: 8_640_000 }];
    let clock = now.clone();
    let s = Service::new(b"shop", vec![sk], Quota::new(rates, room).with_clock(move || clock.load(SeqCst)), Quota::moves()).unwrap();
    run(&s, &d, d.enrol(b"ann", b"pw", &mut Rng::new(11))).unwrap();
    (s, d, now)
}

/// A caller who sees the limit counts the wrong tries that are answered under a name that nobody has tried.
#[test]
fn the_charge_of_an_enrolment_shows_the_record() {
    for (plain, at, answered) in [(false, 60_000, 9), (true, 60_000, 8), (false, 8_640_000, 10), (true, 17_280_000, 10)] {
        let ((s, d, now), rng) = (enrolled(plain, 100), &mut Rng::new(12));
        now.store(at, SeqCst);
        let mut count = |name: &[u8]| (0..20).take_while(|_| run(&s, &d, d.check(name, b"x", rng)) == Err(pw::Error::Denied)).count();
        assert_eq!((count(b"ann"), count(b"bob")), (answered, 10));
    }
}

#[test]
fn a_full_table_shows_the_record() {
    let rng = &mut Rng::new(13);
    let (denied, full) = (Err(pw::Error::Denied), Err(pw::Error::Limited(60)));
    // One try decides, until the entry has refilled and left the table.
    for (at, ann) in [(60_000, &denied), (8_640_000, &full)] {
        let (s, d, now) = enrolled(false, 2);
        now.store(at, SeqCst);
        (0..3u8).for_each(|i| _ = run(&s, &d, d.check(&[i + 1], b"x", rng)));
        assert_eq!((&run(&s, &d, d.check(b"ann", b"x", rng)), &run(&s, &d, d.check(b"bob", b"x", rng))), (ann, &full));
    }
    // With one place left the reply to the try is the same, and the caller's own enrolment shows whether the try took the place.
    for (name, room) in [(b"ann", true), (b"bob", false)] {
        let (s, d, _) = enrolled(false, 2);
        assert_eq!(run(&s, &d, d.check(name, b"x", rng)), denied);
        assert_eq!(run(&s, &d, d.enrol(b"eve", b"y", rng)).is_ok(), room);
    }
}

/// Made-up names go out under the first key, names with records under their own.
#[test]
fn rotation_shows_the_service_which_names_are_real() {
    let ((s, d), rng) = (parties(Failures::in_memory()), &mut Rng::new(8));
    run(&s, &d, d.enrol(b"ann", b"pw", rng)).unwrap();
    let message = |name: &[u8]| match d.check(name, b"x", &mut Rng::new(9)) {
        Ok(Step::Send(_, m, _)) => m,
        _ => panic!(),
    };
    let old = pw::key_of(&pw::Store::get(d.records(), b"ann").unwrap().unwrap()).unwrap().to_vec();
    let under_old = |name: &[u8]| message(name).windows(old.len()).any(|w| w == old);
    assert!(under_old(b"ann") && under_old(b"bob"));
    d.set_keys(vec![key(10).1, key(3).1], Stretch::MIN).unwrap();
    assert!(under_old(b"ann") && !under_old(b"bob"));
}

/// Loses each write after so many, as a process does that is killed.
struct Killed(Memory, Arc<AtomicU64>);

impl pw::Store for Killed {
    fn get(&self, name: &[u8]) -> pw::Result<Option<Vec<u8>>> {
        pw::Store::get(&self.0, name)
    }
    fn swap(&self, name: &[u8], old: Option<&[u8]>, new: Option<&[u8]>) -> pw::Result<()> {
        self.1.try_update(SeqCst, SeqCst, |n| n.checked_sub(1)).map_err(|_| pw::Error::Storage)?;
        pw::Store::swap(&self.0, name, old, new)
    }
}

/// The unit that a step takes before Finalize is not given back.
#[test]
fn steps_that_are_cut_off_halt_all_logins() {
    let left = Arc::new(AtomicU64::new(u64::MAX));
    let ((s, d), rng) = (parties(Failures::new(Killed(Memory::default(), left.clone()))), &mut Rng::new(7));
    run(&s, &d, d.enrol(b"ann", b"pw", rng)).unwrap();
    for name in [b"a", b"b", b"c", b"d"] {
        assert_eq!(run(&s, &d, d.check(b"ann", b"pw", rng)), Ok(()));
        let first = d.check(name, b"x", rng);
        left.store(1, SeqCst);
        assert_eq!(run(&s, &d, first), Err(pw::Error::Denied));
        left.store(u64::MAX, SeqCst);
    }
    assert!(matches!(run(&s, &d, d.check(b"ann", b"pw", rng)), Err(pw::Error::Halted(_))));
}
