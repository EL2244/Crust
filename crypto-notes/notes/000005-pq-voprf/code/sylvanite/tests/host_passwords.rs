//! The duties of the password host: stores that compare and fail, imports, faults, the clock and Argon2id's memory.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::sync::{Arc, Barrier, Mutex, OnceLock};
use sylvanite::passwords::*;
use sylvanite::{SysRng, V192T};
use sylvanite_core::params::{DIGEST_BYTES, FP_BYTES, FP_LIMBS};

thread_local! {
    /// Blocks of Argon2id's size that this thread freed, and how many of them were not erased.
    static LARGE: Cell<[u32; 2]> = const { Cell::new([0; 2]) };
    /// The number of the key that this thread loads.
    static TABLE: Cell<usize> = const { Cell::new(0) };
}

fn table(l: Layout) -> bool {
    [4 * FP_LIMBS * 64, 4 * FP_LIMBS * 256].contains(&l.size())
}

struct Spy;

unsafe impl GlobalAlloc for Spy {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(l) };
        if table(l) && TABLE.get() > 0 {
            *TABLES.lock().unwrap().iter_mut().find(|t| t.0 == 0).unwrap() = (p as usize, TABLE.get());
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if table(l) {
            TABLES.lock().unwrap().iter_mut().filter(|t| t.0 == p as usize).for_each(|t| t.0 = 0);
        } else if l.size() >= 19 << 20 {
            let left = unsafe { std::slice::from_raw_parts(p, l.size()) }.iter().any(|&b| b != 0);
            LARGE.set([LARGE.get()[0] + 1, LARGE.get()[1] + left as u32]);
        }
        unsafe { System.dealloc(p, l) }
    }
}

/// Live blocks that have the size of a slot table, with the number of their key.
static TABLES: Mutex<[(usize, usize); 64]> = Mutex::new([(0, 0); 64]);

#[global_allocator]
static A: Spy = Spy;

/// Key 0 or 1. A number above zero names its tables for `flip`.
fn key(i: usize, number: usize) -> (SecretKey, Key) {
    static KEYS: [OnceLock<(Vec<u8>, Key)>; 2] = [const { OnceLock::new() }; 2];
    let (sk, pk) = KEYS[i].get_or_init(|| {
        let (sk, pk) = SecretKey::generate::<V192T>(&mut SysRng).unwrap();
        (sk.to_bytes().to_vec(), Key::validate::<V192T>(&pk, sk.key_ref()).unwrap())
    });
    TABLE.set(number);
    let sk = SecretKey::from_bytes(sk).unwrap();
    TABLE.set(0);
    (sk, pk.clone())
}

fn flip(number: usize) {
    let all = *TABLES.lock().unwrap();
    assert!(all.iter().filter(|t| t.0 != 0 && t.1 == number).map(|t| unsafe { *(t.0 as *mut u32).add(30) ^= 4 }).count() > 0);
}

fn door<S: Store>(i: usize, decoy: u8, records: S, failures: Failures) -> Door<S> {
    let local = Memory::default();
    local.swap(b"", None, Some(&[decoy; 32])).unwrap();
    Door::open(b"shop", vec![key(i, 0).1], Stretch::MIN, records, &local, failures).unwrap()
}

fn service(keys: Vec<SecretKey>, quota: Quota) -> Service {
    Service::new(b"shop", keys, quota, Quota::moves()).unwrap()
}

fn ask<S: Store>(d: &Door<S>) -> (Vec<u8>, Call) {
    let Ok(Step::Send(_, m, call)) = d.check(b"ann", b"pw", &mut SysRng) else { panic!() };
    (m, call)
}

const WRONG: [u8; FP_BYTES + DIGEST_BYTES] = [1; FP_BYTES + DIGEST_BYTES];

/// Reads or writes fail on demand.
#[derive(Default)]
struct Flaky(Memory, [AtomicBool; 2]);

impl Store for Flaky {
    fn get(&self, name: &[u8]) -> Result<Option<Vec<u8>>> {
        if self.1[0].load(SeqCst) { Err(Error::Storage) } else { self.0.get(name) }
    }
    fn swap(&self, name: &[u8], old: Option<&[u8]>, new: Option<&[u8]>) -> Result<()> {
        if self.1[1].load(SeqCst) { Err(Error::Storage) } else { self.0.swap(name, old, new) }
    }
}

fn contract(s: &impl Store) {
    let (a, b) = (Some(&b"a"[..]), Some(&b"b"[..]));
    let mut now = None;
    for (old, new) in [(a, b), (None, None), (None, a), (None, b), (b, None), (Some(b"aa"), b), (Some(b""), b), (a, b), (a, None), (b, None), (b, a)] {
        assert_eq!(s.swap(b"x", old, new), if old == now { Ok(()) } else { Err(Error::Conflict) });
        now = if old == now { new } else { now };
        assert_eq!((s.get(b"x").unwrap().as_deref(), s.get(b"y").unwrap()), (now, None));
    }
    // Of the writers that read one value, one wins.
    for round in 0..20 {
        let (old, start) = (s.get(b"z").unwrap(), Barrier::new(4));
        let write = || (start.wait(), s.swap(b"z", old.as_deref(), Some(&[round]))).1;
        let all = std::thread::scope(|t| [0; 4].map(|_| t.spawn(write)).map(|h| h.join().unwrap()));
        assert_eq!([Ok(()), Err(Error::Conflict)].map(|r| all.iter().filter(|x| **x == r).count()), [1, 3]);
    }
}

#[test]
fn every_store_compares() {
    let dir = std::env::temp_dir().join(format!("pw-contract-{}", std::process::id()));
    let d = Arc::new(Directory::create(dir.clone()).unwrap());
    contract(&Memory::default());
    contract(&d);
    // A file that cannot be read is no missing record, and a missing record costs the read of another file.
    for f in std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_none()) {
        std::fs::remove_file(&f).and_then(|()| std::fs::create_dir(&f)).unwrap();
    }
    assert_eq!([d.get(b"z"), d.get(b"y")], [Err(Error::Storage), Err(Error::Storage)]);
    assert_eq!(d.swap(b"z", None, None), Err(Error::Storage));
    // Nor is any record missing from a directory that was removed or emptied.
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(d.get(b"z") == Err(Error::Storage) && d.values().is_err());
    std::fs::create_dir(&dir).unwrap();
    assert!(d.get(b"z") == Err(Error::Storage) && d.values().is_err());
    std::fs::remove_dir(dir).unwrap();
}

#[test]
fn no_verdict_without_the_ledger() {
    for side in 0..2 {
        let ledger = Arc::new(Flaky::default());
        let d = door(0, 3, Memory::default(), Failures::new(ledger.clone()));
        let call = ask(&d).1;
        ledger.0.swap(b"failures", ledger.0.get(b"failures").unwrap().as_deref(), None).unwrap();
        ledger.1[side].store(true, SeqCst);
        assert_eq!(d.check(b"ann", b"pw", &mut SysRng).err(), Some(Error::Storage));
        assert_eq!(d.resume(call, Ok(WRONG.into()), &mut SysRng).err(), Some(Error::Storage));
    }
}

#[test]
fn no_verdict_without_the_records() {
    let s = service(vec![key(0, 0).0], Quota::accounts());
    let d = door(0, 3, Flaky::default(), Failures::in_memory());
    let end = |first| d.finish(first, |r, m| s.answer(r, m), &mut SysRng).err();
    assert_eq!(end(d.enrol(b"ann", b"pw", &mut SysRng).unwrap()), None);
    let calls = [d.check(b"ann", b"pw", &mut SysRng), d.reset(b"ann", b"new", &mut SysRng)];
    for (call, fails) in calls.into_iter().zip(&d.records().1) {
        fails.store(true, SeqCst);
        assert_eq!(end(call.unwrap()), Some(Error::Storage));
        assert_eq!(d.check(b"ann", b"pw", &mut SysRng).is_ok(), !d.records().1[0].load(SeqCst));
        fails.store(false, SeqCst);
    }
}

#[test]
fn a_clock_set_back_forgives_nothing() {
    static NOW: AtomicU64 = AtomicU64::new(1 << 40);
    let d = door(0, 3, Memory::default(), Failures::in_memory().with_rate(Rate { burst: 1, every_ms: 60_000 }, || NOW.load(SeqCst)));
    assert_eq!(d.resume(ask(&d).1, Ok(WRONG.into()), &mut SysRng).err(), Some(Error::BadServer));
    NOW.fetch_sub(3_600_000, SeqCst);
    assert_eq!(d.check(b"ann", b"pw", &mut SysRng).err(), Some(Error::Halted(3660)));
}

/// The numbers from `clamped` in lean/Sylvanite/Witness/PwLibrary.lean. A map would give 108000 seconds.
#[test]
fn a_clock_set_back_by_a_day_forgives_a_day() {
    static NOW: AtomicU64 = AtomicU64::new(172_800_000);
    let d = door(0, 3, Memory::default(), Failures::in_memory().with_rate(Rate { burst: 4, every_ms: 21_600_000 }, || NOW.load(SeqCst)));
    for _ in 0..4 {
        assert_eq!(d.resume(ask(&d).1, Ok(WRONG.into()), &mut SysRng).err(), Some(Error::BadServer));
    }
    NOW.fetch_sub(86_400_000, SeqCst);
    assert_eq!(d.check(b"ann", b"pw", &mut SysRng).err(), Some(Error::Halted(21_600)));
}

#[test]
fn imports() {
    let phc = "$argon2id$v=19$m=256,t=2,p=2$c29tZXNhbHQ$bQk8UB/VmZZF4Oo79iDXuL5/0ttZwg2f/5U52iv1cDc";
    let (s, records) = (service(vec![key(0, 0).0], Quota::accounts()), Arc::new(Memory::default()));
    let open = |decoy| door(0, decoy, records.clone(), Failures::in_memory().with_rate(Rate { burst: 1, every_ms: 1000 }, || 0)).with_imports(Stretch::MIN);
    let (thief, d) = (open(4), open(3));
    let run = |d: &Door<_>, first: Result<Step>| d.finish(first?, |r, m| s.answer(r, m), &mut SysRng).map(drop);
    let check = |name| run(&d, d.check(name, b"password", &mut SysRng));
    let stored = |name| records.get(name).unwrap().unwrap();
    // An import opens only under the secret, the name and the settings with which it was made.
    run(&thief, thief.import(b"ann", phc, &mut SysRng)).unwrap();
    run(&d, d.import(b"bob", &phc.replace("t=2", "t=3"), &mut SysRng)).unwrap();
    run(&d, d.import(b"eve", phc, &mut SysRng)).unwrap();
    records.swap(b"bob", Some(&stored(b"bob")), Some(&[&stored(b"ann")[..23], &stored(b"bob")[23..]].concat())).unwrap();
    records.swap(b"eva", None, Some(&stored(b"eve"))).unwrap();
    assert_eq!([check(b"ann"), check(b"bob"), check(b"eva"), check(b"eve")], [Err(Error::Denied), Err(Error::Denied), Err(Error::Denied), Ok(())]);
    // Other names cost an old hash too, whose memory is erased, and none is computed once the door has halted.
    let hashes = |name| (LARGE.set([0; 2]), d.check(name, b"password", &mut SysRng).err(), LARGE.get());
    assert_eq!([hashes(b"eve"), hashes(b"joe")], [((), None, [1, 0]); 2]);
    assert_eq!(d.resume(ask(&d).1, Ok(WRONG.into()), &mut SysRng).err(), Some(Error::BadServer));
    assert_eq!(hashes(b"joe"), ((), Some(Error::Halted(1)), [0, 0]));
}

const FAULT: Error = Error::Oprf(sylvanite::Error::Fault);

/// A service that runs f when a call has taken its keys.
fn meanwhile(keys: Vec<SecretKey>, f: impl Fn(&Service) + Send + Sync + 'static) -> Arc<Service> {
    Arc::new_cyclic(|me| {
        let me = me.clone();
        service(keys, Quota::accounts().with_clock(move || (f(&me.upgrade().unwrap()), 0).1))
    })
}

#[test]
fn a_fault_stops_the_service() {
    let message = |i| ask(&door(i, 3, Memory::default(), Failures::in_memory())).0;
    // The other key meets a fault while an answer is under way. Later calls do not start, and new keys are refused.
    let (other, m, calls) = (key(1, 1).0, message(1), Arc::new(AtomicU64::new(0)));
    let (twin, n) = (service(vec![other.clone()], Quota::accounts()), calls.clone());
    let s = meanwhile(vec![key(0, 0).0, other], move |_| {
        n.fetch_add(1, SeqCst);
        flip(1);
        assert_eq!(twin.answer(Route::Evaluate, &m), Err(FAULT));
    });
    assert_eq!([0, 1].map(|_| s.answer(Route::Evaluate, &message(0))), [Err(FAULT), Err(FAULT)]);
    assert_eq!((calls.load(SeqCst), s.set_keys(vec![key(0, 0).0])), (1, Err(FAULT)));
    // The key that meets the fault has just left the list.
    let s = meanwhile(vec![key(1, 2).0], |s| {
        flip(2);
        s.set_keys(vec![key(0, 0).0]).unwrap();
    });
    assert_eq!((s.answer(Route::Evaluate, &message(1)), s.faulted()), (Err(FAULT), true));
}
