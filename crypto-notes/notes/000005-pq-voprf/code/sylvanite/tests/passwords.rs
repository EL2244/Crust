use sylvanite_core::params::{DIGEST_BYTES, FP_BYTES, HW};
use sylvanite_core::params::REF_LEN;
use getrandom::SysRng;
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Mutex, OnceLock};
use sylvanite::{Coins, P192T, V192, V192T};
use sylvanite::passwords::*;
use sylvanite_core::xof::shake256;

#[path = "../examples/hardening_client.rs"]
mod client;
#[path = "../examples/hardening_server.rs"]
#[allow(dead_code)]
mod server;

type Records = Arc<Memory>;

/// The same name gives the same key: "P192T a", "V192T b" and so on.
fn key(name: &str) -> (SecretKey, Key) {
    fn make<S: sylvanite::Single>() -> (Vec<u8>, Vec<u8>) {
        let (sk, pk) = SecretKey::generate::<S>(&mut SysRng).unwrap();
        (sk.to_bytes().to_vec(), Key::validate::<S>(&pk, sk.key_ref()).unwrap().to_stored())
    }
    static KEYS: OnceLock<Mutex<HashMap<String, (Vec<u8>, Vec<u8>)>>> = OnceLock::new();
    let mut keys = KEYS.get_or_init(Default::default).lock().unwrap();
    let (sk, pk) = keys.entry(name.into()).or_insert_with(if name.starts_with('P') { make::<P192T> } else { make::<V192T> });
    (SecretKey::from_bytes(sk).unwrap(), Key::from_stored(pk).unwrap())
}

/// On a clock that stands still.
fn quota(burst: u64) -> Quota {
    Quota::new([Rate { burst, every_ms: 1000 }; 2], 100).with_clock(|| 0)
}

/// A ledger that these tests do not empty.
fn roomy() -> Failures {
    Failures::in_memory().with_rate(Rate { burst: 1 << 30, every_ms: 1 }, || 0)
}

fn service(names: &[&str], burst: u64) -> Service {
    Service::new(b"shop", keys(names).0, quota(burst), Quota::moves()).unwrap()
}

fn counted(names: &[&str], records: Records, failures: Failures) -> Door<Records> {
    let local = Memory::default();
    local.swap(b"", None, Some(&[3; 32])).unwrap();
    Door::open(b"shop", keys(names).1, Stretch::MIN, records, &local, failures).unwrap()
}

fn door(names: &[&str], records: Records) -> (Service, Door<Records>) {
    (service(names, 100), counted(names, records, roomy()))
}

fn fresh(names: &[&str], burst: u64) -> (Service, Door<Records>) {
    (service(names, burst), counted(names, Records::default(), roomy()))
}

/// The result, with the renewal done at once, and the messages that the service saw.
fn visit(s: &Service, d: &Door<Records>, first: Result<Step>) -> (Result<Secret>, Vec<Vec<u8>>) {
    let mut seen = Vec::new();
    let mut service = |route, message: &[u8]| {
        seen.push(message.to_vec());
        s.answer(route, message)
    };
    let done = first.and_then(|f| match d.finish(f, &mut service, &mut SysRng)? {
        (_, Some(n)) => Ok(d.finish(d.renew(n, &mut SysRng)?, &mut service, &mut SysRng)?.0),
        (k, None) => Ok(k),
    });
    (done, seen)
}

fn enrol(s: &Service, d: &Door<Records>, user: &[u8], pw: &[u8]) -> Secret {
    visit(s, d, d.enrol(user, pw, &mut SysRng)).0.unwrap()
}

fn check(s: &Service, d: &Door<Records>, user: &[u8], pw: &[u8]) -> Result<Secret> {
    visit(s, d, d.check(user, pw, &mut SysRng)).0
}

fn sent(first: Result<Step>) -> (Vec<u8>, Call) {
    let Ok(Step::Send(_, message, call)) = first else { panic!("nothing to send") };
    (message, call)
}

fn ask(d: &Door<Records>, user: &[u8], pw: &[u8]) -> (Vec<u8>, Call) {
    sent(d.check(user, pw, &mut SysRng))
}

fn unhex(x: &str) -> Vec<u8> {
    (0..x.len() / 2).map(|i| u8::from_str_radix(&x[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn put(d: &Door<Records>, user: &[u8], record: &[u8]) {
    d.records().swap(user, d.records().get(user).unwrap().as_deref(), Some(record)).unwrap();
}

fn keys(names: &[&str]) -> (Vec<SecretKey>, Vec<Key>) {
    names.iter().map(|n| key(n)).unzip()
}

#[test]
fn stretch_limits() {
    assert!(Stretch::new(1 << 21, 1, 4).is_ok() && Stretch::new(19 << 10, 2, 1).is_ok());
    for (m, t, p) in [
        (8, 100000, 1),
        (19 << 10, 1, 1),
        (1 << 22, 1, 1),
        (1 << 21, 3, 1),
        (1 << 16, 3, 0),
        (1 << 16, 0, 1),
    ] {
        assert!(Stretch::new(m, t, p).is_err());
    }
}

#[test]
fn the_door_checks_moves_and_changes() {
    let r = &mut SysRng;
    let (s, d) = door(&["P192T a"], Records::default());
    let (key, seen) = visit(&s, &d, d.enrol(b"ann", b"pw", r));
    let (key, handle) = (key.unwrap(), seen[0][..32].to_vec());
    assert_eq!(d.enrol(b"ann", b"x", r).err(), Some(Error::Conflict));
    assert_eq!(d.check(b"ann", &vec![0; 1 << 20], r).err(), Some(Error::Malformed));
    // A try at the web server shows the name's handle, and a name without a record has one of its own.
    let (no, seen) = visit(&s, &d, d.check(b"ann", b"junk", r));
    assert!(no == Err(Error::Denied) && seen[0][..32] == handle);
    let unknown = visit(&s, &d, d.check(b"bob", b"pw", r));
    assert!(unknown.0 == Err(Error::Denied) && unknown.1[0][..32] == visit(&s, &d, d.check(b"bob", b"x", r)).1[0][..32]);
    // A move may wait or be dropped, and keeps the handle.
    let (s, d) = door(&["P192T b", "P192T a"], d.records().clone());
    let (got, left) = d.finish(d.check(b"ann", b"pw", r).unwrap(), |_, m| s.answer(Route::Evaluate, m), r).unwrap();
    assert!(got == key && left.is_some());
    let (got, seen) = visit(&s, &d, d.check(b"ann", b"pw", r));
    assert!(got == Ok(key.clone()) && seen.len() == 2 && seen[1][..32] == handle);
    assert_eq!(visit(&s, &d, d.check(b"ann", b"pw", r)).1.len(), 1);
    // Of two changes from one record, the later one fails.
    let (a, b) = (d.change(b"ann", b"pw", b"one", r), d.change(b"ann", b"pw", b"two", r));
    let (got, seen) = visit(&s, &d, a);
    let handle = seen[1][..32].to_vec();
    assert_eq!(got, Ok(key.clone()));
    assert_eq!(visit(&s, &d, b).0, Err(Error::Conflict));
    assert_eq!(visit(&s, &d, d.check(b"ann", b"one", r)).0, Ok(key));
    // An error of the service is no verdict.
    for e in [Error::Unreachable, Error::Denied, Error::UnknownKey] {
        let lost = d.finish(d.check(b"ann", b"one", r).unwrap(), |_, _| Err(e), r);
        assert_eq!(lost.err(), Some(if e == Error::UnknownKey { e } else { Error::Unreachable }));
    }
    // Under a retired key a record is checked under its own handle. A damaged one sends nothing.
    let (s, d) = door(&["P192T a"], d.records().clone());
    let (retired, seen) = visit(&s, &d, d.check(b"ann", b"one", r));
    assert!(retired == Err(Error::Denied) && seen.len() == 1 && seen[0][..32] == handle);
    d.records().swap(b"eve", None, Some(b"junk")).unwrap();
    assert_eq!(d.check(b"eve", b"pw", r).err(), Some(Error::Storage));
    // The decoy secret is made once for its store.
    let local = Memory::default();
    let open = || Door::open(b"shop", keys(&["P192T a"]).1, Stretch::MIN, Records::default(), &local, roomy());
    assert_eq!(open().err(), Some(Error::Storage));
    assert_eq!([0, 1].map(|_| init(&local, &mut SysRng)), [Ok(()), Err(Error::Conflict)]);
    let same = std::sync::Arc::new(Memory::default());
    init(&same, &mut SysRng).unwrap();
    assert!(Door::open(b"shop", keys(&["P192T a"]).1, Stretch::MIN, same.clone(), &same, roomy()).is_err());
    let (a, b) = (open().unwrap(), open().unwrap());
    assert_eq!(visit(&s, &a, a.check(b"bob", b"x", r)).1[0][..32], visit(&s, &b, b.check(b"bob", b"y", r)).1[0][..32]);
}

#[test]
fn the_door_keeps_its_word() {
    let r = &mut SysRng;
    let opens = |s: &Service, d: &Door<Records>, pw: &[u8]| visit(s, d, d.check(b"ann", pw, &mut SysRng)).0.is_ok();
    let (s, d) = door(&["V192T a"], Records::default());
    visit(&s, &d, d.enrol(b"ann", b"pw", r)).0.unwrap();
    visit(&s, &d, d.enrol(b"bob", b"pw", r)).0.unwrap();
    // A check that began before a change or a deletion does not pass after it.
    let (ann, bob) = (d.check(b"ann", b"pw", r), d.check(b"bob", b"pw", r));
    visit(&s, &d, d.change(b"ann", b"pw", b"one", r)).0.unwrap();
    d.records().swap(b"bob", d.records().get(b"bob").unwrap().as_deref(), None).unwrap();
    assert_eq!([visit(&s, &d, ann).0, visit(&s, &d, bob).0], [Err(Error::Conflict), Err(Error::Conflict)]);
    // A change that the service refuses is reported as failed, and leaves the old password in force.
    for e in [Error::Limited(5), Error::Unreachable] {
        let mut n = 0;
        let refusing = |_, m: &[u8]| {
            n += 1;
            if n == 2 { Err(e) } else { s.answer(Route::Evaluate, m) }
        };
        assert_eq!(d.finish(d.change(b"ann", b"one", b"two", r).unwrap(), refusing, r).err(), Some(e));
        assert!(opens(&s, &d, b"one") && !opens(&s, &d, b"two"));
    }
    // A move and a change race: whichever is stored second fails, and a change that is reported holds.
    let (s, d) = door(&["V192T b", "V192T a"], d.records().clone());
    let post = |_, m: &[u8]| s.answer(Route::Evaluate, m);
    let moving = |r: &mut SysRng| d.finish(d.check(b"ann", b"one", r).unwrap(), post, r).unwrap().1.unwrap();
    let (first, second) = (moving(r), moving(r));
    let Step::Send(_, m, call) = d.change(b"ann", b"one", b"two", r).unwrap() else { panic!() };
    let Step::Changing(change) = d.resume(call, post(Route::Evaluate, &m), r).unwrap() else { panic!() };
    visit(&s, &d, d.renew(first, r)).0.unwrap();
    assert_eq!(visit(&s, &d, d.renew(change, r)).0, Err(Error::Conflict));
    visit(&s, &d, d.change(b"ann", b"one", b"two", r)).0.unwrap();
    assert_eq!(visit(&s, &d, d.renew(second, r)).0, Err(Error::Conflict));
    assert!(opens(&s, &d, b"two") && !opens(&s, &d, b"one"));
    // Two web servers that differ move a record to and fro under one handle.
    let (s, mut d) = door(&["V192T a", "V192T b"], d.records().clone());
    let mut handles = Vec::new();
    for names in [["V192T a", "V192T b"], ["V192T b", "V192T a"], ["V192T a", "V192T b"]] {
        d = door(&names, d.records().clone()).1;
        let seen = visit(&s, &d, d.check(b"ann", b"two", r)).1;
        assert_eq!(seen.len(), 2);
        handles.extend(seen.iter().map(|m| m[..32].to_vec()));
    }
    assert!(handles.iter().all(|h| *h == handles[0]));
    // A key that the service has dropped is named.
    assert_eq!(visit(&service(&["V192T b"], 9), &d, d.check(b"ann", b"two", r)).0, Err(Error::UnknownKey));
    // A stranded account gets the verdict of a wrong password, but only it is counted for the operator.
    assert_eq!((visit(&s, &d, d.check(b"ann", b"one", r)).0, d.retired()), (Err(Error::Denied), 0));
    let (s, d) = door(&["V192T b"], d.records().clone());
    assert_eq!(visit(&s, &d, d.check(b"ann", b"two", r)).0, Err(Error::Denied));
    assert_eq!(d.retired(), 1);
}

#[test]
fn concurrent_requests_stay_within_the_quota() {
    let (s, w) = fresh(&["P192T a"], 3);
    let msgs: Vec<_> = (0..8)
        .map(|_| ask(&w, b"eve", b"pw").0)
        .collect();
    let ok = std::thread::scope(|t| {
        let all: Vec<_> = msgs
            .iter()
            .map(|m| t.spawn(|| s.answer(Route::Evaluate, m).is_ok()))
            .collect();
        all.into_iter()
            .filter_map(|h| h.join().unwrap().then_some(()))
            .count()
    });
    assert_eq!(ok, 3);
}

#[test]
fn copies_at_once_count_once() {
    let (s, w) = fresh(&["P192T a"], 2);
    let msg = ask(&w, b"eve", b"pw").0;
    std::thread::scope(|t| (0..12).for_each(|_| drop(t.spawn(|| s.answer(Route::Evaluate, &msg)))));
    assert_eq!(check(&s, &w, b"eve", b"pw"), Err(Error::Denied));
}

/// A reproducible byte stream.
struct Fixed(u64);

impl sylvanite::vectors::Unmixed for Fixed {}
impl Coins for Fixed {
    fn coins(&mut self, out: &mut [u8]) -> std::result::Result<(), sylvanite::Error> {
        self.0 += 1;
        shake256(&self.0.to_le_bytes(), out);
        Ok(())
    }
}

/// Changes bytes of a valid message and of stored keys, half of the time in the first 128. Nothing may panic, and no changed
/// message may be answered.
#[test]
fn mutated_messages() {
    let (service, web) = fresh(&["P192T a"], 1 << 20);
    let (sk, pk) = (key("V192T a").0, key("P192T a").1);
    let cases: [(&[u8], &dyn Fn(&[u8]) -> bool); 3] = [
        (&sent(web.enrol(b"a", b"", &mut SysRng)).0, &|m| {
            service.answer(Route::Evaluate, m).is_err()
        }),
        (&sk.to_bytes(), &|m| SecretKey::from_bytes(m).is_err()),
        (&pk.to_stored(), &|m| Key::from_stored(m).is_err()),
    ];
    let mut rng = Fixed(0);
    for (i, (valid, refused)) in cases.iter().enumerate() {
        assert!(!refused(valid));
        for _ in 0..300 {
            let mut x = [0; HW];
            rng.coins(&mut x).unwrap();
            let at = u32::from_le_bytes(x[..4].try_into().unwrap()) as usize;
            let at = at
                % if x[4] & 1 == 0 {
                    valid.len().min(128)
                } else {
                    valid.len()
                };
            let mut m = valid.to_vec();
            match x[4] >> 1 & 3 {
                0 => m.truncate(at),
                1 => m.insert(at, x[5]),
                2 => drop(m.remove(at)),
                _ => m[at] ^= x[5] | 1,
            }
            // The first of two requests is a message too.
            let first = i == 0 && m.len() == 37 + REF_LEN + u32::from_be_bytes(valid[33 + REF_LEN..][..4].try_into().unwrap()) as usize;
            assert!(refused(&m) || first, "case {i}, byte {at}");
        }
    }
}

/// Keys that are returned, moved and dropped leave no copy in the frames of the callers.
#[test]
fn secrets_leave_no_copy() {
    const SPAN: usize = 1 << 20;
    #[inline(never)]
    fn paint() -> *const u64 {
        std::hint::black_box(&mut [0u64; SPAN / 8]).as_ptr()
    }
    #[inline(never)]
    fn copies(f: &dyn Fn() -> Secret) -> usize {
        let (top, low) = (0u64, paint());
        let secret = std::hint::black_box(f)();
        let words = (std::hint::black_box(&raw const top) as usize - low as usize) / 8;
        // Reads dead stack, which is mapped.
        let word = |i: usize| unsafe { low.add(i).read_volatile() }.to_le_bytes();
        (0..words)
            .filter(|&i| secret.windows(8).any(|w| w == word(i)))
            .count()
    }
    let run = || {
        let (s, w) = fresh(&["P192T a"], 100);
        assert_eq!(copies(&|| enrol(&s, &w, b"ann", b"pw")), 0);
        assert_eq!(
            copies(&|| check(&s, &w, b"ann", b"pw").unwrap().clone()),
            0
        );
    };
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap()
}


#[test]
fn weak_settings_are_refused() {
    assert!(SecretKey::generate::<V192>(&mut SysRng).is_err());
    let open = |keys, decoy: &[u8]| {
        let local = Memory::default();
        local.swap(b"", None, Some(decoy)).unwrap();
        Door::open(b"shop", keys, Stretch::MIN, Memory::default(), &local, roomy()).is_ok()
    };
    assert!(open(keys(&["P192T a"]).1, &[1; 32]) && !open(keys(&["P192T a"]).1, &[0; 32]) && !open(vec![], &[1; 32]));
    let twice = ["P192T a", "P192T a"];
    assert!(!open(keys(&twice).1, &[1; 32]) && Service::new(b"shop", keys(&twice).0, quota(1), quota(1)).is_err());
    let (s, d) = fresh(&["P192T a"], 1);
    assert!(s.set_keys(keys(&twice).0).is_err() && d.set_keys(keys(&twice).1, Stretch::MIN).is_err());
    let (sk, pk) = SecretKey::generate::<P192T>(&mut SysRng).unwrap();
    assert_eq!(Key::validate::<V192T>(&pk, sk.key_ref()).err(), Some(Error::UnknownKey));
}

#[test]
fn round_trip() {
    for suite in ["P192T a", "V192T a"] {
        let (s, w) = fresh(&[suite], 100);
        let secret = enrol(&s, &w, b"ann", b"pw");
        let rec = w.records().get(b"ann").unwrap().unwrap();
        assert_eq!(check(&s, &w, b"ann", b"pw"), Ok(secret));
        assert_eq!(check(&s, &w, b"ann", b"pW"), Err(Error::Denied));
        assert_eq!(check(&s, &w, b"bob", b"pw"), Err(Error::Denied));
        put(&w, b"bob", &rec);
        assert_eq!(check(&s, &w, b"bob", b"pw"), Err(Error::Denied));
        for i in [60, rec.len() - 100, rec.len() - 60, rec.len() - 1] {
            let mut bad = rec.clone();
            bad[i] ^= 1;
            put(&w, b"ann", &bad);
            assert!(check(&s, &w, b"ann", b"pw").is_err());
        }
    }
}

#[test]
fn keys_and_costs_change_in_place() {
    let (s, w) = fresh(&["P192T a"], 100);
    let secrets = [b"ann", b"bob"].map(|u| enrol(&s, &w, u, b"pw"));
    let held = ask(&w, b"ann", b"pw");
    let under = |user: &[u8]| key_of(&w.records().get(user).unwrap().unwrap()).unwrap();
    let (sk, pk) = keys(&["V192T a", "P192T a"]);
    s.set_keys(sk.clone()).unwrap();
    w.set_keys(pk.clone(), Stretch::MIN).unwrap();
    assert!(matches!(w.resume(held.1, s.answer(Route::Evaluate, &held.0), &mut SysRng), Ok(Step::Done(_))));
    assert_eq!(check(&s, &w, b"ann", b"pw").as_ref(), Ok(&secrets[0]));
    assert_eq!([under(b"ann"), under(b"bob")], [pk[0].key_ref(), pk[1].key_ref()]);
    w.set_keys(pk[..1].to_vec(), Stretch::new(19 << 10, 3, 1).unwrap()).unwrap();
    s.set_keys(sk[..1].to_vec()).unwrap();
    assert_eq!([0, 1].map(|_| visit(&s, &w, w.check(b"ann", b"pw", &mut SysRng)).1.len()), [2, 1]);
    // The idle account is reset, unless its record changes meanwhile.
    assert_eq!((check(&s, &w, b"bob", b"pw"), w.retired()), (Err(Error::Denied), 1));
    let (first, second) = (w.reset(b"bob", b"one", &mut SysRng), w.reset(b"bob", b"two", &mut SysRng));
    let new = visit(&s, &w, first).0.unwrap();
    assert_eq!(visit(&s, &w, second).0, Err(Error::Conflict));
    assert!(new != secrets[1] && check(&s, &w, b"bob", b"one") == Ok(new));
    let late = w.reset(b"bob", b"three", &mut SysRng);
    w.records().swap(b"bob", w.records().get(b"bob").unwrap().as_deref(), None).unwrap();
    assert_eq!((visit(&s, &w, late).0, w.reset(b"", b"x", &mut SysRng).err()), (Err(Error::Conflict), Some(Error::Malformed)));
    assert_eq!(w.reset(b"bob", b"x", &mut SysRng).err(), Some(Error::Denied));
    // Nothing is written under a key that has left.
    s.set_keys(sk).unwrap();
    let late = w.change(b"ann", b"pw", b"new", &mut SysRng).unwrap();
    let mut n = 0;
    let withdrawing = |route, message: &[u8]| {
        n += 1;
        if n == 2 {
            w.set_keys(pk[1..].to_vec(), Stretch::MIN).unwrap();
        }
        s.answer(route, message)
    };
    let before = w.records().get(b"ann");
    assert_eq!((w.finish(late, withdrawing, &mut SysRng).err(), w.records().get(b"ann")), (Some(Error::Storage), before));
}

#[test]
fn imported_hashes_open_and_move() {
    // From the reference implementation, for "password".
    let phc = "$argon2id$v=19$m=256,t=2,p=2$c29tZXNhbHQ$bQk8UB/VmZZF4Oo79iDXuL5/0ttZwg2f/5U52iv1cDc";
    let r = &mut SysRng;
    let (s, off) = door(&["P192T a"], Records::default());
    let w = door(&["P192T a"], off.records().clone()).1.with_imports(Stretch::MIN);
    let stored = |user: &[u8]| w.records().get(user).unwrap().unwrap();
    let first = [b"ann", b"bob", b"eve"].map(|u| visit(&s, &w, w.import(u, phc, r)).0.unwrap());
    assert_eq!(w.import(b"ann", phc, r).err(), Some(Error::Conflict));
    assert_eq!(off.import(b"x", phc, r).err(), Some(Error::Malformed));
    assert_eq!((check(&s, &off, b"ann", b"password"), off.retired()), (Err(Error::Denied), 1));
    assert!(is_imported(&stored(b"ann")) && key_of(&stored(b"ann")).unwrap() == key("P192T a").1.key_ref());
    let hash = unhex("6d093c501fd5999645e0ea3bf620d7b8be7fd2db59c20d9fff9539da2bf57037");
    assert!(!stored(b"ann").windows(6).any(|w| w == &hash[..6]));
    assert_eq!(check(&s, &w, b"ann", b"passwore"), Err(Error::Denied));
    // Settings in front of a record that was enrolled at the web server open nothing.
    enrol(&s, &w, b"joe", &hash);
    put(&w, b"joe", &[&stored(b"ann")[..23], &stored(b"joe")].concat());
    assert_eq!(check(&s, &w, b"joe", b"password"), Err(Error::Denied));
    // The first pass enrols the password with a new key, and loses against a change.
    let (m, call) = ask(&w, b"ann", b"password");
    let Ok(Step::Changing(late)) = w.resume(call, s.answer(Route::Evaluate, &m), r) else { panic!() };
    let new = visit(&s, &w, w.change(b"ann", b"password", b"new", r)).0.unwrap();
    assert_eq!(visit(&s, &w, w.renew(late, r)).0, Err(Error::Conflict));
    assert!(!is_imported(&stored(b"ann")) && new != first[0] && check(&s, &w, b"ann", b"new") == Ok(new));
    // It takes the current key.
    let (sk, pk) = keys(&["V192T a", "P192T a"]);
    s.set_keys(sk).unwrap();
    w.set_keys(pk.clone(), Stretch::MIN).unwrap();
    assert_eq!(check(&s, &w, b"bob", b"password").unwrap(), check(&s, &w, b"bob", b"password").unwrap());
    assert!(!is_imported(&stored(b"bob")) && key_of(&stored(b"bob")).unwrap() == pk[0].key_ref());
    // Settings beyond the limits are not run.
    let mut bad = stored(b"eve");
    bad[2] = 1;
    put(&w, b"eve", &bad);
    assert_eq!((check(&s, &w, b"eve", b"password"), w.retired()), (Err(Error::Denied), 1));
    for (a, b) in [("id$", "i$"), ("=19", "=16"), ("256", "19457"), ("t=2", "t=0"), ("t=2", "t=153"), ("p=2", "p=17"), ("p=2", "p=2,keyid=AA"),
        ("c29tZXNhbHQ", "c29t"), ("/0ttZwg2f/5U52iv1cDc", ""), ("cDc", "cDc="), ("cDc", "cDc$")] {
        assert_eq!(w.import(b"x", &phc.replace(a, b), r).err(), Some(Error::Malformed), "{b}");
    }
}

#[test]
fn a_drained_handle_still_moves() {
    let r = &mut SysRng;
    for reserve in [false, true] {
        let (s, d) = door(&["P192T a"], Records::default());
        let key = enrol(&s, &d, b"ann", b"pw");
        let both = ["P192T b", "P192T a"];
        let (s, d) = (service(&both, 3), door(&both, d.records().clone()).1);
        // A stranger leaves the one unit that the login takes.
        (0..2).for_each(|_| assert!(check(&s, &d, b"ann", b"junk").is_err()));
        let send = |route, m: &[u8]| s.answer(if reserve { route } else { Route::Evaluate }, m);
        let renewal = d.finish(d.check(b"ann", b"pw", r).unwrap(), send, r).unwrap().1.unwrap();
        assert_eq!(d.finish(d.renew(renewal, r).unwrap(), send, r).is_ok(), reserve);
        let (s2, d) = door(&["P192T b"], d.records().clone());
        assert_eq!(check(&s2, &d, b"ann", b"pw").ok(), reserve.then_some(key));
        // The reserve ends.
        if reserve {
            assert_eq!((0..9).filter(|_| s.answer(Route::Move, &ask(&d, b"ann", b"junk").0).is_ok()).count(), 4);
        }
    }
}

#[test]
fn junk_and_repeats_cost_nothing() {
    let (s, w) = fresh(&["P192T a"], 2);
    let msg = ask(&w, b"eve", b"pw").0;
    let other = Service::new(b"other", keys(&["P192T a"]).0, quota(2), quota(2)).unwrap();
    let mut bad = msg.clone();
    bad[5000] ^= 1;
    for _ in 0..3 {
        assert!(matches!(s.answer(Route::Evaluate, &bad), Err(Error::Oprf(_))));
        assert!(s.answer(Route::Evaluate, &msg[..200]).is_err());
        // The proof is bound to the tenant and the handle.
        assert!(other.answer(Route::Evaluate, &msg).is_err());
        assert!(matches!(s.answer(Route::Evaluate, &[&[!msg[0]], &msg[1..]].concat()), Err(Error::Oprf(_))));
    }
    let first = s.answer(Route::Evaluate, &msg).unwrap();
    (0..3).for_each(|_| assert_eq!(s.answer(Route::Evaluate, &msg).unwrap(), first));
    assert_eq!(check(&s, &w, b"eve", b"a"), Err(Error::Denied));
    assert_eq!(check(&s, &w, b"eve", b"b"), Err(Error::Limited(1)));
}

#[test]
fn a_wrong_answer_is_noticed() {
    // The answer to a different request.
    for (suite, at_check) in [("P192T a", Error::Denied), ("V192T a", Error::BadServer)] {
        let (s, w) = fresh(&[suite], 100);
        enrol(&s, &w, b"ann", b"pw");
        let wrong = s.answer(Route::Evaluate, &ask(&w, b"ann", b"pw").0).unwrap();
        assert_eq!(w.resume(ask(&w, b"ann", b"pw").1, Ok(wrong.clone()), &mut SysRng).err(), Some(at_check));
        let (msg, call) = sent(w.enrol(b"bob", b"pw", &mut SysRng));
        let mut answer = s.answer(Route::Evaluate, &msg).unwrap();
        answer[..wrong.len()].copy_from_slice(&wrong);
        assert_eq!(w.resume(call, Ok(answer), &mut SysRng).err(), Some(Error::BadServer));
    }
}

#[test]
fn an_invalid_request_does_not_hide_a_valid_one() {
    let (s, w) = fresh(&["P192T a"], 1);
    let ask = || ask(&w, b"eve", b"pw").0;
    let (one, mut both) = (ask(), ask());
    let mut bad = both[33 + REF_LEN..].to_vec();
    bad[5000] ^= 1;
    both.extend(bad);
    assert!(matches!(s.answer(Route::Evaluate, &both), Err(Error::Limited(_))));
    let s = service(&["P192T a"], 2);
    assert!(matches!(s.answer(Route::Evaluate, &both), Err(Error::Oprf(_))));
    s.answer(Route::Evaluate, &one).unwrap();
    assert!(matches!(s.answer(Route::Evaluate, &ask()), Err(Error::Limited(_))));
}

/// Feeds cut and padded messages to the parsers.
#[test]
fn bad_lengths() {
    let (service, web) = fresh(&["P192T a"], 1000);
    enrol(&service, &web, b"a", b"");
    let (msg, record) = (ask(&web, b"a", b"").0, web.records().get(b"a").unwrap().unwrap());
    let each = |m: &[u8], f: &dyn Fn(&[u8]) -> bool| {
        for n in [0, 1, 31, 33, 49, 60, 100, 1700, m.len() - 1, m.len() + 1] {
            assert!(f(&m.iter().copied().chain(std::iter::repeat(255)).take(n).collect::<Vec<_>>()), "{n}");
        }
    };
    each(&msg, &|m| service.answer(Route::Evaluate, m).is_err());
    each(&record, &|m| (put(&web, b"a", m), web.check(b"a", b"", &mut SysRng).is_err()).1);
    each(&[&[2, 40][..], &record].concat(), &|m| (put(&web, b"a", m), web.check(b"a", b"", &mut SysRng).is_err()).1);
}

#[test]
fn refused_answers_are_bounded() {
    static NOW: AtomicU64 = AtomicU64::new(1 << 40);
    const WAIT: u64 = 21_600_000;
    let dir = std::env::temp_dir().join(format!("pw-failures-{}", std::process::id()));
    assert!(Directory::open(dir.clone()).is_err(), "missing");
    drop(Directory::create(dir.clone()).unwrap());
    assert!(Directory::create(dir.clone()).is_err());
    let mode = |p: &str| std::os::unix::fs::MetadataExt::mode(&dir.join(p).metadata().unwrap()) & 0o777;
    assert_eq!((mode("."), mode("in-use.lock")), (0o700, 0o600));
    let chmod = |m| std::fs::set_permissions(&dir, std::os::unix::fs::PermissionsExt::from_mode(m)).unwrap();
    chmod(0o750);
    assert!(Directory::open(dir.clone()).is_err());
    chmod(0o700);
    let open = || {
        let failures = Failures::new(Directory::open(dir.clone()).unwrap());
        counted(&["V192T a"], Records::default(), failures.with_rate(Rate { burst: 4, every_ms: WAIT }, || NOW.load(Relaxed)))
    };
    let service = service(&["V192T a"], 100);
    let check = |web: &Door<Records>, junk: Option<usize>| {
        let send = |route, m: &[u8]| junk.map_or_else(|| service.answer(route, m), |n| Ok(vec![1; n]));
        web.check(b"ann", b"pw", &mut SysRng).and_then(|s| web.finish(s, send, &mut SysRng)).err().unwrap()
    };
    let (web, bad) = (open(), Some(FP_BYTES + DIGEST_BYTES));
    // An error page is no answer.
    for n in [0, 1, FP_BYTES + DIGEST_BYTES - 1, FP_BYTES + DIGEST_BYTES + 1, 2 * (FP_BYTES + DIGEST_BYTES), 600, 1 << 23] {
        assert_eq!(check(&web, Some(n)), Error::Unreachable);
    }
    (0..5).for_each(|_| assert_eq!(check(&web, None), Error::Denied));
    (0..4).for_each(|_| assert_eq!(check(&web, bad), Error::BadServer));
    drop(web);
    let web = open();
    assert_eq!(check(&web, None), Error::Halted(21_600));
    assert_eq!(web.stopped(), Some(21_600));
    NOW.fetch_add(WAIT, Relaxed);
    assert_eq!((check(&web, None), web.stopped()), (Error::Denied, None));
    let begun = ask(&web, b"ann", b"pw").1;
    assert_eq!(check(&web, bad), Error::BadServer);
    assert_eq!(check(&web, bad), Error::Halted(21_600));
    assert_eq!(web.resume(begun, Ok(vec![0; FP_BYTES + DIGEST_BYTES]), &mut SysRng).err(), Some(Error::Halted(21_600)));
    // A reading a year ahead costs one wait.
    NOW.fetch_add(365 * 86_400_000, Relaxed);
    assert_eq!(check(&web, bad), Error::BadServer);
    NOW.fetch_sub(365 * 86_400_000, Relaxed);
    assert_eq!(check(&web, None), Error::Halted(21_600));
    NOW.fetch_add(WAIT, Relaxed);
    assert_eq!(check(&web, None), Error::Denied);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_crowd_at_the_door_waits_and_is_not_refused() {
    let service = service(&["V192T a"], 100);
    let web = counted(&["V192T a"], Records::default(), Failures::in_memory()).with_slots(8);
    enrol(&service, &web, b"ann", b"pw");
    // Three units are lost, so that one is left for all; then wrong answers at once take that one only.
    for lost in 0..4 {
        std::thread::scope(|s| {
            for i in 0..12u8 {
                let (service, web) = (&service, &web);
                s.spawn(move || match i {
                    0 => assert!(check(service, web, b"ann", b"pw").is_ok()),
                    _ => assert_eq!(check(service, web, &[i], b"junk"), Err(Error::Denied)),
                });
            }
        });
        let calls: Vec<_> = (0..if lost < 3 { 1 } else { 12 }).map(|_| ask(&web, b"ann", b"pw").1).collect();
        let refused = AtomicU64::new(0);
        std::thread::scope(|s| {
            for call in calls {
                s.spawn(|| refused.fetch_add((web.resume(call, Ok(vec![1; FP_BYTES + DIGEST_BYTES]), &mut SysRng).err() == Some(Error::BadServer)) as u64, Relaxed));
            }
        });
        assert_eq!(refused.into_inner(), 1);
    }
}

#[test]
fn over_http() {
    let top = std::env::temp_dir().join(format!("pw-http-{}", std::process::id()));
    std::fs::create_dir(&top).unwrap();
    let (dir, site) = (top.join("service"), top.join("site"));
    let token = server::init(&dir).unwrap();
    // A copy stands for a restart: the threads of a server do not end.
    let start = |n: u32| {
        let copy = top.join(n.to_string());
        std::fs::create_dir(&copy).unwrap();
        std::fs::read_dir(&dir).unwrap().flatten().for_each(|f| _ = std::fs::copy(f.path(), copy.join(f.file_name())).unwrap());
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let (url, open) = (format!("http://{}", listener.local_addr().unwrap()), server::open(&copy, "shop").unwrap());
        assert!(server::open(&copy, "shop").is_err(), "in use");
        std::thread::spawn(move || open.serve(&copy, &listener, || ()));
        url
    };
    let call = |url: &str, verb, user, lines: &[&str]| client::call(verb, &site, url, &token, "shop", user, lines).map_err(|e| e.to_string());
    let one = server::rotate(&dir).unwrap();
    let url = start(1);
    client::init(&site).unwrap();
    assert!(client::trust(&site, &url, &[&one[..96]], false).unwrap_err().to_string().contains("does not serve"));
    client::trust(&site, &url, &[&one], false).unwrap();
    let key = call(&url, "enrol", "ann", &["pw"]).unwrap();
    call(&url, "enrol", "bob", &["pw"]).unwrap();
    assert_eq!(call(&url, "check", "ann", &["no"]), Err(Error::Denied.to_string()));
    assert_eq!(client::call("check", &site, &url, "x", "shop", "ann", &["pw"]).unwrap_err().to_string(), Error::Unreachable.to_string());
    let two = server::rotate(&dir).unwrap();
    let url = start(2);
    client::trust(&site, &url, &[&two, &one], false).unwrap();
    assert_eq!(call(&url, "check", "ann", &["pw"]).as_ref(), Ok(&key));
    assert_eq!(client::count(&site).unwrap(), [1, 1, 0]);
    assert!(client::trust(&site, &url, &[&two], false).is_err());
    client::trust(&site, &url, &[&two], true).unwrap();
    std::fs::remove_file(dir.join("1.secret")).unwrap();
    let url = start(3);
    assert_eq!((call(&url, "change", "ann", &["pw", "new"]), client::count(&site).unwrap()), (Ok(key), vec![1, 1]));
    // A damaged key is refused.
    let mut sk = std::fs::read(dir.join("2.secret")).unwrap();
    sk[14] ^= 1;
    std::fs::write(dir.join("2.secret"), sk).unwrap();
    assert!(server::open(&dir, "shop").is_err());
    std::fs::remove_dir_all(top).unwrap();
}
