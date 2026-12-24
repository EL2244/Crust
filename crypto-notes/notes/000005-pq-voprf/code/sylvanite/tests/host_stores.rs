//! Defaults, bounds and single rules of the token hosts, and faults in the table of spent tokens while a call runs.
mod common;
use common::Rng;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell as Slot, RefCell};
use std::os::unix::fs::PermissionsExt;
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};
use std::{collections::HashMap, io, rc::Rc};
use sylvanite::tokens::logic::auth::{Offer, write_offer};
use sylvanite::tokens::logic::directory::{Directory, Entry};
use sylvanite::tokens::logic::machine::{SHOW, WALLET};
use sylvanite::tokens::logic::{desk::LIFE, engine::SLACK};
use sylvanite::tokens::logic::message::Challenge;
use sylvanite::tokens::logic::spent::{Log, Spent};
use sylvanite::tokens::logic::{json::write_directory, sha256::sha256, table};
use sylvanite::tokens::{Error as E, *};
use sylvanite::{ClientError, Error, V192};
use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};

thread_local!(static FAULT: Slot<fn(&mut Spent)> = const { Slot::new(|_| ()) });

/// store.rs, compiled over an insert that is followed by a fault.
#[path = "../src/tokens"]
mod hit {
    pub use sylvanite::tokens::Error;
    pub mod logic {
        pub mod spent {
            pub use sylvanite::tokens::logic::spent::*;
            pub fn insert<D: Disk>(s: &mut Spent, d: &mut D, x: &[u8; 32], expires: u64, now: u64) -> Result<(), sylvanite::tokens::logic::error::Error> {
                let r = sylvanite::tokens::logic::spent::insert(s, d, x, expires, now);
                crate::FAULT.get()(s);
                r
            }
        }
    }
    #[allow(dead_code)]
    pub mod store;
}

thread_local!(static NEEDLE: Slot<([u8; 16], usize)> = const { Slot::new(([0; 16], 0)) });

/// Counts the blocks that hold the needle when this thread frees them.
struct Spy;

unsafe impl GlobalAlloc for Spy {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let (needle, n) = NEEDLE.get();
        let holds = needle != [0; 16] && unsafe { std::slice::from_raw_parts(p, l.size()) }.windows(16).any(|w| w == needle);
        NEEDLE.set((needle, n + holds as usize));
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static A: Spy = Spy;

fn freed<T>(byte: u8, x: T) -> usize {
    NEEDLE.set(([byte; 16], 0));
    drop(x);
    NEEDLE.replace(([0; 16], 0)).1
}

const DAY: u64 = 86400;
const NOON: u64 = 20000 * DAY + DAY / 2;
const BASE: &str = "https://issuer.example";

fn kind(name: &str) -> TokenType {
    TokenType::from_name(name).unwrap()
}

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("stores-{}-{name}", std::process::id()));
    _ = std::fs::remove_dir_all(&dir);
    dir
}

/// A call may add its nonce to its log, open that log, and drop logs that ended an hour ago; any other change stops the table.
#[test]
fn a_fault_during_a_call_stops_the_table() {
    use hit::store::{SpentMemory, SpentStore};
    fn add(s: &mut Spent, log: usize) {
        table::push(&mut s.logs[log].nonces, &[9; 32]);
    }
    fn empty(s: &mut Spent, log: usize, expires: u64) {
        s.logs[log] = Log { expires, nonces: table::new(s.key) };
    }
    // Log 0 ends at 1000, log 1 at 5000 and log 2 at 9000. The nonce is either new and bound for
    // log 1, or spent.
    let run = |fault: fn(&mut Spent), nonce, expires, now| {
        let m = SpentMemory::default();
        (0..3).for_each(|i| m.insert(&[i; 32], 1000 + 4000 * i as u64, 0).unwrap());
        FAULT.set(fault);
        let r = m.insert(&[nonce; 32], expires, now);
        FAULT.set(|_| ());
        assert!(r != Err(Error::Fault.into()) || m.insert(&[8; 32], 9000, now) == r);
        r
    };
    assert_eq!([run(|_| (), 7, 5000, 0), run(|_| (), 7, 7000, 4600), run(|_| (), 1, 5000, 4600)], [Ok(()), Ok(()), Err(E::Spent)]);
    let faults: [(fn(&mut Spent), u8, u64); 16] = [
        (|s| s.dropped = 1000, 7, 4599),
        (|s| s.dropped = 999, 7, 4599),
        (|s| s.dropped = 1001, 7, 8599),
        (|s| s.dropped = 0, 7, 4600),
        (|s| empty(s, 0, 0), 7, 4599),
        (|s| empty(s, 0, 5000), 7, 4599),
        (|s| empty(s, 0, 1), 7, 4600),
        (|s| add(s, 1), 7, 0),
        (|s| add(s, 1), 1, 0),
        (|s| add(s, 2), 7, 0),
        (|s| (s.logs[1].nonces.items.pop(), s.logs[1].nonces.hashes.pop(), s.logs[1].nonces.next.pop(), add(s, 2)).3, 7, 0),
        (|s| _ = s.logs[2].nonces.items.pop(), 7, 0),
        (|s| _ = s.logs[2].nonces.hashes.pop(), 7, 0),
        (|s| _ = s.logs[2].nonces.next.pop(), 7, 0),
        (|s| _ = s.logs.pop(), 7, 0),
        (|s| (0..2).for_each(|_| s.logs.push(Log { expires: 0, nonces: table::new(s.key) })), 7, 0),
    ];
    for (i, (fault, nonce, now)) in faults.into_iter().enumerate() {
        assert_eq!(run(fault, nonce, 5000, now), Err(Error::Fault.into()), "{i}");
    }
    assert!(!SpentMemory::default().stopped() && !Arc::new(SpentMemory::default()).stopped());
}

#[test]
fn a_store_without_its_lock_is_stopped() {
    use hit::store::{SpentFiles, SpentStore};
    let dir = scratch("lock");
    SpentFiles::create(&dir).unwrap();
    let s = SpentFiles::open(&dir).unwrap();
    FAULT.set(|_| panic!());
    assert!(std::panic::catch_unwind(|| s.insert(&[1; 32], 9, 0)).is_err());
    FAULT.set(|_| ());
    assert!(s.stopped() && s.insert(&[2; 32], 9, 0) == Err(Error::Fault.into()));
    drop(s);
    let s = Arc::new(SpentFiles::open(&dir).unwrap());
    std::fs::remove_file(dir.join("store")).unwrap();
    assert!(s.stopped() && s.insert(&[2; 32], 9, 0) == Err(E::Store));
    assert!(SpentFiles::open(&dir).is_err() && !dir.join("store").exists());
}

#[test]
fn directories_are_private() {
    let dir = scratch("private");
    SpentFiles::create(&dir).unwrap();
    assert_eq!(dir.metadata().unwrap().permissions().mode() & 0o777, 0o700);
    for bit in 0..6 {
        std::fs::set_permissions(&dir, PermissionsExt::from_mode(0o700 | 1 << bit)).unwrap();
        assert!(RecordFiles::open(&dir).is_err() && SpentFiles::open(&dir).is_err());
    }
}

#[test]
fn files_of_spent_tokens() {
    let dir = scratch("spent");
    SpentFiles::create(&dir).unwrap();
    let held = SpentFiles::open(&dir).unwrap();
    assert!(!held.stopped());
    // A process that is ending may hold the lock slightly longer.
    let began = Instant::now();
    assert!(SpentFiles::open(&dir).is_err() && began.elapsed() >= Duration::from_millis(100));
    std::thread::spawn(move || (std::thread::sleep(Duration::from_millis(30)), drop(held)));
    let s = SpentFiles::open(&dir).unwrap();
    // A log that is gone already counts as removed; one that cannot be removed stops the store.
    assert_eq!([s.insert(&[1; 32], 100, 0), s.insert(&[2; 32], 9000, 0)], [Ok(()); 2]);
    std::fs::remove_file(dir.join("100")).unwrap();
    assert!(s.insert(&[3; 32], 9000, 3700).is_ok() && !s.stopped());
    std::fs::remove_file(dir.join("9000")).unwrap();
    std::fs::create_dir(dir.join("9000")).unwrap();
    assert!(s.insert(&[4; 32], 20000, 12600) == Err(E::Store) && s.stopped());
    drop(s);
    std::fs::remove_dir(dir.join("9000")).unwrap();
    (1..=4096).for_each(|t| std::fs::write(dir.join(t.to_string()), []).unwrap());
    drop(SpentFiles::open(&dir).unwrap());
    std::fs::write(dir.join("4097"), []).unwrap();
    assert!(SpentFiles::open(&dir).is_err());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn files_of_records() {
    let dir = scratch("records");
    let (mut a, mut b) = (RecordFiles::open(&dir).unwrap(), RecordFiles::open(&dir).unwrap());
    a.update(b"x", b"1", &mut |old| old.is_empty()).unwrap();
    a.update(b"x", b"2", &mut |_| false).unwrap();
    assert_eq!((b.read(b"x").unwrap(), b.read(b"y").unwrap()), (b"1".to_vec(), vec![]));
    let name: String = sha256(b"x").iter().map(|x| format!("{x:02x}")).collect();
    assert!(dir.join(name).exists());
    // A visit waits only for the turn of its record.
    a.turn(Some(b"x"));
    let began = Instant::now();
    b.turn(Some(b"y"));
    assert!(began.elapsed() < Duration::from_secs(1));
    std::thread::spawn(move || (std::thread::sleep(Duration::from_millis(300)), a.turn(None), std::thread::sleep(Duration::from_secs(9))));
    b.turn(Some(b"x"));
    assert!((Duration::from_millis(300)..Duration::from_secs(4)).contains(&began.elapsed()));
    let began = Instant::now();
    RecordFiles::open(&dir).unwrap().turn(Some(b"x"));
    assert_eq!(began.elapsed().as_secs(), 5);
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(b.read(b"y").is_err());
}

#[test]
fn defaults_and_errors() {
    let c = defaults(kind("V192").kind, "i", "b");
    assert_eq!((c.batch, c.window, c.period, c.failures, c.sealed), (1, 7 * DAY, DAY, 8, false));
    assert_eq!([0, 4, 5, 16].map(failures), [8, 8, 10, 32]);
    let s = Settings::new(kind("V192"), "i", "b", vec![], "o");
    assert_eq!((s.batch, s.period, &s.cells[0].info[..]), (1, DAY, &b"o"[..]));
    let clock = std::time::UNIX_EPOCH.elapsed().unwrap().as_secs();
    assert!(now().abs_diff(clock) < 5);
    use Error::*;
    for (i, e) in [Deserialize, InvalidKey, InvalidInput, InvalidRequest, Verify, Blind, KeyGen, Rng, Fault].into_iter().enumerate() {
        let inner = logic::error::Error::from(E::Oprf(e));
        assert!(matches!(inner, logic::error::Error::Oprf(n) if n as usize == i) && E::from(inner) == E::Oprf(e));
        assert_eq!(E::Oprf(e).to_string(), e.to_string());
    }
    assert_eq!((E::from(logic::error::Error::Oprf(9)), E::Spent.to_string()), (E::Malformed, "token already redeemed".into()));
    let all = [ClientError::Key, ClientError::Unknown, ClientError::Input, ClientError::Limit, ClientError::Store, ClientError::Blind, ClientError::Verify];
    assert_eq!(all.map(E::from), [InvalidKey.into(), E::Malformed, E::Malformed, E::Budget, E::Store, Blind.into(), Verify.into()]);
}

fn entry(id: u8, from: u64, to: u64) -> Entry {
    Entry { kind: 0x5303, key: [&[3][..], &[id; DIGEST_BYTES]].concat(), not_before: from, not_after: to }
}

fn text(keys: Vec<Entry>) -> Vec<u8> {
    write_directory(&Directory { uri: "/r".into(), keys })
}

#[test]
fn dates_of_lists() {
    let (old, new) = (entry(1, 0, 60 * DAY), entry(2, 30 * DAY, 80 * DAY));
    let list = publish(History::Launch, "http://localhost", &text(vec![old.clone()]), 10 * DAY).unwrap().list.unwrap();
    let serves = |t| current_key(&list, kind("V192"), t).is_ok();
    assert_eq!([9 * DAY - 1, 9 * DAY, 17 * DAY, 17 * DAY + 1].map(serves), [false, true, true, false]);
    // After a late key, all is as announced and no list goes out for eight days.
    let state = publish(History::Launch, BASE, &text(vec![old.clone()]), 10 * DAY).unwrap().state;
    let both = text(vec![new, old]);
    assert!(publish(History::State(&state), BASE, &both, 29 * DAY).is_err());
    let state = publish(History::Again(&state), BASE, &both, 29 * DAY).unwrap().state;
    let listed = |t| publish(History::State(&state), BASE, &both, t).unwrap().list.is_some();
    assert_eq!([37 * DAY - 1, 37 * DAY].map(listed), [false, true]);
}

fn field(kind: u16, issuer: &str, extensions: &[u8]) -> Vec<u8> {
    let challenge = Challenge { kind, issuer: issuer.into(), context: vec![], origin_info: vec![] };
    write_offer(&Offer { challenge, token_key: None, max_age: None, extensions: extensions.into() })
}

#[test]
fn tickets_answer_one_type_and_issuer() {
    let (none, gold) = (&[0, 0][..], &[0, 5, 0, 1, 0, 1, 7][..]);
    let new = |t, extensions, field: &[u8], site: &[u8]| Ticket::new(kind(t), b"i", &[3; REF_LEN], extensions, field, site, &[1; 32]).map(|t| t.info().to_vec());
    assert_eq!(new("V192", b"", &field(0x5303, "i", b""), b"a"), Ok(vec![]));
    assert_eq!(new("V192T", gold, &field(0x5304, "i", b""), b"a"), Ok(gold.into()));
    assert_eq!(new("V192T", gold, &field(0x5304, "i", gold), b"a"), Ok(gold.into()));
    assert_eq!([new("V192", none, &field(0x5303, "i", b""), b"a"), new("B192", b"", &field(0x5305, "i", b""), b"a")], [Err(E::Malformed), Err(E::Malformed)]);
    for (field, site) in [(field(0x5303, "i", b""), "a"), (field(0x5304, "j", b""), "a"), (field(0x5304, "i", none), "a"), (field(0x5304, "i", b""), "")] {
        assert_eq!(new("V192T", gold, &field, site.as_bytes()), Err(E::Challenge));
    }
}

/// Stored key, public key and the origin's key.
fn key() -> &'static [Vec<u8>; 3] {
    static KEY: OnceLock<[Vec<u8>; 3]> = OnceLock::new();
    KEY.get_or_init(|| {
        let k = IssuerKey::generate(kind("V192"), NOON - DAY..NOON + 90 * DAY, &mut Rng::new(1)).unwrap();
        [k.to_bytes().to_vec(), k.public_key().to_vec(), k.origin_key().to_vec()]
    })
}

fn issuer() -> &'static Issuer {
    static ISSUER: OnceLock<Issuer> = OnceLock::new();
    ISSUER.get_or_init(|| Issuer::new("/r", vec![IssuerKey::from_bytes(&key()[0], key()[1].clone()).unwrap()]).unwrap())
}

fn origin(t: &str, spent: impl SpentStore + 'static) -> Result<Origin, E> {
    Origin::new(kind(t), ("issuer.example", ""), vec![OriginKey::from_bytes(&key()[2]).unwrap()], vec![], spent)
}

#[test]
fn servers_at_their_bounds() {
    let k = IssuerKey::from_bytes(&key()[0], key()[1].clone()).unwrap();
    assert_eq!((k.valid(), issuer().public_key(&key_path(k.key_ref())), issuer().public_key("/")), (NOON - DAY..NOON + 90 * DAY, Some(&key()[1][..]), None));
    assert!(IssuerKey::from_bytes(&key()[0], key()[1][1..].to_vec()).is_err());
    let mut ended = sylvanite::strip_check(&key()[2]).unwrap().to_vec();
    ended[10..18].fill(0);
    assert_eq!(OriginKey::from_bytes(&sylvanite::add_check(&ended).unwrap()).err(), Some(E::Malformed));
    let most = Issuer::max_request(ON_DEMAND).unwrap();
    let status = |media, n| issuer().answer(media, &vec![0; n], &[], NOON, |_| panic!()).status;
    assert_eq!([status(ON_DEMAND, most + 1), status("text/plain", 0)], [413, 415]);
    assert!(status(ON_DEMAND, most) != 413 && Issuer::max_request("text/plain").is_none() && !issuer().faulted());
    assert_eq!(origin("B192", SpentMemory::default()).err(), Some(E::NoKey));
    let with = |period, secret| origin("V192", SpentMemory::default()).unwrap().with_contexts(period, &[secret; 32]).is_ok();
    assert_eq!([with(1, 1), with(0, 1), with(1, 0)], [true, false, false]);
}

/// A store that returns this error and reports that it has stopped.
struct Broken(E);

impl SpentStore for Broken {
    fn insert(&self, _: &[u8; 32], _: u64, _: u64) -> Result<(), E> {
        Err(self.0)
    }
    fn stopped(&self) -> bool {
        true
    }
}

#[test]
fn on_demand_and_a_store_that_fails() {
    let list = publish(History::Launch, BASE, &issuer().directory(), NOON).unwrap().list.unwrap();
    let mut c = OnDemand::<V192, _>::open(sylvanite::MemoryStore::default(), "issuer.example", list, &key()[1], b"", || NOON).unwrap();
    let field = origin("V192", SpentMemory::default()).unwrap().challenge(NOON).unwrap();
    let mut ask = |change: fn(&mut Reply), pays| {
        c.token("a", field.as_bytes(), &mut Rng::new(2), |b| {
            let mut r = issuer().answer(ON_DEMAND, b, &[], NOON, |n| n == 1 && pays);
            assert_eq!(r.status, if pays { 200 } else { 429 });
            Ok((change(&mut r), r).1)
        })
    };
    assert_eq!([ask(|_| (), false).err(), ask(|r| r.status = 201, true).err(), ask(|r| r.content_type.push('x'), true).err()], [Some(E::Refused); 3]);
    let token = ask(|_| (), true).unwrap();
    for (e, faulted) in [(E::Store, false), (Error::Fault.into(), true)] {
        let o = origin("V192", Broken(e)).unwrap();
        assert!(!o.faulted() && o.store_stopped());
        assert_eq!((o.redeem(token.as_bytes(), NOON), o.faulted()), (Err(e), faulted));
        assert_eq!(o.redeem(b"", NOON) == Err(Error::Fault.into()), faulted);
    }
    assert!(!origin("V192", SpentMemory::default()).unwrap().store_stopped());
}

/// Records in memory, with the turns asked for and how many writes fail; a network that fails or serves the issuer.
#[derive(Clone, Default)]
struct Host {
    records: Rc<RefCell<HashMap<Vec<u8>, Vec<u8>>>>,
    turns: Rc<RefCell<Vec<Option<u8>>>>,
    failing: Rc<Slot<u32>>,
    /// The seconds that each get was given.
    given: Rc<RefCell<Vec<u64>>>,
    /// The errors of get and post.
    down: [Option<E>; 2],
    loopback: bool,
}

impl Records for Host {
    fn read(&mut self, name: &[u8]) -> io::Result<Vec<u8>> {
        Ok(self.records.borrow().get(name).cloned().unwrap_or_default())
    }
    fn update(&mut self, name: &[u8], new: &[u8], allow: &mut dyn FnMut(&[u8]) -> bool) -> io::Result<()> {
        let allowed = allow(&self.read(name)?);
        if self.failing.replace(self.failing.get().saturating_sub(1)) > 0 {
            return Err(io::ErrorKind::Other.into());
        }
        if allowed {
            self.records.borrow_mut().insert(name.into(), new.into());
        }
        Ok(())
    }
    fn turn(&mut self, name: Option<&[u8]>) {
        self.turns.borrow_mut().push(name.map(|n| n[0]))
    }
}

impl Http for Host {
    fn get(&mut self, url: &str, _: usize, seconds: u64) -> Result<Vec<u8>, E> {
        self.given.borrow_mut().push(seconds);
        self.down[0].map_or_else(|| Ok(issuer().public_key(url.trim_start_matches(BASE)).unwrap().into()), Err)
    }
    fn post(&mut self, _: &str, media: &str, _: &str, body: &[u8], _: usize, _: u64) -> Result<Reply, E> {
        self.down[1].map_or_else(|| Ok(issuer().answer(media, body, &[], NOON, |_| true)), Err)
    }
    fn loopback(&self) -> bool {
        self.loopback
    }
}

fn settings() -> Settings {
    let list = publish(History::Launch, BASE, &issuer().directory(), NOON).unwrap().list.unwrap();
    Settings::new(kind("V192"), "issuer.example", BASE, list, "")
}

fn client(h: &Host, clock: &Arc<AtomicU64>) -> Client<Host, Host> {
    let clock = clock.clone();
    Client::new(settings(), h.clone(), h.clone()).unwrap().with_clock(move || clock.load(SeqCst))
}

#[test]
fn settings_that_are_refused() {
    let opens = |change: fn(&mut Settings), loopback| {
        let mut s = Settings::new(kind("V192"), "i", BASE, vec![], "o");
        change(&mut s);
        Client::new(s, Host::default(), Host { loopback, ..Host::default() }).is_ok()
    };
    let plain: [fn(&mut Settings); 3] = [|s| s.base = "http://localhost:1".into(), |s| s.request_url = "http://[::1]/r".into(), |s| s.key_base = "http://[::1]:80".into()];
    assert!(opens(|_| (), false) && plain.into_iter().all(|f| opens(f, true) && !opens(f, false)));
    let bad: [fn(&mut Settings); 5] =
        [|s| s.base.push('/'), |s| s.issuer.push('/'), |s| s.cells.push(Cell { info: b"/".into(), extensions: vec![] }), |s| s.secret = Some([0; 32].into()), |s| s.batch = 0];
    assert!(bad.into_iter().all(|f| !opens(f, true)));
    assert!(Steps::open(defaults(kind("V192").kind, "i", BASE), &[0; 32], SHOW, b"").is_ok());
}

/// A generator that must not be asked for nothing.
struct Strict(Rng);

impl sylvanite::vectors::Unmixed for Strict {}

impl sylvanite::Coins for Strict {
    fn coins(&mut self, out: &mut [u8]) -> Result<(), Error> {
        if out.is_empty() { Err(Error::Rng) } else { self.0.coins(out) }
    }
}

#[test]
fn refills_visits_and_errors_of_the_network() {
    let clock = Arc::new(AtomicU64::new(NOON));
    for down in [[Some(E::Malformed), None], [Some(E::Refused), None], [None, Some(E::Malformed)], [None, Some(E::Refused)]] {
        let want = if down.contains(&Some(E::Malformed)) { E::Malformed } else { E::Network };
        assert_eq!(client(&Host { down, ..Host::default() }, &clock).refill(&mut Rng::new(3)), Err(want));
    }
    let h = Host::default();
    let mut c = client(&h, &clock);
    assert_eq!((c.refill(&mut Strict(Rng::new(4))), c.held()), (Ok(1), Ok([0, 1])));
    assert!(h.turns.take().iter().all(Option::is_none), "refills take no turns");
    // The check value is the start of SHA-256 of the name's hash and the record.
    for (name, r) in h.records.borrow().iter().filter(|r| !r.1.is_empty()) {
        let (record, check) = r.split_at(r.len() - 16);
        assert_eq!(check, &sha256(&[&sha256(name), record].concat())[..16]);
    }
    clock.fetch_add(DAY, SeqCst);
    let field = origin("V192", SpentMemory::default()).unwrap().challenge(NOON).unwrap();
    let padded = |n| format!("{field}{}", " ".repeat(n - field.len()));
    let mut show = |status, field: &str| c.authorize("https://a.example", status, field.as_bytes(), &mut Rng::new(5)).map(|x| x.is_some());
    h.failing.set(1);
    assert_eq!(show(401, &field), Err(E::Store), "not taken from the wallet");
    assert_eq!([show(200, &field), show(401, "Basic"), show(401, &padded(16385)), show(401, &padded(16384))], [Ok(false), Ok(false), Ok(false), Ok(true)]);
    let turns = h.turns.take();
    assert!(turns.contains(&Some(WALLET)) && turns.last() == Some(&None));
}

#[test]
fn tokens_that_have_ended_are_not_held() {
    let (h, clock) = (Host::default(), Arc::new(AtomicU64::new(NOON)));
    let mut c = client(&h, &clock);
    assert_eq!(c.refill(&mut Rng::new(6)), Ok(1));
    let mut held = |t| (clock.store(t, SeqCst), c.held().unwrap()).1;
    // Shelves repeat every three days.
    assert_eq!([0, 1, 2, 3, 4].map(|d| held(NOON + d * DAY)), [[0, 1], [1, 0], [0, 0], [0, 0], [0, 0]]);
}

/// The last second of an operation still serves, and the next does not.
#[test]
fn the_last_second_counts() {
    let field = origin("V192", SpentMemory::default()).unwrap().challenge(NOON).unwrap();
    let h = Host::default();
    // The clock holds at start for so many readings, then steps later by so much.
    let jumping = |start: u64, readings, by| {
        let n = AtomicU64::new(0);
        Client::new(settings(), h.clone(), h.clone()).unwrap().with_clock(move || start + by * (n.fetch_add(1, SeqCst) >= readings) as u64)
    };
    // So late the key is fetched, yet no request goes out.
    for (by, want, given) in [(LIFE + 1, Err(E::Store), vec![]), (LIFE, Err(E::Network), vec![0]), (0, Ok(1), vec![LIFE])] {
        h.records.take();
        assert_eq!((jumping(NOON, 3, by).refill(&mut Rng::new(7)), h.given.take()), (want, given));
    }
    let show = |by| jumping(NOON + DAY, 1, by).authorize("https://a", 401, field.as_bytes(), &mut Rng::new(8)).map(|x| x.is_some());
    assert_eq!([show(SLACK + 1), show(SLACK)], [Err(E::Store), Ok(true)]);
}

/// At most forty repeats overall, with pauses.
#[test]
fn unending_failures_end_forget() {
    let (h, clock) = (Host::default(), Arc::new(AtomicU64::new(NOON)));
    let (mut c, began) = (client(&h, &clock), Instant::now());
    h.failing.set(50);
    assert_eq!((c.forget(&mut Rng::new(9)), h.failing.get()), (Err(E::Store), 9));
    assert!(began.elapsed() > Duration::from_secs(9));
}

#[test]
fn secrets_are_erased_on_drop() {
    assert_eq!(freed(5, std::hint::black_box(vec![5u8; 16])), 1);
    let ticket = || Ticket::new(kind("V192"), b"i", &[3; REF_LEN], b"", &field(0x5303, "i", b""), b"a", &[5; 32]).unwrap();
    assert_eq!([freed(5, ticket()), freed(5, ticket().input())], [0, 0]);
    let ticket = ticket();
    NEEDLE.set(([6; 16], 0));
    ticket.header(&[6; DIGEST_BYTES]);
    // The encoder frees one copy, which is left to the erasing allocator.
    assert_eq!(NEEDLE.replace(([0; 16], 0)).1, 1);
    assert_eq!(freed(7, Steps::open(defaults(kind("V192").kind, "i", BASE), &[7; 32], SHOW, b"").unwrap()), 0);
    assert_eq!(freed(8, origin("V192", SpentMemory::default()).unwrap().with_contexts(1, &[8; 32]).unwrap()), 0);
}
