//! What the stores leave to a crash, and what they do when the system fails. This binary replaces calls of the C library:
//! they note which data and names are not yet synced, and fail on demand.
#![cfg(all(target_os = "linux", target_env = "gnu"))]
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::ffi::{CStr, c_char, c_int, c_void};
use std::path::{Path, PathBuf};
use sylvanite::passwords::{self as pw, Directory, Door, Failures, Key, Memory, Quota, SecretKey, Service, Step, Store as _, Stretch};
use sylvanite::rand_core::{TryCryptoRng, TryRng};
use sylvanite::tokens::{self, RecordFiles, Records, SpentFiles, SpentStore};
use sylvanite::{Coins, FileStore, Store as _, SysRng, V192T};

#[derive(Default)]
struct Disk {
    data: BTreeSet<PathBuf>,
    names: BTreeSet<PathBuf>,
    /// Paths that were unsynced when a rename or a removal rested on them: a crash could keep that step and lose these.
    early: Vec<PathBuf>,
}

thread_local! {
    static DISK: RefCell<Option<Disk>> = const { RefCell::new(None) };
    /// The call that fails from now on, after so many that pass; for getpid, another process.
    static FAILS: Cell<(&'static str, u32)> = const { Cell::new(("", 0)) };
}

impl Disk {
    /// Locks and files that are still to be renamed hold nothing.
    fn unsynced(&self) -> Vec<PathBuf> {
        self.data.union(&self.names).filter(|p| kept(p)).cloned().collect()
    }
}

fn kept(p: &Path) -> bool {
    p.extension().is_none_or(|e| !["lock", "turn", "tmp", "new"].iter().any(|x| e == *x))
}

fn note(f: impl FnOnce(&mut Disk)) {
    _ = DISK.try_with(|d| d.try_borrow_mut().map(|mut d| d.as_mut().map(f)));
}

fn fails(call: &str) -> bool {
    let (name, after) = FAILS.get();
    FAILS.set((name, after - (name == call && after > 0) as u32));
    let now = name == call && after == 0;
    if now {
        unsafe { *__errno_location() = 5 };
    }
    now
}

fn path(p: *const c_char) -> PathBuf {
    unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned().into()
}

fn opened(fd: c_int) -> PathBuf {
    std::fs::read_link(format!("/proc/self/fd/{fd}")).unwrap_or_default()
}

unsafe extern "C" {
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn __errno_location() -> *mut c_int;
    fn fork() -> c_int;
    fn waitpid(child: c_int, status: *mut c_int, options: c_int) -> c_int;
    fn _exit(status: c_int) -> !;
}

/// Defines the call: it fails on demand, or runs the body and then the library's.
macro_rules! calls {
    ($(fn $name:ident($($a:ident: $t:ty),*) -> $r:ty, |$d:ident| $body:expr;)*) => {$(
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $name($($a: $t),*) -> $r {
            if fails(stringify!($name)) {
                return -1;
            }
            note(|$d| _ = $body);
            let next = unsafe { dlsym(-1isize as _, concat!(stringify!($name), "\0").as_ptr().cast()) };
            unsafe { std::mem::transmute::<_, extern "C" fn($($t),*) -> $r>(next)($($a),*) }
        }
    )*};
}

const CREATE: c_int = 0o100;

calls! {
    fn open64(p: *const c_char, flags: c_int, mode: c_int) -> c_int, |d| flags & CREATE != 0 && !path(p).exists() && d.names.insert(path(p));
    fn mkdir(p: *const c_char, mode: c_int) -> c_int, |d| path(p).exists() || d.names.insert(path(p));
    fn write(fd: c_int, b: *const c_void, n: usize) -> isize, |d| fd > 2 && d.data.insert(opened(fd));
    fn ftruncate64(fd: c_int, n: i64) -> c_int, |d| d.data.insert(opened(fd));
    fn fdatasync(fd: c_int) -> c_int, |d| d.data.remove(&opened(fd));
    fn fsync(fd: c_int) -> c_int, |d| {
        let p = opened(fd);
        d.data.remove(&p);
        d.names.retain(|n| n.parent() != Some(&p))
    };
    fn rename(a: *const c_char, b: *const c_char) -> c_int, |d| {
        d.early.extend(d.data.take(&path(a)));
        d.data.remove(&path(b));
        d.names.extend([path(a), path(b)])
    };
    fn unlink(p: *const c_char) -> c_int, |d| {
        d.early.extend(d.unsynced().into_iter().filter(|_| kept(&path(p))));
        path(p).exists() && d.names.insert(path(p))
    };
    fn getrandom(b: *mut c_void, n: usize, flags: u32) -> isize, |_d| ();
    fn getpid() -> c_int, |_d| ();
}

#[unsafe(no_mangle)]
unsafe extern "C" fn readdir64(dir: *mut c_void) -> *mut c_void {
    if fails("readdir64") {
        return std::ptr::null_mut();
    }
    unsafe { std::mem::transmute::<_, extern "C" fn(*mut c_void) -> *mut c_void>(dlsym(-1isize as _, c"readdir64".as_ptr()))(dir) }
}

#[test]
fn a_listing_that_fails_says_so() {
    let s = Scratch::new("listing");
    let d = Directory::create(s.0.join("d")).unwrap();
    assert!(failing("readdir64", 0, || d.values().unwrap().next()).is_some_and(|v| v.is_err()));
}

/// The result of f, after which a crash must lose nothing.
#[track_caller]
fn durable<T>(f: impl FnOnce() -> T) -> T {
    DISK.with_borrow_mut(|d| _ = d.get_or_insert_default());
    let r = f();
    let d = DISK.take().unwrap();
    assert_eq!((d.unsynced(), d.early), (vec![], vec![]));
    r
}

fn failing<T>(call: &'static str, after: u32, f: impl FnOnce() -> T) -> T {
    FAILS.set((call, after));
    let r = f();
    FAILS.set(("", 0));
    r
}

struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().canonicalize().unwrap().join(format!("disk-{name}-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        Scratch(dir)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn the_calls_are_seen() {
    use std::fs::*;
    let s = Scratch::new("seen");
    let at = |x| s.0.join(x);
    DISK.set(Some(Disk::default()));
    create_dir(at("d")).unwrap();
    write(at("a.tmp"), "x").unwrap();
    rename(at("a.tmp"), at("a")).unwrap();
    File::create(at("b")).unwrap().set_len(1).unwrap();
    note(|d| assert!(["a", "b", "d"].iter().all(|x| d.names.contains(&at(x)))));
    File::open(&s.0).unwrap().sync_all().unwrap();
    remove_file(at("a")).unwrap();
    let d = DISK.take().unwrap();
    assert_eq!((d.unsynced(), d.early), (vec![at("a"), at("b")], vec![at("a.tmp"), at("b")]));
    assert!(failing("fdatasync", 0, || File::open(at("b")).unwrap().sync_data()).is_err());
    assert_ne!(failing("getpid", 0, std::process::id), std::process::id());
}

#[test]
fn client_record() {
    let s = Scratch::new("record");
    let mut f = durable(|| FileStore::open(s.0.join("a/b")).unwrap());
    assert!(f.lock() && durable(|| f.swap(b"", b"1")) && durable(|| f.swap(b"1", b"2")));
    for (call, after) in [("write", 0), ("fsync", 0), ("rename", 0), ("getpid", 0), ("fsync", 1)] {
        assert!(!failing(call, after, || f.swap(b"2", b"3")), "{call}");
    }
    for call in ["getpid", "open64"] {
        assert_eq!(failing(call, 0, || f.read()), None);
    }
    assert!(failing("fsync", 0, || FileStore::open(s.0.join("a/b")).is_err()), "a directory that was there is synced too");
    // A forked process leaves the lock to its parent.
    let child = unsafe { fork() };
    if child == 0 {
        f.release();
        unsafe { _exit(0) }
    }
    unsafe { waitpid(child, std::ptr::null_mut(), 0) };
    assert!(std::fs::File::open(s.0.join("a/b")).unwrap().try_lock().is_err());
}

#[test]
fn token_records() {
    let s = Scratch::new("wallet");
    let mut f = durable(|| RecordFiles::open(s.0.join("a/b")).unwrap());
    for x in [b"1", b"2"] {
        durable(|| f.update(b"w", x, &mut |_| true).unwrap());
    }
    for (call, after) in [("open64", 0), ("open64", 1), ("write", 0), ("fsync", 0), ("rename", 0), ("fsync", 1)] {
        assert!(failing(call, after, || f.update(b"w", b"3", &mut |_| true)).is_err(), "{call}");
    }
    assert!(failing("open64", 0, || f.read(b"w")).is_err());
}

#[test]
fn spent_tokens() {
    let s = Scratch::new("spent");
    let dir = s.0.join("a/b");
    durable(|| SpentFiles::create(&dir).unwrap());
    // A name that an earlier process left unsynced.
    let f = durable(|| std::fs::File::create(dir.join("1")).and_then(|_| SpentFiles::open(&dir)).unwrap());
    for i in 0..20u64 {
        durable(|| f.insert(&[i as u8; 32], (i / 3 + 2) * 3000, i * 1000).unwrap());
    }
    assert!(dir.join("15000.gone").exists() && !dir.join("15000").exists() && !dir.join("12000.gone").exists());
    assert_eq!(failing("getpid", 0, || (f.insert(&[99; 32], 24000, 20000), f.stopped())), (Err(tokens::Error::Store), true));
    drop(f);
    // A record, a new name, a mark, a removal: the store stops, and a log stays until its mark is durable.
    let cases = [("write", 0, 24000, 20000), ("fdatasync", 0, 24000, 20000), ("fsync", 0, 27000, 20000), ("fsync", 0, 24000, 22000), ("fsync", 1, 27000, 25000), ("fsync", 0, 27000, 25000)];
    for (i, (call, after, expires, now)) in cases.into_iter().enumerate() {
        let (f, put) = (SpentFiles::open(&dir).unwrap(), |f: &SpentFiles, x| f.insert(&[x; 32], expires, now));
        assert_eq!((failing(call, after, || put(&f, 100 + i as u8)), put(&f, 200), f.stopped()), (Err(tokens::Error::Store), Err(tokens::Error::Store), true), "{i}");
        assert!(dir.join("18000").exists() || i == 5);
    }
}

#[test]
fn password_records() {
    let s = Scratch::new("records");
    let d = durable(|| Directory::create(s.0.join("d")).unwrap());
    for (old, new) in [(None, Some("1")), (Some("1"), Some("2")), (Some("2"), None), (None, Some("2"))] {
        durable(|| d.swap(b"a", old.map(str::as_bytes), new.map(str::as_bytes)).unwrap());
    }
    for (call, after) in [("getpid", 0), ("open64", 0), ("open64", 1), ("write", 0), ("fsync", 0), ("rename", 0), ("fsync", 1)] {
        assert_eq!(failing(call, after, || d.swap(b"a", Some(b"2"), Some(b"3"))), Err(pw::Error::Storage), "{call}");
    }
    // No unfinished record outlasts a failed write, a deletion or a restart.
    let files = || std::fs::read_dir(s.0.join("d")).unwrap().map(|e| e.unwrap().path());
    let left = || files().filter(|p| p.extension().is_some_and(|x| x == "tmp")).count();
    assert_eq!(failing("rename", 0, || (d.swap(b"b", None, Some(b"1")), left())), (Err(pw::Error::Storage), 0));
    let leave = || files().for_each(|p| std::fs::write(p.with_extension("tmp"), "1").unwrap());
    leave();
    let before = left();
    d.swap(b"a", Some(b"3"), None).unwrap();
    assert_eq!(left(), before - 1);
    d.swap(b"a", None, Some(b"3")).unwrap();
    leave();
    drop(d);
    let d = Directory::open(s.0.join("d")).unwrap();
    assert_eq!(left(), 0);
    for call in ["unlink", "fsync"] {
        assert_eq!(failing(call, 0, || d.swap(b"a", Some(b"3"), None)), Err(pw::Error::Storage), "{call}");
    }
    std::fs::remove_file(s.0.join("d/in-use.lock")).unwrap();
    assert_eq!(d.swap(b"a", None, Some(b"4")), Err(pw::Error::Storage));
}

#[path = "../examples/hardening_server.rs"]
#[allow(dead_code)]
mod hardening_server;
#[path = "../examples/token_server.rs"]
#[allow(dead_code)]
mod token_server;

#[test]
fn example_directories() {
    let s = Scratch::new("examples");
    durable(|| hardening_server::init(&s.0.join("h")).unwrap());
    durable(|| token_server::init(&s.0.join("t"), "https://i", 20000 * 86400).unwrap());
}

#[test]
fn recorded_faults() {
    for record in [hardening_server::record, token_server::record] {
        let s = Scratch::new("fault");
        durable(|| record(&s.0).unwrap());
        assert!(s.0.join("FAULT").exists() && record(&s.0).is_ok());
    }
}

#[test]
fn no_answer_before_its_charge() {
    let s = Scratch::new("quota");
    let path = s.0.join("journal");
    let quota = durable(|| Quota::start_journal(&path).and_then(|()| Quota::accounts().with_journal(&path)).unwrap());
    let (sk, pk) = SecretKey::generate::<V192T>(&mut SysRng).unwrap();
    let key = Key::validate::<V192T>(&pk, sk.key_ref()).unwrap();
    let service = Service::new(b"shop", vec![sk], quota, Quota::moves()).unwrap();
    let local = Memory::default();
    pw::init(&local, &mut SysRng).unwrap();
    let door = Door::open(b"shop", vec![key], Stretch::MIN, Memory::default(), &local, Failures::in_memory()).unwrap();
    for call in ["", "write", "fdatasync", "getpid"] {
        let Ok(Step::Send(route, m, _)) = door.check(call.as_bytes().get(..2).unwrap_or(b"a"), b"pw", &mut SysRng) else { panic!() };
        let ask = || service.answer(route, &m).map(drop);
        // The answer that was withheld is not kept for a repeat, which is charged.
        let first = if call.is_empty() { Ok(()) } else { Err(pw::Error::Storage) };
        let journal = || std::fs::read(&path).unwrap();
        let (refused, before, repeat) = durable(|| (failing(call, 0, ask), journal(), ask()));
        assert_eq!((refused, repeat, journal() != before), (first, Ok(()), !call.is_empty()), "{call}");
    }
}

#[test]
fn the_system_generator_counts() {
    struct Zero;
    impl TryRng for Zero {
        type Error = std::fmt::Error;
        fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
            Ok(0)
        }
        fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
            Ok(0)
        }
        fn try_fill_bytes(&mut self, _: &mut [u8]) -> Result<(), Self::Error> {
            Ok(())
        }
    }
    impl TryCryptoRng for Zero {}
    assert_eq!(Zero.coins(&mut [0; 32]), Ok(()));
    assert_eq!(failing("getrandom", 0, || Zero.coins(&mut [0; 32])), Err(sylvanite::Error::Rng));
}
