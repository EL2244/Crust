//! One flipped bit in a table of a loaded key: the servers stop, release nothing, record it and do not start again.
use sylvanite_core::params::FP_LIMBS;
use getrandom::SysRng;
use std::alloc::{GlobalAlloc, Layout, System};
use std::io::Write;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use sylvanite::passwords::{self as pw, Door, Failures, Key, Memory, Step, Stretch};
use sylvanite::tokens::*;
use sylvanite::{MemoryStore, V192, V192T};

#[path = "../examples/hardening_client.rs"]
#[allow(dead_code)]
mod client;
#[path = "../examples/hardening_server.rs"]
mod server;
#[path = "../examples/token_client.rs"]
#[allow(dead_code)]
mod token_client;
#[path = "../examples/token_server.rs"]
#[allow(dead_code)]
mod token_server;

static ON: AtomicBool = AtomicBool::new(false);
static SEEN: [AtomicUsize; 256] = [const { AtomicUsize::new(0) }; 256];

/// Notes the live blocks that have the size of a slot table.
struct Spy;

unsafe impl GlobalAlloc for Spy {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        if ON.load(SeqCst) && [4 * FP_LIMBS * 64, 4 * FP_LIMBS * 256].contains(&l.size()) {
            assert!(SEEN.iter().any(|s| s.compare_exchange(0, p as usize, SeqCst, SeqCst).is_ok()));
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        SEEN.iter().for_each(|s| _ = s.compare_exchange(p as usize, 0, SeqCst, SeqCst));
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static A: Spy = Spy;

fn watched<T>(f: impl FnOnce() -> T) -> T {
    ON.store(true, SeqCst);
    let r = f();
    ON.store(false, SeqCst);
    r
}

/// Flips a bit in each table noted, and forgets them.
fn flip() {
    let live: Vec<_> = SEEN.iter().map(|s| s.swap(0, SeqCst)).filter(|&p| p != 0).collect();
    assert!(!live.is_empty());
    live.into_iter().for_each(|p| unsafe { *(p as *mut u32).add(30) ^= 4 });
}

fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("fault-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// The threads of a stopped server still write FAULT into its directory, so the directory moves first.
fn remove(dir: PathBuf) {
    let moved = dir.with_extension("moved");
    std::fs::rename(dir, &moved).unwrap();
    std::fs::remove_dir_all(moved).unwrap();
}

fn get(url: String) -> u16 {
    let agent: ureq::Agent = ureq::Agent::config_builder().http_status_as_error(false).build().into();
    agent.get(url).call().unwrap().status().as_u16()
}

fn tokens(refill: bool) {
    let (dir, t) = (scratch(&format!("tokens{refill}")).join("d"), now() / 86400 * 86400 + 43200);
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let here = listener.local_addr().unwrap().to_string();
    let base = format!("http://{here}");
    token_server::init(&dir, &base, now()).unwrap();
    let (open, at) = (watched(|| token_server::open(&dir, &here, 1000).unwrap()), dir.clone());
    std::thread::spawn(move || open.serve(&at, &listener, || ()));
    let client = |name: &str, t: u64| {
        let s = Settings::new(TokenType::from_name("B192").unwrap(), &here, &base, std::fs::read(dir.join("list")).unwrap(), &here);
        Client::new(s, RecordFiles::open(dir.join(name)).unwrap(), token_client::Web(None)).unwrap().with_clock(move || t)
    };
    let page = format!("{base}/protected/B192");
    client("a", t).refill(&mut SysRng).unwrap();
    assert_eq!(token_client::visit(&mut client("a", t + 86400), &page), Ok(200));
    let field = ureq::get(&page).config().http_status_as_error(false).build().call().unwrap().headers()["WWW-Authenticate"].clone();
    let token = client("a", t + 86400).authorize(&page, 401, field.as_bytes(), &mut SysRng).unwrap().unwrap();
    flip();
    assert!(!dir.join("FAULT").exists());
    // The issuer is asked by a new client. The origin is shown a token over a connection whose client side stays open, so that the server's thread waits after its reply.
    let mut open = std::net::TcpStream::connect(&here).unwrap();
    if refill {
        assert!(client("b", t).refill(&mut SysRng).is_err());
    } else {
        write!(open, "GET /protected/B192 HTTP/1.1\r\nAuthorization: {}\r\n\r\n", *token).unwrap();
        assert!(std::io::read_to_string(&open).unwrap().starts_with("HTTP/1.1 503"));
    }
    assert!(dir.join("FAULT").exists());
    assert_eq!([get(page), get(format!("{base}{DIRECTORY_PATH}"))], [503; 2]);
    assert!(token_server::open(&dir, &here, 1).is_err_and(|e| e.to_string().contains("a fault was recorded")));
    remove(dir);
}

fn passwords() {
    let dir = scratch("pw").join("d");
    let token = server::init(&dir).unwrap();
    server::rotate(&dir).unwrap();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let (open, at) = (watched(|| server::open(&dir, "shop").unwrap()), dir.clone());
    std::thread::spawn(move || open.serve(&at, &listener, || ()));
    let kref = pw::SecretKey::from_bytes(&std::fs::read(dir.join("1.secret")).unwrap()).unwrap().key_ref().to_vec();
    let key = Key::validate::<sylvanite::V192T>(&std::fs::read(dir.join("1.public")).unwrap(), &kref).unwrap();
    let local = Memory::default();
    pw::init(&local, &mut SysRng).unwrap();
    let web = Door::open(b"shop", vec![key], Stretch::MIN, Memory::default(), &local, Failures::in_memory()).unwrap();
    let ask = || {
        let Ok(Step::Send(route, msg, _)) = web.check(b"ann", b"pw", &mut SysRng) else { panic!() };
        client::post(&url, &token, route, &msg)
    };
    ask().unwrap();
    flip();
    assert!(ask().is_err() && dir.join("FAULT").exists() && ask().is_err());
    assert!(server::open(&dir, "shop").is_err_and(|e| e.to_string().contains("a fault was recorded")));
    remove(dir);
}

/// The other key of an issuer meets a fault while an answer is under way.
fn under_way() {
    let (t, types) = (now(), ["V192", "V192T"].map(|n| TokenType::from_name(n).unwrap()));
    let [a, b] = types.map(|k| IssuerKey::generate(k, t - 86400..t + 30 * 86400, &mut SysRng).unwrap());
    let origin = |k: &IssuerKey, ty| Origin::new(ty, ("i", "s"), vec![OriginKey::from_bytes(&k.origin_key()).unwrap()], vec![vec![0, 0]], SpentMemory::default());
    let fields = [origin(&a, types[0]), origin(&b, types[1])].map(|o| o.unwrap().challenge(t).unwrap());
    let public = [&a, &b].map(|k| k.public_key().to_vec());
    let b = watched(|| IssuerKey::from_bytes(&b.to_bytes(), public[1].clone()).unwrap());
    let issuer = Issuer::new("/r", vec![a, b]).unwrap();
    let list = publish(History::Launch, "https://i", &issuer.directory(), t).unwrap().list.unwrap();
    let mut requests = [vec![], vec![]];
    let [x, y] = &mut requests;
    let keep = |to: &mut Vec<u8>, body: &[u8]| (to.extend(body), Err(Error::Network)).1;
    let mut c = OnDemand::<V192, _>::open(MemoryStore::default(), "i", list.clone(), &public[0], b"", now).unwrap();
    assert_eq!(c.token("s", fields[0].as_bytes(), &mut SysRng, |m| keep(x, m)).err(), Some(Error::Network));
    let mut c = OnDemand::<V192T, _>::open(MemoryStore::default(), "i", list, &public[1], &[0, 0], now).unwrap();
    assert_eq!(c.token("s", fields[1].as_bytes(), &mut SysRng, |m| keep(y, m)).err(), Some(Error::Network));
    let ask = |i: usize, meanwhile: &dyn Fn()| issuer.answer(ON_DEMAND, &requests[i], &[vec![0, 0]], t, |_| (meanwhile(), true).1);
    assert_eq!([0, 1].map(|i| ask(i, &|| ()).status), [200; 2]);
    let withheld = ask(0, &|| (flip(), assert_eq!(ask(1, &|| ()).status, 500)).1);
    assert_eq!(withheld, Reply { status: 500, ..Reply::default() });
    assert_eq!(ask(0, &|| panic!("charged")), withheld);
}

/// A panic on any thread is recorded.
fn panics() {
    for hook in [token_server::record_panics, server::record_panics] {
        let dir = scratch("panic");
        hook(dir.clone());
        let ended = std::thread::spawn(|| panic!()).join();
        drop(std::panic::take_hook());
        assert!(ended.is_err() && dir.join("FAULT").exists());
        std::fs::remove_dir_all(dir).unwrap();
    }
}

// One test, since the spy and the panic hook have one state.
#[test]
fn servers_stop() {
    tokens(true);
    tokens(false);
    passwords();
    under_way();
    panics();
}
