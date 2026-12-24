//! The duties of the token client's host: compare-and-swap, check values, locks, deadlines, the generator, the list's date and URLs.
mod common;
use std::io;
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering::SeqCst};
use std::sync::mpsc::channel;
use std::sync::{Arc, Mutex, OnceLock};
use std::{collections::HashMap, time::Duration};
use sylvanite::tokens::logic::desk::{BAR, LEASE, LIFE};
use sylvanite::tokens::logic::{engine::SLACK, machine::{DONE, FAILURES, KEY, WALLET}, record::read_wallet};
use sylvanite::tokens::*;
use sylvanite::{SysRng, V192};

const DAY: u64 = 86400;
const NOON: u64 = 20000 * DAY + DAY / 2;
const BASE: &str = "https://issuer.example";

fn servers() -> &'static (Issuer, Origin, Vec<u8>) {
    static S: OnceLock<(Issuer, Origin, Vec<u8>)> = OnceLock::new();
    S.get_or_init(|| {
        let t = TokenType::of::<V192>().unwrap();
        let key = IssuerKey::generate(t, NOON - DAY..NOON + 90 * DAY, &mut SysRng).unwrap();
        let keys = vec![OriginKey::from_bytes(&key.origin_key()).unwrap()];
        let origin = Origin::new(t, ("issuer.example", ""), keys, vec![], SpentMemory::default()).unwrap();
        let issuer = Issuer::new("/r", vec![key]).unwrap();
        let list = publish(History::Launch, BASE, &issuer.directory(), NOON).unwrap().list.unwrap();
        (issuer, origin, list)
    })
}

/// Clock, records and network of one machine. The clock gains a second at each reading, and `jump[1]` at reading `jump[0]`.
#[derive(Default)]
struct World {
    now: AtomicU64,
    readings: AtomicU64,
    jump: [AtomicU64; 2],
    /// One more than the kind of the record just written, and of the one whose write ended at the jump, before a request.
    wrote: AtomicU8,
    late_end: AtomicU8,
    records: Mutex<HashMap<Vec<u8>, Vec<u8>>>,
    /// The second of each write, and the last second that each request was given.
    acts: Mutex<Vec<(u64, bool)>>,
    posts: AtomicU64,
    /// Runs once before a wallet is written.
    rival: Mutex<Option<Box<dyn FnOnce() + Send>>>,
}

struct On(Arc<World>, bool);

impl Records for On {
    fn read(&mut self, name: &[u8]) -> io::Result<Vec<u8>> {
        Ok(self.0.records.lock().unwrap().get(name).cloned().unwrap_or_default())
    }
    fn update(&mut self, name: &[u8], new: &[u8], allow: &mut dyn FnMut(&[u8]) -> bool) -> io::Result<()> {
        let rival = self.0.rival.lock().unwrap().take_if(|_| name[0] == WALLET);
        rival.map(|f| f());
        if allow(&self.read(name)?) {
            self.0.records.lock().unwrap().insert(name.into(), new.into());
            self.0.acts.lock().unwrap().push((self.0.now.load(SeqCst), false));
        }
        Ok(self.0.wrote.store(name[0] + 1, SeqCst))
    }
    fn turn(&mut self, _: Option<&[u8]>) {}
}

impl Http for On {
    fn get(&mut self, url: &str, _: usize, seconds: u64) -> Result<Vec<u8>, Error> {
        self.0.acts.lock().unwrap().push((self.0.now.load(SeqCst) + seconds, true));
        servers().0.public_key(url.trim_start_matches(BASE)).map(Vec::from).ok_or(Error::Network)
    }
    fn post(&mut self, _: &str, media: &str, _: &str, body: &[u8], _: usize, seconds: u64) -> Result<Reply, Error> {
        self.0.acts.lock().unwrap().push((self.0.now.load(SeqCst) + seconds, true));
        self.0.posts.fetch_add(1, SeqCst);
        Ok(servers().0.answer(media, body, &[], NOON, |_| true))
    }
    fn loopback(&self) -> bool {
        self.1
    }
}

fn world(now: u64, records: &HashMap<Vec<u8>, Vec<u8>>) -> Arc<World> {
    Arc::new(World { now: now.into(), records: records.clone().into(), ..World::default() })
}

fn client(w: &Arc<World>, loopback: bool) -> Client<On, On> {
    let mut s = Settings::new(TokenType::of::<V192>().unwrap(), "issuer.example", BASE, servers().2.clone(), "");
    (s.batch, s.secret) = (2, Some([7; 32].into()));
    let c = w.clone();
    Client::new(s, On(w.clone(), loopback), On(w.clone(), loopback)).unwrap().with_clock(move || {
        let (jumps, wrote) = (c.readings.fetch_add(1, SeqCst) == c.jump[0].load(SeqCst), c.wrote.swap(0, SeqCst));
        c.late_end.fetch_add((jumps && c.posts.load(SeqCst) == 0) as u8 * wrote, SeqCst);
        let step = 1 + jumps as u64 * c.jump[1].load(SeqCst);
        c.now.fetch_add(step, SeqCst) + step
    })
}

/// The records after a refill at noon.
fn filled() -> HashMap<Vec<u8>, Vec<u8>> {
    let w = world(NOON, &HashMap::new());
    assert_eq!(client(&w, false).refill(&mut SysRng), Ok(2));
    w.records.lock().unwrap().clone()
}

fn show(c: &mut Client<On, On>, url: &str) -> Result<Option<String>, Error> {
    let field = servers().1.challenge(NOON + DAY).unwrap();
    c.authorize(url, 401, field.as_bytes(), &mut SysRng).map(|x| x.map(|x| x.to_string()))
}

#[test]
fn overlapping_visits_show_no_token_twice() {
    let w = world(NOON + DAY, &filled());
    let (mut other, (to, from)) = (client(&w, false), channel());
    *w.rival.lock().unwrap() = Some(Box::new(move || to.send(show(&mut other, "https://a.example/").unwrap()).unwrap()));
    assert_ne!(show(&mut client(&w, false), "https://a.example/").ok(), Some(from.recv().unwrap()));
}

/// The records after a refill, with a change to those of one kind.
fn changed(stored: &HashMap<Vec<u8>, Vec<u8>>, kind: u8, f: impl Fn(&mut Vec<u8>)) -> HashMap<Vec<u8>, Vec<u8>> {
    let mut all = stored.clone();
    all.iter_mut().filter(|r| r.0[0] == kind).for_each(|r| f(r.1));
    all
}

#[test]
fn damaged_wallets() {
    let stored = filled();
    let len = stored.iter().find(|r| r.0[0] == WALLET).unwrap().1.len();
    // The count, the length of the first token's extensions, a byte of that token, and the check value.
    let (count, extensions) = (9, 10 + (len - 26) / 2 - 9);
    let mut all: Vec<_> = [count, extensions, 20, len - 1].into_iter().map(|i| changed(&stored, WALLET, |r| r[i] ^= 1)).collect();
    all.extend([1, 16, 17, len - 16, len - 1].map(|n| changed(&stored, WALLET, |r| r.truncate(n))));
    // One token less, with the count to match, which the parser would take.
    all.push(changed(&stored, WALLET, |r| {
        r.drain(10..extensions + 9);
        r[count] = 1;
        assert!(read_wallet(&r[..r.len() - 16]).is_some());
    }));
    for (i, records) in all.iter().enumerate() {
        let w = world(NOON + DAY, records);
        let mut c = client(&w, false);
        assert_eq!((c.held(), show(&mut c, "https://a.example/")), (Err(Error::Store), Err(Error::Store)), "{i}");
        assert_eq!(&*w.records.lock().unwrap(), records);
        assert_eq!((c.forget(&mut SysRng), c.held()), (Ok(()), Ok([0, 0])), "{i}");
        assert_eq!(c.refill(&mut SysRng), Ok(2));
        w.now.fetch_add(DAY, SeqCst);
        assert!(show(&mut c, "https://a.example/").unwrap().is_some());
    }
    // A wallet that is mended after it was read is read again, so its version goes on. It is on the first shelf that forget writes.
    let w = world(NOON + DAY, &all[0]);
    let (to, good, shelf) = (w.clone(), stored.clone(), stored.keys().find(|n| n[..2] == [WALLET, 0]).unwrap());
    *w.rival.lock().unwrap() = Some(Box::new(move || *to.records.lock().unwrap() = good));
    client(&w, false).forget(&mut SysRng).unwrap();
    let after = w.records.lock().unwrap()[shelf].clone();
    assert_eq!(read_wallet(&after[..after.len() - 16]).map(|x| (x.version, x.held.len())), Some((2, 0)));
    // A wallet under the name of another shelf.
    let moved = stored.iter().map(|(n, r)| (if n[0] == WALLET { [&[WALLET, (n[1] + 1) % 3], &n[2..]].concat() } else { n.clone() }, r.clone())).collect();
    assert_eq!(client(&world(NOON + DAY, &moved), false).held(), Err(Error::Store));
}

/// A damaged key is fetched again. Damaged times and leases stop refills before the request, and a damaged shelf after it.
#[test]
fn damaged_records_of_refills() {
    let stored = filled();
    for kind in [DONE, KEY, FAILURES, LEASE] {
        let w = world(NOON + DAY, &changed(&stored, kind, |r| *r.last_mut().unwrap() ^= 1));
        let want = if kind == KEY { (Ok(2), 1) } else { (Err(Error::Store), 0) };
        assert_eq!((client(&w, false).refill(&mut SysRng), w.posts.load(SeqCst)), want, "{kind}");
        let key = |all: &HashMap<Vec<u8>, Vec<u8>>| all.iter().find(|r| r.0[0] == KEY).unwrap().1.clone();
        assert_eq!(key(&w.records.lock().unwrap()), key(&stored));
    }
    let w = world(NOON + 3 * DAY, &changed(&stored, WALLET, |r| r[20] ^= 1));
    assert_eq!((client(&w, false).refill(&mut SysRng), w.posts.load(SeqCst)), (Err(Error::Store), 1));
    assert!(stored.iter().any(|r| r.0[0] == BAR && r.1.is_empty()), "an empty record has no check value");
}

#[test]
fn a_writer_of_files_waits() {
    let dir = std::env::temp_dir().join(format!("tokens-lock-{}", std::process::id()));
    let (mut a, mut b, (to, from)) = (RecordFiles::open(&dir).unwrap(), RecordFiles::open(&dir).unwrap(), channel());
    let mut second = Some(move || b.update(b"x", b"2", &mut |old| to.send(old.to_vec()).is_err()));
    a.update(b"x", b"1", &mut |_| {
        std::thread::spawn(second.take().unwrap());
        from.recv_timeout(Duration::from_millis(500)).is_err()
    })
    .unwrap();
    assert_eq!(from.recv().as_deref(), Ok(&b"1"[..]));
    std::fs::remove_dir_all(dir).unwrap();
}

/// Wherever the clock jumps, nothing is written, sent or shown after the last second, and a write that ends late fails.
#[test]
fn deadlines() {
    let stored = filled();
    // The operation begins at reading first - 1.
    let sweep = |start: u64, first: u64, life: u64, by: u64, records: &HashMap<_, _>, run: &dyn Fn(&mut Client<On, On>) -> bool| {
        for jump in first.. {
            let w = world(start, records);
            w.jump[0].store(jump, SeqCst);
            w.jump[1].store(by, SeqCst);
            let done = run(&mut client(&w, false));
            let (acts, last) = (w.acts.lock().unwrap(), start + first + life);
            assert!(acts.iter().all(|&(t, request)| t == last || t < last && !request), "{jump}");
            assert!(!done || life == LIFE || w.now.load(SeqCst) <= last, "{jump}");
            let late = w.late_end.load(SeqCst);
            assert!(late == 0 || by < life && late != FAILURES + 1 || !done && w.posts.load(SeqCst) == 0, "{jump}");
            if w.readings.load(SeqCst) <= jump {
                return assert!(done && !acts.is_empty());
            }
        }
    };
    // The count of failures has a deadline of its own.
    sweep(NOON, 3, LIFE, SLACK, &stored.clone().into_iter().filter(|r| r.0[0] == KEY).collect(), &|c| c.refill(&mut SysRng).is_ok());
    sweep(NOON, 3, LIFE, DAY, &HashMap::new(), &|c| c.refill(&mut SysRng).is_ok());
    sweep(NOON + DAY, 1, SLACK, DAY, &stored, &|c| show(c, "https://a.example/").is_ok());
}

#[test]
fn refills_that_send_nothing() {
    let refill = |now, broken: bool| {
        let w = world(now, &HashMap::new());
        let r = if broken { client(&w, false).refill(&mut common::Fixed(vec![])) } else { client(&w, false).refill(&mut SysRng) };
        (r, w.posts.load(SeqCst))
    };
    assert_eq!(refill(NOON, true), (Err(Error::Oprf(sylvanite::Error::Verify)), 0));
    // Between three and two hours before the end of a period.
    assert_eq!(refill(NOON + DAY / 2 - 9000, false), (Ok(0), 0));
    assert_eq!(refill(NOON + 30 * DAY, false), (Err(Error::Directory), 0));
}

#[test]
fn sites() {
    let stored = filled();
    let at = |url, loopback| show(&mut client(&world(NOON + DAY, &stored), loopback), url).map(|x| x.is_some());
    assert_eq!([at("http://localhost/", true), at("http://localhost/", false), at("http://a.example/", true)], [Ok(true), Ok(false), Ok(false)]);
    for url in ["https://b.example@a.example/", "https://a.example\\@b.example/", "https://a.example\\/", "ftp://a.example/"] {
        assert_eq!(at(url, true), Err(Error::Malformed));
    }
}
