//! Every step on secrets has its guard. Each guard finishes by wiping the stack, and the wipes are counted here per call.
#![cfg(all(target_os = "linux", target_env = "gnu"))]
mod common;
use common::Rng;
use std::cell::{Cell, RefCell};
use std::ffi::c_void;
use sylvanite::scheme::{Dispatch, Scheme, Schemes};
use sylvanite::*;
use sylvanite_ct::guard::WIPED_STACK;

thread_local!(static WIPES: Cell<u32> = const { Cell::new(0) });

unsafe extern "C" {
    fn __memset_chk(at: *mut c_void, byte: i32, n: usize, room: usize) -> *mut c_void;
}

/// Takes the place of the C library's function.
#[unsafe(no_mangle)]
unsafe extern "C" fn memset(at: *mut c_void, byte: i32, n: usize) -> *mut c_void {
    let here = 0u8;
    if n == WIPED_STACK && (at as usize).abs_diff(&raw const here as usize) < 4096 {
        WIPES.set(WIPES.get() + 1);
    }
    unsafe { __memset_chk(std::hint::black_box(at), byte, n, std::hint::black_box(usize::MAX)) }
}

/// The number of guards in each call, in order.
#[derive(Default)]
struct Count(RefCell<Vec<u32>>);

impl Count {
    fn of<R>(&self, f: impl FnOnce() -> R) -> R {
        let before = WIPES.get();
        let r = f();
        self.0.borrow_mut().push(WIPES.get() - before);
        r
    }
    fn is(&self, want: &[u32]) {
        assert_eq!(self.0.take(), want);
    }
}

#[test]
fn keys_and_sessions() {
    type S = P192T;
    let (c, rng) = (Count::default(), &mut Rng::new(1));
    let seed = c.of(|| derive_seed::<S>(&[1; SEED_LEN], b"").unwrap());
    let stored = c.of(|| add_check(&**seed).unwrap());
    c.of(|| strip_check(&stored).unwrap());
    c.is(&[1, 1, 1]);
    // A new key: the call, the bytes for the second load, and the test under the latch.
    c.of(|| Server::<S>::generate(rng).unwrap());
    let (server, pk) = c.of(|| Server::<S>::from_seed(&seed).unwrap());
    c.of(|| Server::<S>::from_seed_expecting(&seed, &server.key_ref()).unwrap());
    c.of(|| Scheme::from_code(S::ID).unwrap().generate(rng).unwrap());
    let secret = c.of(|| Dispatch::generate(S::ID, &**seed).unwrap().0);
    c.is(&[3; 5]);
    let (sk, ek) = (c.of(|| server.to_bytes()), c.of(|| server.evaluation_key()));
    c.of(|| (Dispatch::secret_bytes(&secret), Dispatch::evaluation_key(&secret)));
    c.of(|| (Server::<S>::from_bytes(&sk).unwrap(), Evaluator::<S>::from_bytes(&ek).unwrap()));
    c.is(&[1, 1, 2, 4]);
    let key = PublicKey::<S>::validate_any(&pk).unwrap();
    let (request, state) = c.of(|| key.blind(b"x", b"", rng).unwrap());
    let response = c.of(|| server.blind_evaluate(&request, b"").unwrap());
    let y = c.of(|| state.finalize(&response).unwrap());
    c.of(|| y.clone());
    c.of(|| y.matches(b""));
    c.of(|| key.blind(b"x", b"", rng).unwrap().1.finalize_batch(&response).is_err());
    c.of(|| Dispatch::validate(S::ID, &pk, server.key_ref().as_bytes()).unwrap().blind(&[b"x"], b"", rng).unwrap());
    c.is(&[1, 1, 1, 1, 1, 2, 1]);
    let mut client = Client::<S, _>::open(MemoryStore::default(), Limits::default(), &[server.key_ref().as_bytes()]).unwrap();
    c.of(|| client.validate(&pk).unwrap());
    // The number of the job, the inputs, the step and Blind; three steps, Finalize and the outputs.
    let (request, job) = c.of(|| client.blind(&[b"x"], b"", 0, rng).unwrap());
    let response = server.blind_evaluate(&request, b"").unwrap();
    c.of(|| client.finalize(&job, &response, 0).unwrap());
    c.is(&[1, 4, 5]);
}

#[test]
fn passwords() {
    use sylvanite::passwords::*;
    let (c, rng, local) = (Count::default(), &mut Rng::new(2), Memory::default());
    c.of(|| local.swap(b"a", None, Some(b"1")).unwrap());
    c.of(|| local.get(b"a").unwrap());
    c.of(|| local.swap(b"a", Some(b"1"), None).unwrap());
    let secret = Secret::default();
    c.of(|| secret.clone());
    c.of(|| secret == secret);
    c.is(&[1; 5]);
    let (sk, pk) = SecretKey::generate::<P192T>(rng).unwrap();
    c.of(|| sk.to_bytes());
    let keys = || vec![Key::validate::<P192T>(&pk, sk.key_ref()).unwrap()];
    init(&local, rng).unwrap();
    let failures = Failures::in_memory().with_rate(Rate { burst: 9, every_ms: 1 }, || 0);
    let d = Door::open(b"t", keys(), Stretch::MIN, Memory::default(), &local, failures).unwrap();
    // The read of the store, the step, the ledger's read and first write, and Blind.
    c.of(|| d.check(b"a", b"p", rng).unwrap());
    let d = d.with_imports(Stretch::MIN);
    c.of(|| d.set_keys(keys(), Stretch::MIN).unwrap());
    let s = Service::new(b"t", vec![sk.clone()], Quota::accounts(), Quota::moves()).unwrap();
    c.of(|| s.answer(Route::Evaluate, b"").is_err());
    c.of(|| d.import(b"", "$argon2id$v=19$m=256,t=2,p=2$c29tZXNhbHQ$bQk8UB/VmZZF4Oo79iDXuL5/0ttZwg2f/5U52iv1cDc", rng).is_err());
    // An imported record that cannot be read: the read of the store, the copy of the password, the step, and the ledger's two reads.
    d.records().swap(b"a", None, Some(&[2, 0])).unwrap();
    c.of(|| d.check(b"a", b"p", rng).is_err());
    c.is(&[3, 5, 1, 1, 1, 5]);
}

#[test]
fn tokens() {
    use std::collections::HashMap;
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    use sylvanite::tokens::*;
    const DAY: u64 = 86400;
    const BASE: &str = "https://i.example";
    static NOW: AtomicU64 = AtomicU64::new(20000 * DAY + DAY / 2);
    #[derive(Default)]
    struct Map(HashMap<Vec<u8>, Vec<u8>>);
    impl Records for Map {
        fn read(&mut self, name: &[u8]) -> std::io::Result<Vec<u8>> { Ok(self.0.get(name).cloned().unwrap_or_default()) }
        fn update(&mut self, name: &[u8], new: &[u8], allow: &mut dyn FnMut(&[u8]) -> bool) -> std::io::Result<()> {
            if allow(&self.read(name)?) { self.0.insert(name.into(), new.into()); }
            Ok(())
        }
        fn turn(&mut self, _: Option<&[u8]>) {}
    }
    struct Direct<'a>(&'a Issuer);
    impl Http for Direct<'_> {
        fn get(&mut self, url: &str, _: usize, _: u64) -> Result<Vec<u8>, Error> { self.0.public_key(&url[BASE.len()..]).map(Vec::from).ok_or(Error::Network) }
        fn post(&mut self, _: &str, media: &str, _: &str, body: &[u8], _: usize, _: u64) -> Result<Reply, Error> { Ok(self.0.answer(media, body, &[], NOW.load(Relaxed), |_| true)) }
        fn loopback(&self) -> bool { false }
    }
    let (c, rng, now, t) = (Count::default(), &mut Rng::new(3), NOW.load(Relaxed), TokenType::of::<V192>().unwrap());
    let key = IssuerKey::generate(t, now - DAY..now + 90 * DAY, rng).unwrap();
    let (ek, public) = (c.of(|| key.origin_key()), key.public_key().to_vec());
    let origin = || Origin::new(t, ("i.example", "s.example"), vec![OriginKey::from_bytes(&ek).unwrap()], vec![], SpentMemory::default()).unwrap();
    let (origin, other, issuer) = (origin(), origin(), Issuer::new("/r", vec![key]).unwrap());
    c.of(|| other.with_contexts(9, &[1; 32]).unwrap());
    let challenge = c.of(|| origin.challenge(now).unwrap());
    c.is(&[3, 2, 1]);
    let list = publish(History::Launch, BASE, &issuer.directory(), now).unwrap().list.unwrap();
    let mut client = OnDemand::<V192, _>::open(MemoryStore::default(), "i.example", list.clone(), &public, b"", move || now).unwrap();
    let token = c.of(|| client.token("s.example", challenge.as_bytes(), rng, |body| Ok(c.of(|| issuer.answer(ON_DEMAND, body, &[], now, |_| true)))).unwrap());
    c.of(|| origin.redeem(token.as_bytes(), now).unwrap());
    // Nonce, ticket, input, Blind (4), the issuer (2), Finalize (5), cancel and header.
    c.is(&[2, 16, 2]);
    let settings = Settings { secret: Some([5; 32].into()), ..Settings::new(t, "i.example", BASE, list, "s.example") };
    let mut client = c.of(|| Client::new(settings, Map::default(), Direct(&issuer)).unwrap().with_clock(|| NOW.load(Relaxed)));
    c.of(|| client.refill(rng).unwrap());
    c.of(|| client.held().unwrap());
    NOW.fetch_add(DAY, Relaxed);
    c.of(|| client.authorize("https://s.example/", 401, challenge.as_bytes(), rng).unwrap().unwrap());
    c.is(&[2, 50, 2, 8]);
}
