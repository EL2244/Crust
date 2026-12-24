//! The issuer, the origin, the token clients, the password service and web server, and the operations of code/bridge, as they ship.
use super::api::{Mixed, Rng, keys};
use crate::{Case, Env, apart};
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use sylvanite::scheme::{Dispatch, Entropy};
use sylvanite::tokens::logic::auth::{Credential, read_offers, write_credential};
use sylvanite::tokens::logic::message::{Token, challenge_digest, token_input};
use sylvanite::tokens::logic::sha256::sha256;
use sylvanite::tokens::*;
use sylvanite::{MemoryStore, P192T, Server, Single, V192, V192T, add_check, passwords as pw};
use sylvanite_bridge::{handles::Table, ops};
use sylvanite_core::params::DIGEST_BYTES;
use sylvanite_ct::{guard::guarded, public_slice};

const DAY: u64 = 86400;
const NOW: u64 = 20000 * DAY + DAY / 2;
const PUBLIC: &[u8] = include_bytes!("../../../../vectors/bin/V192-pk.bin");

/// A message, which is public once it is sent.
fn sent(x: &[u8]) -> Vec<u8> {
    let v = x.to_vec();
    public_slice(&v);
    v
}

fn secret_key<S: Single>(e: &mut Env) -> (Vec<u8>, Vec<u8>) {
    let (mut sk, short) = keys::<S>();
    e.valid(&mut sk[2..2 + DIGEST_BYTES]);
    (sk, short)
}

fn stored(key: &[u8]) -> Vec<u8> {
    let head = [&0x5303u16.to_be_bytes()[..], &(NOW - DAY).to_be_bytes(), &(NOW + 90 * DAY).to_be_bytes()].concat();
    add_check(&[&head, key].concat()).unwrap().to_vec()
}

fn origin(key: &[u8]) -> Origin {
    let keys = vec![OriginKey::from_bytes(key).unwrap()];
    Origin::new(TokenType::of::<V192>().unwrap(), ("i", "s"), keys, vec![], SpentMemory::default()).unwrap()
}

/// Seed 0: all but the last byte of the authenticator are right.
fn near_token(e: &mut Env) {
    let token = |digest, key_id, auth| Token { kind: 0x5303, nonce: [1; 32], digest, key_id, auth };
    let (o, digest, key_id, right) = e.kept("origin", |e| {
        let sk = keys::<V192>().0;
        e.secret(&sk[2..2 + DIGEST_BYTES]);
        let server = Server::<V192>::from_bytes(&sk).unwrap();
        let o = origin(&stored(&server.evaluation_key()));
        let digest = challenge_digest(&read_offers(o.challenge(NOW).unwrap().as_bytes())[0].challenge);
        let key_id = sha256(server.key_ref().as_bytes());
        (o, digest, key_id, server.evaluate(&token_input(&token(digest, key_id, [0; DIGEST_BYTES])), b"").unwrap())
    });
    let token = token(*digest, *key_id, e.near(right.as_bytes()).try_into().unwrap());
    let field = sent(&write_credential(&Credential { token, extensions: vec![] }));
    assert_eq!(e.run(|| o.redeem(&field, NOW)), Err(Error::Forged));
}

struct Direct(Issuer, fn());

impl Direct {
    fn answer(&self, media: &str, body: &[u8]) -> Result<Reply, Error> {
        let r = apart(|| self.0.answer(media, &sent(body), &[], NOW, |_| true));
        self.1();
        Ok(Reply { body: sent(&r.body), ..r })
    }
}

impl Http for Direct {
    fn get(&mut self, url: &str, _: usize, _: u64) -> Result<Vec<u8>, Error> {
        self.0.public_key(url.trim_start_matches("https://i")).map(Vec::from).ok_or(Error::Network)
    }
    fn post(&mut self, _: &str, media: &str, _: &str, body: &[u8], _: usize, _: u64) -> Result<Reply, Error> {
        self.answer(media, body)
    }
    fn loopback(&self) -> bool {
        false
    }
}

#[derive(Default)]
struct Kept(BTreeMap<Vec<u8>, Vec<u8>>);

impl Records for Kept {
    fn read(&mut self, name: &[u8]) -> std::io::Result<Vec<u8>> {
        Ok(self.0.get(name).cloned().unwrap_or_default())
    }
    fn update(&mut self, name: &[u8], new: &[u8], allow: &mut dyn FnMut(&[u8]) -> bool) -> std::io::Result<()> {
        if allow(&self.read(name)?) {
            self.0.insert(name.to_vec(), new.to_vec());
        }
        Ok(())
    }
    fn turn(&mut self, _: Option<&[u8]>) {}
}

/// A token on demand under a redemption context, spent twice, and one fetched a day ahead.
fn tokens(e: &mut Env) {
    static CLOCK: AtomicU64 = AtomicU64::new(NOW);
    let (sk, context, mac) = (stored(&secret_key::<V192>(e).0), e.secrets(32, |x| x as u8 | 1), e.secrets(32, |x| x as u8 | 1));
    let rng = &mut Rng::new(e, 4000);
    let key = e.run(|| IssuerKey::from_bytes(&sk, PUBLIC.into())).unwrap();
    let shared = e.run(|| key.origin_key());
    let [plain, bound] = [0; 2].map(|_| e.run(|| origin(&shared)));
    let bound = e.run(|| bound.with_contexts(3600, context.as_array().unwrap())).unwrap();
    e.run(|| key.to_bytes());
    let issuer = Direct(Issuer::new("/r", vec![key]).unwrap(), e.around()[2]);
    let list = publish(History::Launch, "https://i", &issuer.0.directory(), NOW).unwrap().list.unwrap();
    let mut c = OnDemand::<V192, _>::open(MemoryStore::default(), "i", list.clone(), PUBLIC, b"", || NOW).unwrap();
    let challenge = e.run(|| bound.challenge(NOW)).unwrap();
    let token = e.run(|| c.token("s", challenge.as_bytes(), rng, |b| issuer.answer(ON_DEMAND, b))).unwrap();
    assert_eq!([0; 2].map(|_| e.run(|| bound.redeem(token.as_bytes(), NOW))), [Ok(()), Err(Error::Spent)]);
    let mut s = Settings::new(TokenType::of::<V192>().unwrap(), "i", "https://i", list, "s");
    (s.secret, s.batch) = (Some((*mac.as_array().unwrap()).into()), 2);
    CLOCK.store(NOW, Relaxed);
    let mut c = e.run(|| Client::new(s, Kept::default(), issuer)).unwrap().with_clock(|| CLOCK.load(Relaxed));
    assert_eq!(e.run(|| c.refill(rng)), Ok(2));
    CLOCK.store(NOW + DAY, Relaxed);
    let challenge = plain.challenge(NOW + DAY).unwrap();
    let token = e.run(|| c.authorize("https://s/p", 401, challenge.as_bytes(), rng)).unwrap().unwrap();
    assert_eq!(e.run(|| plain.redeem(token.as_bytes(), NOW + DAY)), Ok(()));
    e.run(|| c.forget(rng)).unwrap();
    e.run(|| drop((c, plain, bound)));
}

/// Records, which are public.
#[derive(Default)]
struct Shown(Mutex<BTreeMap<Vec<u8>, Vec<u8>>>);

impl pw::Store for Shown {
    fn get(&self, name: &[u8]) -> pw::Result<Option<Vec<u8>>> {
        Ok(self.0.lock().unwrap().get(name).cloned())
    }
    fn swap(&self, name: &[u8], _: Option<&[u8]>, new: Option<&[u8]>) -> pw::Result<()> {
        self.0.lock().unwrap().insert(name.to_vec(), sent(new.unwrap()));
        Ok(())
    }
}

fn pair<S: Single>(e: &mut Env) -> (pw::SecretKey, pw::Key) {
    let (sk, short) = secret_key::<S>(e);
    let stored = add_check(&[&[S::ID], &sk[..]].concat()).unwrap();
    let secret = e.run(|| pw::SecretKey::from_bytes(&stored)).unwrap();
    let key = pw::Key::from_stored(&sylvanite_pw::refs::stored(secret.key_ref(), &short).unwrap()).unwrap();
    (secret, key)
}

/// Enrolment, right and wrong passwords, an unknown name, a change, a new key and a reset, with Argon2id (allow.supp).
fn passwords(e: &mut Env) {
    let ((old, a), (new, b)) = (pair::<P192T>(e), pair::<V192T>(e));
    let (one, two) = (e.secrets(12, |x| x as u8 & !1), e.secrets(12, |x| x as u8 | 1));
    let rng = &mut Rng::new(e, 8000);
    let quotas = [pw::Quota::accounts(), pw::Quota::moves()].map(|q| q.with_clock(|| NOW * 1000));
    let [accounts, moves] = quotas;
    e.run(|| new.to_bytes());
    let service = pw::Service::new(b"shop", vec![new, old], accounts, moves).unwrap();
    let local = pw::Memory::default();
    e.run(|| pw::init(&local, rng)).unwrap();
    let door = e.run(|| pw::Door::open(b"shop", vec![a.clone()], pw::Stretch::MIN, Shown::default(), &local, pw::Failures::in_memory())).unwrap();
    macro_rules! visit {
        ($what:ident($($x:expr),*)) => {{
            let mut step = e.run(|| door.$what($($x,)* rng));
            loop {
                step = match step {
                    Ok(pw::Step::Send(route, m, call)) => {
                        let answer = e.run(|| service.answer(route, &sent(&m))).map(|r| sent(&r));
                        e.run(|| door.resume(call, answer, rng))
                    }
                    Ok(pw::Step::Changing(n)) => e.run(|| door.renew(n, rng)),
                    last => break last.and_then(|x| e.run(|| door.finish(x, |_, _| unreachable!(), rng))),
                }
            }
        }};
    }
    visit!(enrol(b"ann", &one)).unwrap();
    for name in [b"ann", b"bob"] {
        assert!(visit!(check(name, &two)).is_err());
    }
    visit!(change(b"ann", &one, &two)).unwrap();
    e.run(|| door.set_keys(vec![b, a], pw::Stretch::MIN)).unwrap();
    let stale = visit!(check(b"ann", &two)).unwrap().1.unwrap();
    visit!(renew(stale)).unwrap();
    visit!(reset(b"ann", &one)).unwrap();
}

/// A call that mixes the caller's coins with the system's.
fn init(e: &mut Env) {
    let (rng, local) = (&mut Mixed(Rng::new(e, 100)), pw::Memory::default());
    e.run(|| pw::init(&local, rng)).unwrap();
    e.show(&pw::Store::get(&local, b"").unwrap().unwrap())
}

impl sylvanite_core::error::Rand for Rng {
    fn draw(&mut self, n: usize) -> Option<Vec<u8>> {
        let mut b = vec![0; n];
        self.fill(&mut b).ok().map(|()| b)
    }
}

fn bridge(e: &mut Env) {
    let (sk, x) = (secret_key::<V192>(e).0, e.secrets(20, |x| x as u8));
    let rng = &mut Rng(e.secrets(DIGEST_BYTES, |x| x as u8));
    let (t, name) = (&mut Table::new(), || b"V192".to_vec());
    Server::<V192>::from_bytes(&sk).unwrap().check_public_key(PUBLIC).unwrap();
    // As code/wasm calls them.
    let mut ok = |f: &mut dyn FnMut() -> ops::Reply| e.run(|| guarded(f)).ok().unwrap();
    let s = ok(&mut || ops::server::<Dispatch, ()>(t, &[name(), sk.clone()]));
    let key = ok(&mut || ops::validate::<Dispatch, ()>(t, &[name(), PUBLIC.into(), s[1].clone()]));
    let ev = ok(&mut || ops::evaluator::<Dispatch, ()>(t, &[name(), s[2].clone()]));
    let b = ok(&mut || ops::blind::<Dispatch, _, ()>(t, rng, &[key[0].clone(), vec![], x.clone()]));
    let r = ok(&mut || ops::blind_evaluate::<Dispatch, ()>(t, &[s[0].clone(), vec![], sent(&b[0])]));
    ok(&mut || ops::finalize::<Dispatch, ()>(t, &[b[1].clone(), sent(&r[0])]));
    ok(&mut || ops::evaluate::<Dispatch, ()>(t, &[ev[0].clone(), vec![], x.clone()]));
    ok(&mut || ops::free(t, &s[..1]));
}

fn generate(e: &mut Env) {
    let rng = &mut Rng(e.secrets(DIGEST_BYTES, |x| x as u8));
    e.run(|| guarded(|| ops::generate::<Dispatch, _>(rng, &[b"P192T".to_vec()]))).ok().unwrap();
}

pub fn cases() -> Vec<Case> {
    let c = |name, run, timed| Case { name, run, timed };
    vec![
        c("app_near_token", near_token as fn(&mut Env), true),
        c("app_tokens", tokens, false),
        c("app_passwords", passwords, false),
        c("app_init", init, false),
        c("app_bridge", bridge, false),
        c("x86_keygen_bridge", generate, false),
    ]
}
