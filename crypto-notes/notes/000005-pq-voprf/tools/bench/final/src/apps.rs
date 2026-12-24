//! Argon2id, tokens and passwords, through the interfaces that applications call.
use crate::{Case, Rng, case, sum};
use std::rc::Rc;
use sylvanite::guarded;
use sylvanite::Single;
use sylvanite::passwords::{Door, Failures, Key, Memory, Quota, Rate, Route, SecretKey, Service, Step, Store, Stretch};
use sylvanite::tokens::logic::kind::{form, request_media, response_media};
use sylvanite::tokens::logic::machine::*;
use sylvanite::tokens::logic::{accept::Cell, desk::Io};
use sylvanite::tokens::{Issuer, IssuerKey, Origin, OriginKey, SpentMemory, Steps as Client, TokenType, defaults};

fn sizes(name: &str, list: &[(&str, usize)]) -> String {
    list.iter().map(|(a, b)| format!("{name} size {a}\t{b}\n")).collect()
}

fn mean(f: impl Fn(u64) -> usize) -> usize {
    (0..8).map(f).sum::<usize>() / 8
}

/// A case whose preparation and call share clones of the values named.
macro_rules! add {
    ($out:ident, $name:expr, $samples:expr, $reps:expr, [$($v:ident),*], $k:ident => { $($prepare:tt)* } $call:expr) => {{
        $(let $v = $v.clone();)*
        $out.push(case($name, $samples, $reps, move |$k| {
            $(let $v = $v.clone();)*
            $($prepare)*
            Box::new(move || $call)
        }));
    }};
}

/// Argon2id as code/sylvanite calls it, at the default costs.
pub fn primitives(out: &mut Vec<Case>) -> String {
    use argon2::{Algorithm, Argon2, Block, Params, Version};
    let bytes = |k, n| {
        let mut b = vec![0; n];
        Rng(k).fill(&mut b);
        b
    };
    let (kib, passes, lanes) = (1 << 16, 3, 4);
    assert!(Stretch::new(kib, passes, lanes).unwrap() == Stretch::default());
    add!(out, "Argon2id".into(), 5, 1, [], k => { let (x, salt) = (bytes(k, 48), bytes(!k, 32)); } guarded(|| {
        let params = Params::new(kib, passes, lanes, Some(48)).unwrap();
        let (mut memory, mut y) = (vec![Block::default(); params.block_count()], [0; 48]);
        Argon2::new(Algorithm::Argon2id, Version::V0x13, params).hash_password_into_with_memory(&x, &salt, &mut y, &mut memory).unwrap();
        memory.iter_mut().for_each(zeroize::Zeroize::zeroize);
        sum(&y)
    }));
    sizes("Argon2id", &[("KiB", kib as _), ("passes", passes as _), ("lanes", lanes as _)])
}

const NOW: u64 = 1 << 31;

/// A token client whose records are in memory and whose key and list come at once.
struct Local(Client, [Vec<u8>; 6], Rc<Vec<u8>>, Rng, Vec<u8>, u64);

impl Local {
    /// Runs until a request is to be sent, which it returns, or to the end; if `pause`, until the key is held.
    fn go(&mut self, mut action: Io, pause: bool) -> Vec<u8> {
        loop {
            let event = match action {
                Io::Read(r, _) if pause && r[0] == FAILURES => return Vec::new(),
                Io::File => Event::Bytes(self.4.clone()),
                Io::Read(r, _) => Event::Bytes(self.1[r[0] as usize].clone()),
                Io::Swap(r, _, _, new) | Io::Put(r, _, new) => {
                    self.1[r[0] as usize] = new;
                    Event::Flag(true)
                }
                Io::Get(..) => Event::Bytes(self.2.to_vec()),
                Io::Post(_, _, body, ..) | Io::Header(body) => return body,
                Io::Fail(e) => panic!("{e:?}"),
                _ => return Vec::new(),
            };
            action = self.0.step(event, self.5, &mut self.3);
        }
    }

    fn start(&mut self, op: u8, field: &[u8]) -> Vec<u8> {
        self.0.renew(op, b"o.example").unwrap();
        self.5 = if op == SHOW { NOW + 86400 } else { NOW };
        let action = self.0.start(field, self.5, &mut self.3);
        self.go(action, true)
    }

    fn request(&mut self) -> Vec<u8> {
        self.go(Io::Read(vec![FAILURES], 0), false)
    }
}

pub fn tokens(out: &mut Vec<Case>, scheme: &str) -> String {
    let name = format!("tokens {scheme}");
    let n = |x: &str| format!("{name} {x}");
    let t = TokenType::from_name(scheme).unwrap();
    let (form, tags) = (form(&t.kind), vec![b"\0\x08\0\x01\0\x04tier".to_vec()]);
    let secret = IssuerKey::generate(t, NOW - 86400..NOW + 30 * 86400, &mut Rng(1)).unwrap();
    let pk = Rc::new(secret.public_key().to_vec());
    let (key_len, ek, x) = (secret.key_ref().len(), secret.origin_key(), tags.clone());
    let origin = Rc::new(move || {
        let key = OriginKey::from_bytes(&ek).unwrap();
        Origin::new(t, ("i.example", "o.example"), vec![key], x.clone(), SpentMemory::default()).unwrap()
    });
    let issuer = Rc::new(Issuer::new("/token-request", vec![secret]).unwrap());
    let field = Rc::new(origin().challenge(NOW).unwrap().into_bytes());
    let (i, x) = (issuer.clone(), tags.clone());
    let answer = Rc::new(move |r: &[u8]| { let r = i.answer(str::from_utf8(&request_media(form)).unwrap(), r, &x, NOW, |_| true); (r.status, r.body) });
    let p = pk.clone();
    // A client that has checked the key, or loaded it from the record given.
    let client = Rc::new(move |stored: &[u8], k| {
        let mut config = defaults(t.kind, "i.example", "https://i.example");
        let extensions = if t.kind.tagged { tags[0].clone() } else { Vec::new() };
        (config.sealed, config.cells) = (true, vec![Cell { info: b"o.example".to_vec(), extensions }]);
        let mut c = Local(Client::open(config, &[1; 32], REFILL, b"").unwrap(), Default::default(), p.clone(), Rng(k), sylvanite::tokens::logic::lists::dated(NOW, &issuer.directory()), NOW);
        c.1[KEY as usize] = stored.to_vec();
        c.start(REFILL, &[0]);
        c
    });
    let stored = Rc::new(client(b"", 0).1[KEY as usize].clone());
    let requests: Rc<Vec<_>> = Rc::new((0..8).map(|k| client(&stored, k).request()).collect());
    let finish = move |c: &mut Local, r: Vec<u8>| {
        let action = c.0.step(Event::Reply(200, response_media(form), r), NOW, &mut c.3);
        c.go(action, false);
    };
    let mut c = client(&stored, 9);
    let request = c.request();
    let (status, response) = answer(&request);
    assert_eq!(status, 200);
    let response_len = response.len();
    finish(&mut c, response);
    let token = Rc::new(c.start(SHOW, &field));
    add!(out, n("check key"), 5, 1, [client], k => {} sum(&client(b"", k).1[KEY as usize]));
    add!(out, n("load stored key"), 5, 2, [client, stored], k => {} sum(&client(&stored, k).1[KEY as usize]));
    add!(out, n("request"), 15, 1, [client, stored], k => { let mut c = client(&stored, k); } sum(&c.request()));
    add!(out, n("issue"), 7, 1, [answer, requests], k => {} sum(&answer(&requests[k as usize % 8]).1));
    add!(out, n("finalize"), 5, 1, [client, stored, answer], k => {
        let mut c = client(&stored, k);
        let r = answer(&c.request()).1;
    } { finish(&mut c, r); sum(&c.1[WALLET as usize]) });
    add!(out, n("redeem"), 7, 4, [origin, token], _k => { let o = origin(); } { o.redeem(&token, NOW).unwrap(); 0 });
    // A change in the ciphertext (past the header), and one in the last Merkle sibling.
    for (what, last) in [("refuse, ciphertext changed", false), ("refuse, Merkle path changed", true)] {
        add!(out, n(what), 7, 2, [answer, requests], k => {
            let mut r = requests[k as usize % 8].clone();
            let at = if last { r.len() - 1 - t.kind.tagged as usize * 10 } else { 7 + 67 * 31 };
            r[at] ^= 1;
        } { let status = answer(&r).0; assert_ne!(status, 200); status as u64 });
    }
    let list = [("public key", pk.len()), ("stored key", stored.len()), ("token-key", key_len), ("request", mean(|k| requests[k as usize].len())),
        ("response", response_len), ("Authorization value", token.len()), ("outputs", t.kind.outputs as usize)];
    sizes(&name, &list)
}

pub fn passwords<S: Single>(out: &mut Vec<Case>) -> String {
    let name = format!("passwords {}", S::NAME);
    let n = |x: &str| format!("{name} {x}");
    let (sk, pk) = SecretKey::generate::<S>(&mut Rng(1)).unwrap();
    let key = Key::validate::<S>(&pk, sk.key_ref()).unwrap();
    let (pk_len, stored_len) = (pk.len(), key.to_stored().len());
    // wasm32-unknown-unknown has no clock.
    let rate = Rate { burst: 1 << 30, every_ms: 1 };
    let quota = move || Quota::new([rate; 2], 1 << 20).with_clock(|| 0);
    // Services are made anew for each call, so that no request is a repeat.
    let service = Rc::new(move || Service::new(b"shop", vec![sk.clone()], quota(), quota()).unwrap());
    let failures = Failures::in_memory().with_rate(rate, || 0);
    let local = Memory::default();
    sylvanite::passwords::init(&local, &mut Rng(2)).unwrap();
    let web = Rc::new(Door::open(b"shop", vec![key], Stretch::default(), Memory::default(), &local, failures).unwrap());
    web.finish(web.enrol(b"ann", b"pw", &mut Rng(3)).unwrap(), |r, m| service().answer(r, m), &mut Rng(4)).unwrap();
    let (w, record) = (web.clone(), web.records().get(b"ann").unwrap().unwrap());
    let check = Rc::new(move |k| if let Ok(Step::Send(_, m, c)) = w.check(b"ann", b"pw", &mut Rng(k)) { (m, c) } else { panic!() });
    let asks: Rc<Vec<_>> = Rc::new((0..8).map(|k| check(k).0).collect());
    add!(out, n("harden, request"), 15, 1, [check], k => {} sum(&check(k).0));
    add!(out, n("harden, answer"), 7, 1, [service, asks], k => { let s = service(); } sum(&s.answer(Route::Evaluate, &asks[k as usize % 8]).unwrap()));
    add!(out, n("harden, finish"), 5, 1, [service, check, web], k => {
        let (msg, c) = check(k);
        let answer = service().answer(Route::Evaluate, &msg).unwrap();
    } { drop(web.resume(c, Ok(answer), &mut Rng(k)).unwrap()); 0 });
    let head = move |m: &[u8]| m.len() - S::MIN_REQUEST_LEN;
    for (what, how) in [("refuse, Merkle path changed", 0), ("refuse, random bytes", 1)] {
        add!(out, n(what), 7, 2, [service, asks], k => {
            let (s, mut bad) = (service(), asks[k as usize % 8].clone());
            *bad.last_mut().unwrap() ^= 1;
            let at = head(&bad);
            if how == 1 {
                Rng(k).fill(&mut bad[at..]);
            }
        } { s.answer(Route::Evaluate, &bad).unwrap_err(); 0 });
    }
    let list = vec![("key", pk_len), ("stored key", stored_len), ("harden up", mean(|k| asks[k as usize].len())),
        ("harden down", service().answer(Route::Evaluate, &asks[0]).unwrap().len()), ("harden record", record.len())];

    sizes(&name, &list)
}
