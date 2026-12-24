use sylvanite_core::params::{DIGEST_BYTES, FP_BYTES, HW, REF_LEN};
use sylvanite_tokens::lists::dated;
use zeroize::Zeroizing;
use getrandom::SysRng;
use logic::auth::*;
use logic::directory::*;
use logic::json::*;
use logic::kind::{GENERIC, Kind, form, request_media, response_media};
use logic::machine::{self, Action, Event};
use logic::message::*;
use logic::{accept, accept::Cell, bytes::hex, desk, desk::Io, engine, record};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use sylvanite::scheme::Dispatch;
use logic::directory::key_path;
use sylvanite::tokens::*;

#[path = "../examples/token_client.rs"]
mod client;
#[path = "../examples/token_server.rs"]
mod server;

type E = logic::error::Error;
const WEEK: u64 = 7 * DAY;
const DAY: u64 = 86400;
const NAMES: [&str; 3] = ["V192", "V192T", "B192"];

fn unhex(s: &str) -> Vec<u8> {
    let s: Vec<u8> = s.bytes().filter(|c| !c.is_ascii_whitespace()).collect();
    s.chunks(2)
        .map(|c| u8::from_str_radix(std::str::from_utf8(c).unwrap(), 16).unwrap())
        .collect()
}

fn kind(name: &str) -> TokenType {
    TokenType::from_name(name).unwrap()
}

fn scratch(name: &str) -> PathBuf {
    let dir =
        PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("tokens-{}-{name}", std::process::id()));
    std::os::unix::fs::DirBuilderExt::mode(&mut std::fs::DirBuilder::new(), 0o700).recursive(true).create(&dir).unwrap();
    dir
}

/// An Extensions structure with one extension of type 1.
fn ext(data: &[u8]) -> Vec<u8> {
    [&(data.len() as u16 + 4).to_be_bytes()[..], &[0, 1], &(data.len() as u16).to_be_bytes(), data].concat()
}

fn gold() -> Vec<u8> {
    ext(b"gold")
}

fn silver() -> Vec<u8> {
    ext(b"silver")
}

fn same<T: std::fmt::Debug>(a: &T, b: &T) -> bool {
    format!("{a:?}") == format!("{b:?}")
}

fn dup(o: &Offer) -> Offer {
    let (challenge, token_key, extensions) = (o.challenge.clone(), o.token_key.clone(), o.extensions.clone());
    Offer { challenge, token_key, max_age: o.max_age, extensions }
}

/// Whether the offer reads back as it was written.
fn round_trip(o: &Offer) -> bool {
    let all = |o: &Offer| format!("{:?}", (&o.challenge, &o.token_key, o.max_age, &o.extensions));
    read_offers(&write_offer(o)).iter().map(all).collect::<Vec<_>>() == [all(o)]
}

/// Noon, when refills are due.
fn now() -> u64 {
    sylvanite::tokens::now() / DAY * DAY + DAY / 2
}

/// One key per type and a second, older V192 key at the end: secret, public and origin's part.
fn files() -> &'static Vec<[Vec<u8>; 3]> {
    static FILES: OnceLock<Vec<[Vec<u8>; 3]>> = OnceLock::new();
    FILES.get_or_init(|| {
        let t = now();
        let make = |n, valid| IssuerKey::generate(kind(n), valid, &mut SysRng).unwrap();
        let mut keys: Vec<_> = std::thread::scope(|s| {
            let jobs = NAMES.map(|n| s.spawn(move || make(n, t - DAY..t + 30 * DAY)));
            jobs.into_iter().map(|j| j.join().unwrap()).collect()
        });
        let last = |k: &IssuerKey| logic::sha256::sha256(k.key_ref())[31];
        let old = std::iter::repeat_with(|| make("V192", t - 30 * DAY..t + DAY)).find(|k| last(k) != last(&keys[0]));
        keys.extend(old);
        keys.iter().map(|k| [k.to_bytes().to_vec(), k.public_key().to_vec(), k.origin_key().to_vec()]).collect()
    })
}

fn load(f: &[Vec<u8>; 3]) -> IssuerKey {
    IssuerKey::from_bytes(&f[0], f[1].clone()).unwrap()
}

fn issuer() -> &'static Issuer {
    static ISSUER: OnceLock<Issuer> = OnceLock::new();
    ISSUER.get_or_init(|| Issuer::new("/token-request", files().iter().map(load).collect()).unwrap())
}

fn listed() -> Directory {
    read_directory(&issuer().directory()).ok().unwrap()
}

fn public(path: &[u8]) -> Vec<u8> {
    issuer().public_key(str::from_utf8(path).unwrap()).unwrap().to_vec()
}

fn media(form: u8) -> String {
    String::from_utf8(request_media(form)).unwrap()
}

fn offer(o: &Origin, now: u64) -> Offer {
    read_offers(o.challenge(now).unwrap().as_bytes()).remove(0)
}

fn directory() -> Consistent {
    shipped(listed(), WEEK).unwrap()
}

/// Cells for origin.example: one for each extensions value, or one for a type that takes none.
fn settings(name: &str, issuer: &str, extensions: &[Vec<u8>]) -> accept::Config {
    let mut c = defaults(kind(name).kind, issuer, "https://issuer.example");
    let values = if c.kind.tagged { extensions } else { &[vec![]] };
    c.cells = values.iter().map(|x| Cell { info: "origin.example".into(), extensions: x.clone() }).collect();
    c
}

fn origin(name: &str, period: u64, spent: Option<&std::path::Path>) -> Origin {
    let keys = files().iter().map(|f| OriginKey::from_bytes(&f[2]).unwrap()).collect();
    let (names, values) = (("issuer.example", "origin.example"), vec![gold(), silver()]);
    let o = match spent {
        Some(dir) => Origin::new(kind(name), names, keys, values, SpentFiles::open(dir.join(name)).unwrap()),
        None => Origin::new(kind(name), names, keys, values, SpentMemory::default()),
    };
    if period == 0 { o.unwrap() } else { o.unwrap().with_contexts(period, &[7; 32]).unwrap() }
}

fn newest(name: &str) -> Entry {
    current(&directory(), kind(name).kind.value, now()).unwrap()
}

/// The body of a 200, or else the status, which comes without a body.
fn answer(request: &[u8], t: u64) -> Result<Vec<u8>, u16> {
    let shape = read_request(request).map_or(0, |r| form(&r.kind));
    let r = issuer().answer(&media(shape), request, &[gold(), silver()], t, |_| true);
    assert!(r.status == 200 || r.body.is_empty());
    if r.status == 200 { Ok(r.body) } else { Err(r.status) }
}

fn serving(e: &Entry, o: &Offer) -> accept::Config {
    let mut c = defaults(TokenType::new(e.kind).unwrap().kind, str::from_utf8(&o.challenge.issuer).unwrap(), "https://i");
    let extensions = if c.kind.tagged { o.extensions.clone() } else { vec![] };
    (c.cells, c.failures) = (vec![Cell { info: o.challenge.origin_info.clone(), extensions }], 1000);
    c
}

/// A client with its records in memory.
struct Local {
    client: Steps,
    records: [Vec<u8>; HW],
    kind: Kind,
    list: Vec<u8>,
    /// Changes the public key on its way.
    alter: fn(Vec<u8>) -> Vec<u8>,
    fetched: usize,
    /// The clock, and its jump at the next read of the record with this number.
    clock: u64,
    stall: Option<(u8, u64)>,
}

impl Local {
    fn new(config: accept::Config, secret: u8) -> Self {
        let kind = config.kind;
        let client = Steps::open(config, &[secret; 32], machine::SHOW, b"").unwrap();
        Local { client, records: Default::default(), kind, list: issuer().directory(), alter: |pk| pk, fetched: 0, clock: 0, stall: None }
    }

    /// A client that knows one key and has a cell for the offer.
    fn under(e: &Entry, o: &Offer) -> Self {
        let list = write_directory(&Directory { uri: "/r".into(), keys: vec![e.clone()] });
        Local { list, ..Self::new(serving(e, o), 0) }
    }

    /// Runs until a Post or the end.
    fn go(&mut self, mut io: Io) -> Result<Io, Error> {
        loop {
            let event = match io {
                Io::Read(r, _) => {
                    self.clock += self.stall.take_if(|s| s.0 == r[0]).map_or(0, |s| s.1);
                    Event::Bytes(self.records[r[0] as usize].clone())
                }
                Io::Swap(r, _, old, new) => {
                    assert_eq!(self.records[r[0] as usize], old);
                    self.records[r[0] as usize] = new;
                    Event::Flag(true)
                }
                Io::Put(r, _, new) => (self.records[r[0] as usize] = new, Event::Flag(true)).1,
                Io::File => Event::Bytes(dated(self.clock, &self.list)),
                Io::Get(url, ..) => {
                    self.fetched += 1;
                    let at = url.windows(12).position(|w| w == b"/.well-known").unwrap();
                    Event::Bytes((self.alter)(public(&url[at..])))
                }
                Io::Fail(e) => return Err(e.into()),
                other => return Ok(other),
            };
            io = self.client.step(event, self.clock, &mut SysRng);
        }
    }

    fn begin(&mut self, op: u8, field: &[u8], origin: &[u8], now: u64) -> Result<Io, Error> {
        self.clock = now;
        self.client.renew(op, origin)?;
        let io = self.client.start(field, now, &mut SysRng);
        self.go(io)
    }

    fn show(&mut self, o: &Offer, now: u64) -> Result<Io, Error> {
        self.begin(machine::SHOW, &write_offer(o), b"origin.example", now)
    }

    /// Refills the first cell, also if that was done in this period or is under way.
    fn request(&mut self, now: u64) -> Result<Vec<u8>, Error> {
        [machine::DONE, desk::LEASE].iter().for_each(|&r| self.records[r as usize].clear());
        match self.begin(machine::REFILL, &[0], b"", now)? {
            Io::Post(_, _, body, ..) => Ok(body),
            _ => panic!("no request"),
        }
    }

    fn finalize(&mut self, response: &[u8]) -> Result<Vec<Credential>, Error> {
        let reply = Event::Reply(200, response_media(form(&self.kind)), response.to_vec());
        let action = self.client.step(reply, self.clock, &mut SysRng);
        self.go(action)?;
        Ok(self.held())
    }

    fn held(&self) -> Vec<Credential> {
        let held = record::read_wallet(&self.records[machine::WALLET as usize]).unwrap().held;
        held.into_iter().map(|x| Credential { token: x.token, extensions: x.extensions }).collect()
    }
}

fn obtain(e: &Entry, o: &Offer) -> Vec<Credential> {
    let mut c = Local::under(e, o);
    let request = c.request(now()).unwrap();
    c.finalize(&answer(&request, now()).unwrap()).unwrap()
}

/// Tokens for a challenge with a context, which the library's client does not take: the digest is put into its plan.
fn bound(e: &Entry, o: &Offer) -> Vec<Credential> {
    let (mut c, mut local) = (engine::new::<Dispatch>(serving(e, o), [0; 32]).ok().unwrap(), Local::under(e, o));
    let mut a = engine::begin(&mut c, machine::REFILL, &[0], b"", now());
    let machine::At::DueRead(p) = &mut c.at else { panic!() };
    p.digest = challenge_digest(&o.challenge);
    loop {
        let ev = match a {
            Action::Read(r) => Event::Bytes(local.records[r as usize].clone()),
            Action::Swap(r, _, new) => (local.records[r as usize] = new, Event::Flag(true)).1,
            Action::List => Event::Bytes(dated(now(), &local.list)),
            Action::Get(..) => Event::Bytes(public(&key_path(e))),
            Action::Post(_, f, body, _) => Event::Reply(200, response_media(f), answer(&body, now()).unwrap()),
            Action::Count(_) => return local.held(),
            inner => {
                let mut coins = vec![0; engine::coins::<Dispatch>(&c, &inner).unwrap()];
                getrandom::fill(&mut coins).unwrap();
                a = engine::inner::<Dispatch>(&mut c, inner, Some(coins), now());
                continue;
            }
        };
        a = engine::resume(&mut c, ev, now());
    }
}

fn altered(c: &Credential, at: usize) -> Credential {
    let mut b = write_token(&c.token);
    b[at] ^= 1;
    Credential { token: read_token(&b).unwrap(), extensions: c.extensions.clone() }
}

fn redeem(o: &Origin, c: &Credential, now: u64) -> Result<(), Error> {
    o.redeem(&write_credential(c), now)
}

fn challenge(kind: u16, issuer: &str, context: &[u8], origin_info: &str) -> Challenge {
    Challenge { kind, issuer: issuer.into(), context: context.into(), origin_info: origin_info.into() }
}

#[test]
fn the_table_of_types() {
    for value in 0..=u16::MAX {
        let Ok(TokenType { scheme, kind: k }) = TokenType::new(value) else { continue };
        let s = scheme.shape();
        assert!(s.verifiable && value == 0x5300 | scheme.code() as u16 && s.parameters == logic::kind::parameters(value));
        assert_eq!(
            (k.outputs, k.tagged, k.key_len, k.max_public_key, k.min_request, k.max_request, k.response),
            (s.outputs, s.tagged, s.key_ref, s.max_public_key, s.min_request, s.max_request, s.response)
        );
    }
}

#[test]
fn rfc9577_challenge_vectors() {
    let context = &unhex("476ac2c935f458e9b2d7af32dacfbd22dd6023ef5887a789f1abe004e79bb5bb")[..];
    for (context, origins, digest) in [
        (
            context,
            "origin.example",
            "8e1d5518ec82964255526efd8f9db88205a8ddd3ffb1db298fcc3ad36c42388f",
        ),
        (
            &[][..],
            "origin.example",
            "11e15c91a7c2ad02abd66645802373db1d823bea80f08d452541fb2b62b5898b",
        ),
        (
            &[][..],
            "",
            "b741ec1b6fd05f1e95f8982906aec1612896d9ca97d53eef94ad3c9fe023f7a4",
        ),
        (
            context,
            "",
            "b85fb5bc06edeb0e8e8bdb5b3bea8c4fa40837c82e8bcaf5882c81e14817ea18",
        ),
        (
            context,
            "foo.example,bar.example",
            "a2a775866b6ae0f98944910c8f48728d8a2735b9157762ddbf803f70e2e8ba3e",
        ),
    ] {
        let c = challenge(2, "issuer.example", context, origins);
        assert_eq!(hex(&challenge_digest(&c)), digest.as_bytes());
        assert!(same(&read_challenge(&write_challenge(&c)).unwrap(), &c));
    }
}

#[test]
fn rfc9577_header_vectors() {
    let one = "PrivateToken challenge=\"AAEADmlzc3Vlci5leGFtcGxlIIo-g6M9mABdLzC-9Bn6a_TNXGAF42sShbu0zNQPpLODAA5vcmlnaW4uZXhh\
        bXBsZQ==\", token-key=\"67H-0zgxA2HAjQx1dpaWcSluBemaF9eSbfwopT-r1In6wPgryoYkmmaPOlv6s3TJ\",\
        unknownChallengeAttribute=\"ignore-me\", max-age=\"10\"";
    let two = "PrivateToken challenge=\"AAIADmlzc3Vlci5leGFtcGxlIIo-g6M9mABdLzC-9Bn6a_TNXGAF42sShbu0zNQPpLODAA5vcmlnaW4uZXhh\
        bXBsZQ==\", token-key=\"MIIB\",unknownChallengeAttribute=\"ignore-me\", max-age=\"10\"";
    let grease = "Basic realm=\"grease\", PrivateToken challenge=\"AACsw7JXlcY2_Z3YsSmCOUq7qHd9NZeOh3_IhIiSohcjMEWsJaPVXAfFTv5j\
        cpc_7gBz53_GG_GauIDyDt9dYnUC\", token-key=\"hW3j\"";
    let types = |field: &str| {
        read_offers(field.as_bytes())
            .iter()
            .map(|c| c.challenge.kind)
            .collect::<Vec<_>>()
    };
    assert_eq!(types(two), [2]);
    assert_eq!(types(&format!("{two}, {one}")), [2, 1]);
    assert_eq!(types(&format!("{grease}, {one}")), [1]);
    assert_eq!(
        types(&format!(
            "Basic realm=\"a, PrivateToken \\\" x\", Bearer abc=, {one}"
        )),
        [1]
    );
    let c = read_offers(one.as_bytes()).remove(0);
    let bytes = "0001000e6973737565722e6578616d706c65208a3e83a33d98005d2f30bef419fa6bf4cd5c6005e36b1285bbb4ccd40fa4b383
        000e6f726967696e2e6578616d706c65";
    assert_eq!(write_challenge(&c.challenge), unhex(bytes));
    let key =
        "ebb1fed338310361c08d0c7576969671296e05e99a17d7926dfc28a53fabd489fac0f82bca86249a668f3a5bfab374c9";
    assert_eq!((c.token_key.clone(), c.max_age), (Some(unhex(key)), Some(10)));
    assert!(round_trip(&c));
    assert!(types(&format!("{one}, max-age=11")).is_empty());
}

#[test]
fn malformed_structures() {
    let good = challenge(0x5303, "i.example", b"", "a.example,B.example:443");
    assert!(
        allows_origin(&good.origin_info, b"b.example")
            && allows_origin(&good.origin_info, b"A.example:443")
            && !allows_origin(&good.origin_info, b"example")
    );
    let b = write_challenge(&good);
    assert!((0..b.len()).all(|n| read_challenge(&b[..n]).is_err()));
    assert!(read_challenge(&[&b[..], &[0]].concat()).is_err());
    assert!(read_challenge(&unhex("5303 0001 61 01 00 0000")).is_err());
    for (issuer, origins) in [("", ""), ("u@i", ""), ("i", "a,"), ("i", "a, b")] {
        assert!(!challenge_ok(&challenge(0x5303, issuer, b"", origins)));
    }
    for bad in [
        "",
        "00",
        "0001",
        "000400010001",
        "0008 0002 0000 0001 0000",
        "0000 00",
    ] {
        assert!(!is_extensions(&unhex(bad)), "{bad}");
    }
    assert!(is_extensions(&unhex("0008 0001 0000 0001 0000")));
    assert!(is_extensions(&ext(&[0; 250])) && !is_extensions(&ext(&[0; 251])));
    for plain in [1, 2, 0x5300, 0x5301, 0x5302, 0x5306, 0x5311, 0x5313, 0x5325, 0x5333, 0x5403] {
        assert_eq!(TokenType::new(plain).err(), Some(Error::Unsupported));
    }
    let n = kind("V192").kind.min_request;
    let request = |head: &[u8], len| [head, &vec![0; len]].concat();
    let four = (n as u32 | 0x8000_0000).to_be_bytes();
    let eight = (n as u64 | 0xc000_0000_0000_0000).to_be_bytes();
    assert!(read_request(&request(&[&[0x53, 3, 0], &four[..]].concat(), n)).is_ok());
    assert!(read_request(&request(&[&[0x53, 3, 0], &eight[..]].concat(), n)).is_err());
    assert!(read_request(&request(&[&[0x53, 3, 0], &four[..]].concat(), n + 1)).is_err());
    assert!(read_request(&request(&[&[0x53, 3, 0], &four[..]].concat(), n - 1)).is_err());
    assert!(read_request(&[0x53, 3, 0, 0]).is_err());
    assert!(read_request(&[0x53, 3, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]).is_err());
    for field in [
        "",
        "Basic x",
        "PrivateToken",
        "PrivateToken token=\"AAAA\"",
        "PrivateToken token=?",
    ] {
        assert!(read_credential(field.as_bytes()).is_err());
    }
}

#[test]
fn all_types_end_to_end() {
    std::thread::scope(|s| {
        for name in NAMES {
            s.spawn(move || {
                let (k, o, now) = (kind(name).kind, origin(name, 0, None), now());
                let c = offer(&o, now);
                let mut config = settings(name, "issuer.example", &[gold()]);
                config.failures = 100;
                let mut client = Local::new(config, 0);
                let request = client.request(now).unwrap();
                let parsed = read_request(&request).unwrap();
                assert_eq!(write_request(k.value, parsed.truncated, &parsed.blinded, &parsed.extensions), request);
                let mut charged = 0;
                let charge = |n| {
                    charged = n;
                    false
                };
                assert_eq!(issuer().answer(&media(form(&k)), &request, &[gold()], now, charge).status, 429);
                assert_eq!(charged, k.outputs);
                let response = answer(&request, now).unwrap();
                assert_eq!(response.len(), k.response);
                assert_eq!(client.finalize(&response).unwrap().len(), k.outputs);
                assert_eq!(client.show(&c, now).err(), Some(Error::Empty), "for the next period");
                let mut shown = 0;
                while let Ok(Io::Header(x)) = client.show(&c, now + DAY) {
                    assert_eq!(redeem(&o, &altered(&read_credential(&x).unwrap(), 145), now), Err(Error::Forged));
                    assert_eq!(o.redeem(&x, now), Ok(()));
                    assert_eq!(o.redeem(&x, now), Err(Error::Spent));
                    shown += 1;
                }
                assert_eq!(shown, k.outputs);
                // Changed requests and responses.
                for at in [7 + 67 * 31, request.len() / 2, parsed.blinded.len()] {
                    let mut bad = request.clone();
                    bad[at] ^= 4;
                    assert_eq!(answer(&bad, now), Err(422), "{name} {at}");
                }
                let verify = Some(Error::Oprf(sylvanite::Error::Verify));
                for at in [20, response.len() - 60, response.len() - 1] {
                    let mut bad = answer(&client.request(now).unwrap(), now).unwrap();
                    bad[at] ^= 1;
                    assert_eq!(client.finalize(&bad).err(), verify, "{name} {at}");
                    bad[at] ^= 1;
                    assert_eq!(client.finalize(&bad).err(), Some(Error::Store), "no second try");
                }
                client.request(now).unwrap();
                assert_eq!(client.finalize(&response).err(), verify);
                let mut bad = client.request(now).unwrap();
                bad[7] ^= 1;
                assert!(answer(&bad, now).map_or(true, |r| client.finalize(&r).is_err()));
                assert!(client.held().is_empty());
            });
        }
    });
}

#[test]
fn every_token_field_is_checked() {
    let (o, now) = (origin("V192", 0, None), now());
    let x = obtain(&newest("V192"), &offer(&o, now)).remove(0);
    for (at, e) in [(1, Error::Unsupported), (2, Error::Forged), (40, Error::Challenge), (70, Error::NoKey), (98, Error::Forged)] {
        assert_eq!(redeem(&o, &altered(&x, at), now), Err(e));
    }
    assert_eq!(redeem(&o, &x, now + 30 * DAY), Err(Error::NoKey));
    assert_eq!(redeem(&origin("B192", 0, None), &x, now), Err(Error::Unsupported));
    assert_eq!(redeem(&o, &x, now), Ok(()));
}

#[test]
fn keys_rotation_and_storage() {
    let (now, listed) = (now(), &listed().keys);
    let (new, old) = (&listed[0], &listed[3]);
    let at = |t| current(&directory(), 0x5303, t);
    assert!(same_entry(&at(now).unwrap(), new) && same_entry(&at(now - 2 * DAY).unwrap(), old) && at(now + 31 * DAY).is_none());
    let client = |secret| {
        let mut config = settings("V192", "issuer.example", &[]);
        config.sealed = true;
        Local::new(config, secret)
    };
    let changes: [fn(Vec<u8>) -> Vec<u8>; 3] = [
        |_| public(&key_path(&crate::listed().keys[3])),
        |pk| [&pk[..100], &[pk[100] ^ 1], &pk[101..]].concat(),
        |pk| [&pk[..pk.len() - 1000], &[pk[pk.len() - 1000] ^ 1], &pk[pk.len() - 999..]].concat(),
    ];
    for alter in changes {
        let mut c = Local { alter, ..client(1) };
        assert_eq!(c.request(now).err(), Some(Error::Oprf(sylvanite::Error::Verify)));
        assert!(c.records[1].is_empty());
    }
    // How often a client that starts with this record fetches the key.
    let fetches = |record: &[u8], secret, t| {
        let mut c = client(secret);
        c.records[1] = record.to_vec();
        c.request(t).unwrap();
        (c.fetched, c.records[1].clone())
    };
    let (n, stored) = fetches(b"", 1, now);
    assert_eq!([n, fetches(&stored, 1, now).0, fetches(&stored, 2, now).0, fetches(&stored, 1, now - 2 * DAY).0], [1, 0, 1, 1]);
    for at in [100, stored.len() - 50, stored.len() - 1] {
        let mut bad = stored.clone();
        bad[at] ^= 1;
        assert_eq!(fetches(&bad, 1, now), (1, stored.clone()));
    }
    let o = origin("V192", 0, None);
    let c = offer(&o, now);
    let mut loaded = client(1);
    loaded.records[1] = stored;
    let request = loaded.request(now).unwrap();
    assert_eq!(redeem(&o, &loaded.finalize(&answer(&request, now).unwrap()).unwrap()[0], now), Ok(()));

    // Tokens under the old key are good until it expires, and the client then drops them.
    let mut early = client(1);
    let mut request = early.request(now - 2 * DAY).unwrap();
    let x = early.finalize(&answer(&request, now).unwrap()).unwrap().remove(0);
    assert_eq!(x.token.key_id, key_id(old));
    assert_eq!(redeem(&o, &x, now + 2 * DAY), Err(Error::NoKey));
    assert_eq!(redeem(&o, &x, now), Ok(()));
    assert_eq!(early.show(&c, now + 2 * DAY).err(), Some(Error::Empty));
    let next = early.request(now + 2 * DAY).unwrap();
    assert!(early.finalize(&answer(&next, now).unwrap()).unwrap().len() == 1 && early.fetched == 2);
    assert_eq!(answer(&request, now + 2 * DAY), Err(422));
    request[2] = key_id(new)[31];
    assert_eq!(answer(&request, now), Err(422));

    // Parts of different keys, damaged keys, a key for less than a window and one key twice do not load.
    assert!(IssuerKey::from_bytes(&files()[3][0], files()[0][1].clone()).is_err());
    for (i, at) in [(0, 1), (0, 9), (0, 60), (2, 17), (2, 70)] {
        let mut torn = files()[0].clone();
        torn[i][at] ^= 1;
        assert!(IssuerKey::from_bytes(&torn[0], torn[1].clone()).is_err() || OriginKey::from_bytes(&torn[2]).is_err());
    }
    assert_eq!(Issuer::new("/token-request", files().iter().rev().map(load).collect()).unwrap().directory().len(), issuer().directory().len());
    assert!(Issuer::new("/", vec![IssuerKey::generate(kind("V192"), 0..DAY, &mut SysRng).unwrap()]).is_err());
    assert!(Issuer::new("/", [0, 0].map(|i| load(&files()[i])).into()).is_err());
}

#[test]
fn extension_policy() {
    let (o, key, now) = (origin("V192T", 0, None), newest("V192T"), now());
    let other = ext(b"user 17");
    let mut c = offer(&o, now);
    let choose = |c: &Offer, allowed: &[Vec<u8>]| {
        let offers = read_offers(&write_offer(c));
        accept::choose(&settings("V192T", "issuer.example", allowed), &offers, b"origin.example").map(|i| allowed[i].clone())
    };
    assert_eq!(choose(&c, &[silver()]), Err(E::Challenge));
    assert_eq!(choose(&c, &[silver(), gold()]), Ok(gold()));
    let x = obtain(&key, &c).remove(0);
    let with = |extensions| Credential { token: x.token.clone(), extensions };
    assert_eq!(redeem(&o, &with(silver()), now), Err(Error::Forged));
    assert_eq!(redeem(&o, &with(other.clone()), now), Err(Error::Extensions));
    assert_eq!(redeem(&o, &with(vec![]), now), Err(Error::Extensions));
    assert_eq!(redeem(&o, &x, now), Ok(()));
    c.extensions = vec![];
    assert_eq!(choose(&c, &[silver()]), Ok(silver()));
    assert_eq!(choose(&c, &[]), Err(E::Challenge));
    c.extensions = other;
    let request = Local::under(&key, &c).request(now).unwrap();
    assert_eq!(answer(&request, now), Err(422));
    // The proof binds the extensions.
    let r = read_request(&request).unwrap();
    assert_eq!(answer(&write_request(r.kind.value, r.truncated, &r.blinded, &gold()), now), Err(422));
}

#[test]
fn choosing_a_challenge() {
    let now = now();
    let c = offer(&origin("V192", 0, None), now);
    let with = |a: &accept::Config, field: &[u8], origin: &str| {
        accept::choose(a, &read_offers(field), origin.as_bytes()).map(|i| accept::digest(a, &a.cells[i]))
    };
    let choose = |field: &[u8], origin, issuer| with(&settings("V192", issuer, &[]), field, origin);
    // Fields that an origin could make unique to a client.
    let field = |issuer, info| write_offer(&Offer { challenge: challenge(0x5303, issuer, b"", info), ..dup(&c) });
    for info in ["origin.example,alice.example", "oRigin.example", "origin.example:443", ""] {
        let f = field("issuer.example", info);
        assert_eq!(choose(&f, "origin.example", "issuer.example"), Err(E::Challenge));
        let wider = accept::Config { cells: vec![Cell { info: info.into(), extensions: vec![] }], ..settings("V192", "issuer.example", &[]) };
        assert!(with(&wider, &f, "origin.example:443").is_ok());
        assert_eq!(with(&wider, &f, "third.example").is_ok(), info.is_empty());
    }
    assert!(choose(&field("Issuer.example", "origin.example"), "origin.example", "issuer.example").is_err());
    let (plain, digest) = (write_offer(&c), challenge_digest(&c.challenge));
    let both = |a: &[u8], b: &[u8]| [a, b", ", b].concat();
    let bound = write_offer(&offer(&origin("V192", 600, None), now));
    assert_eq!(choose(&both(&bound, &plain), "origin.example", "issuer.example"), Ok(digest));
    assert!(choose(&plain, "ORIGIN.example", "issuer.example").is_ok());
    assert_eq!(choose(&plain, "other.example", "issuer.example"), Err(E::Challenge));
    assert_eq!(choose(&plain, "origin.example", "other.example"), Err(E::Challenge));
    let other = write_offer(&offer(&origin("B192", 0, None), now));
    assert_eq!(choose(&other, "origin.example", "issuer.example"), Err(E::Unsupported));
    assert_eq!(choose(&both(&other, &plain), "origin.example", "issuer.example"), Ok(digest));
    let unlisted = write_offer(&Offer { token_key: Some(vec![3; REF_LEN]), ..dup(&c) });
    assert_eq!(choose(&both(&unlisted, &other), "origin.example", "issuer.example"), Ok(digest), "token-key is ignored");
    assert!(choose(&write_offer(&Offer { token_key: None, ..c }), "origin.example", "issuer.example").is_ok());
}

#[test]
fn directory_policy() {
    let entry = |id, from, to| {
        let token_key = [&[3][..], &[id; DIGEST_BYTES]].concat();
        Entry {
            kind: 0x5303,
            key: token_key,
            not_before: from * DAY,
            not_after: to * DAY,
        }
    };
    let dir = |keys: &[Entry]| Directory {
        uri: "/r".into(),
        keys: keys.to_vec(),
    };
    let p = WEEK;
    let id = |e: &Entry| Some(e.key[1]);
    let now = |l: &Consistent, day| current(l, 0x5303, day * DAY).map(|e| e.key[1]);
    let (a, b, c) = (entry(1, 0, 20), entry(2, 10, 30), entry(3, 20, 40));
    let good = dir(&[c.clone(), b.clone(), a.clone()]);
    assert!(same(&read_directory(&write_directory(&good)).unwrap(), &good));
    assert!(shipped(good.clone(), p).is_ok());
    assert!(
        shipped(dir(&[entry(3, 19, 40), b.clone(), a.clone()]), p).is_err(),
        "three at a time"
    );
    assert!(shipped(dir(&[entry(1, 0, 6)]), p).is_err());
    assert!(shipped(dir(&[entry(1, 20, 40), a.clone()]), p).is_err() && shipped(dir(&[c.clone(), a.clone()]), p).is_ok(), "one key twice");

    assert!(shipped(dir(&[a.clone(), b.clone()]), p).is_err(), "oldest first");
    assert!(
        shipped(dir(&[entry(2, 6, 30), a.clone()]), p).is_err(),
        "less than a window apart"
    );

    // An issuer refuses two keys that are valid together and share the truncated id.
    let twin = |from| (0..u16::MAX).map(|i| Entry { key: [&a.key[..9], &i.to_be_bytes(), &a.key[11..]].concat(), ..entry(1, from, 30) })
        .find(|e| e.key != a.key && key_id(e)[31] == key_id(&a)[31]).unwrap();
    assert_eq!([twin(19), twin(20), b.clone()].map(|e| logic::issuer::keys_ok(&[e, a.clone()])), [false, true, true]);

    let last = shipped(good.clone(), p).unwrap();
    assert_eq!([2, 10, 20, 40].map(|day| now(&last, day)), [id(&a), id(&b), id(&c), None]);

    let key = &String::from_utf8(sylvanite_tokens::b64::encode(&[&[3][..], &[1; DIGEST_BYTES]].concat())).unwrap();
    let parse = |keys: &str| {
        read_directory(format!(r#"{{"issuer-request-uri":"/r","token-keys":[{keys}]}}"#).as_bytes())
    };
    let item = |t: u32, key: &str, rest: &str| format!(r#"{{"token-type":{t},"token-key":"{key}"{rest}}}"#);
    let window = r#","not-before":1,"not-after":2"#;
    assert_eq!(
        parse(&[item(2, "MI", ""), item(0x5303, key, window)].join(","))
            .unwrap()
            .keys
            .len(),
        1
    );
    assert!(parse(&item(0x5303, key, r#","not-before":1"#)).is_err());
    assert!(parse(&item(0x5303, key, r#","not-before":2,"not-after":2"#)).is_err());
    // The key fills whole groups, so padding is an error.
    assert!(!key.ends_with('=') && parse(&item(0x5303, &format!("{key}="), window)).is_err());
    assert!(parse(&item(0x5304, key, window)).is_err());
    assert!(parse(&item(0x5313, key, window)).unwrap().keys.is_empty());
    assert!(parse(&item(0x53f3, "x", "")).unwrap().keys.is_empty());
    assert!(parse(&item(0x5303, "Aw==", window)).is_err());
    assert!(read_directory(b"[]").is_err() && read_directory(&[b' '; 70000]).is_err());
}

#[test]
fn failure_budget() {
    let (mut c, now) = (Local::new(settings("V192", "issuer.example", &[]), 0), now());
    for t in 0..10 {
        let request = c.request(now + t).unwrap();
        c.finalize(&answer(&request, now).unwrap()).unwrap();
    }
    // Sessions that are never finished count too.
    (0..8).for_each(|t| drop(c.request(now + 100 + t).unwrap()));
    assert_eq!(c.request(now + 200), Err(Error::Budget));
    assert_eq!(c.request(now + 99 + DAY), Err(Error::Budget));
    assert!(c.request(now + 100 + DAY).is_ok());
    // A stalled operation neither rewrites the count nor sends.
    let count = c.records[machine::FAILURES as usize].clone();
    c.stall = Some((machine::FAILURES, 3001));
    assert_eq!(c.request(now + 102 + DAY), Err(Error::Network));
    assert_eq!(c.records[machine::FAILURES as usize], count);
    c.stall = Some((machine::FAILURES, 3000));
    assert!(c.request(now + 102 + DAY).is_ok());
}

#[test]
fn lists_keep_their_rules() {
    let entry = |id, from, to| Entry { kind: 0x5303, key: [&[3][..], &[id; DIGEST_BYTES]].concat(), not_before: from * DAY, not_after: to * DAY };
    let text = |uri: &str, keys: &[&Entry]| write_directory(&Directory { uri: uri.into(), keys: keys.iter().map(|&e| e.clone()).collect() });
    let (a, b) = (entry(1, 0, 60), entry(2, 30, 80));
    let mut state = publish(History::New, "https://i", &text("/r", &[&a]), DAY).unwrap().state;
    let mut update = |keys: &[&Entry], day| {
        let out = publish(History::State(&state), "https://i", &text("/r", keys), day * DAY).ok()?;
        state = out.state;
        Some(out.list)
    };
    assert!(update(&[&entry(3, 9, 40), &a], 2).is_none(), "short notice");
    assert!(update(&[&entry(3, 29, 80), &a], 2).is_none(), "the older key ends over 30 days later");
    assert_eq!(update(&[&b, &a], 8), Some(None), "a first version waits");
    let list = update(&[&b, &a], 9).unwrap().unwrap();
    assert_eq!([8, 16, 17, 7].map(|d| current_key(&list, kind("V192"), d * DAY)), [Ok(a.key.clone()), Ok(a.key.clone()), Err(Error::Directory), Err(Error::Directory)]);
    assert!(update(&[&a], 10).is_none(), "withdrawn");
    assert!(update(&[&b, &a], 2).is_none(), "the clock went back");
    assert!(update(&[&a], 29).is_none(), "dropped just before its start");
    assert!(update(&[&b], 59).is_none(), "dropped before its end");
    assert!(update(&[&b], 60).is_some());
    assert!(update(&[&entry(1, 90, 120), &b], 70).is_none(), "a key serves one entry");
    let again = |keys: &[&Entry]| publish(History::Again(&state), "https://i", &text("/r", keys), 70 * DAY).map(|p| p.list);
    assert_eq!([again(&[&entry(3, 71, 99), &b]), again(&[&entry(1, 71, 99), &b]), again(&[&entry(3, 71, 99)])], [Ok(None), Err(Error::Directory), Err(Error::Directory)]);
    let announced = publish(History::State(&state), "https://i", &text("/r", &[&entry(4, 90, 120), &b]), 70 * DAY).unwrap().state;
    let withdrawn = publish(History::State(&announced), "https://i", &text("/r", &[&b]), 71 * DAY);
    assert_eq!(withdrawn.err(), Some(Error::Directory), "withdrawn, though no older key reaches its start");
    state[20] ^= 1;
    assert_eq!(publish(History::State(&state), "https://i", &text("/r", &[&b]), 70 * DAY).err(), Some(Error::Store));
    assert_eq!(publish(History::Launch, "http://i", &text("/r", &[]), 1).err(), Some(Error::Malformed));
    assert_eq!(publish(History::State(b"x"), "https://i", &text("/r", &[]), DAY).err(), Some(Error::Store));
    let takes = |uri: &str| publish(History::Launch, "https://i", &text(uri, &[]), 1).is_ok();
    assert!(takes("https://i/r") && !takes("https://elsewhere/r"));
    let long = |len: usize| Directory { uri: [b"/".to_vec(), vec![b'a'; len - text("/", &[]).len()]].concat(), keys: vec![] };
    assert_eq!([8, 7].map(|n| takes(str::from_utf8(&long(MAX_LEN - n).uri).unwrap())), [true, false]);
}

#[test]
fn on_demand() {
    use sylvanite::{MemoryStore, V192, V192T};
    static DAYS: AtomicUsize = AtomicUsize::new(0);
    let (clock, list) = (|| now() + DAYS.load(Relaxed) as u64 * DAY, || dated(now() - 2 * DAY, &issuer().directory()));
    let open = |extensions: &[u8]| OnDemand::<V192T, _>::open(MemoryStore::default(), "issuer.example", list(), &files()[1][1], extensions, clock).unwrap();
    assert!(OnDemand::<V192, _>::open(MemoryStore::default(), "issuer.example", list(), &files()[3][1], b"", clock).is_err());
    let (o, mut c) = (origin("V192T", 600, None), open(&gold()));
    let field = o.challenge(now()).unwrap();
    let ask = |c: &mut OnDemand<V192T, MemoryStore>, site, reply: Option<(u16, usize)>| {
        let fixed = |(status, n)| Reply { status, body: vec![0; n], content_type: "application/private-token-response".into() };
        c.token(site, field.as_bytes(), &mut SysRng, |b| Ok(reply.map_or_else(|| issuer().answer(ON_DEMAND, b, &[gold()], now(), |_| true), fixed)))
    };
    let token = ask(&mut c, "origin.example:443", None).unwrap();
    assert_eq!([0, 0].map(|_| o.redeem(token.as_bytes(), now())), [Ok(()), Err(Error::Spent)]);
    assert_eq!(ask(&mut c, "other.example", None).err(), Some(Error::Challenge));
    assert_eq!(ask(&mut open(&silver()), "origin.example", None).err(), Some(Error::Challenge), "the site does not choose the extensions");
    assert_eq!(ask(&mut open(b"x"), "origin.example", None).err(), Some(Error::Malformed));
    // Refusals leave nothing open and do not count; wrong answers do.
    assert!((0..70).all(|i| ask(&mut c, "origin.example", Some([(429, FP_BYTES + DIGEST_BYTES), (200, 9)][i % 2])).err() == Some(Error::Refused)));
    let wrong = [0; 3].map(|_| ask(&mut c, "origin.example", Some((200, FP_BYTES + DIGEST_BYTES))).err().unwrap());
    assert_eq!(wrong, [Error::Oprf(sylvanite::Error::Verify), Error::Oprf(sylvanite::Error::Verify), Error::Budget]);
    DAYS.store(6, Relaxed);
    assert_eq!(ask(&mut c, "origin.example", None).err(), Some(Error::Directory));
    // The key changes.
    let at = std::sync::Arc::new(AtomicUsize::new(2));
    let (back, field) = (at.clone(), origin("V192", 0, None).challenge(now()).unwrap());
    let mut c = OnDemand::<V192, _>::open(MemoryStore::default(), "issuer.example", list(), &files()[3][1], b"", move || now() - back.load(Relaxed) as u64 * DAY).unwrap();
    at.store(0, Relaxed);
    assert_eq!(c.token("origin.example", field.as_bytes(), &mut SysRng, |_| panic!()).err(), Some(Error::NoKey));
}

#[test]
fn a_replaced_lock_stops_writes() {
    let dir = scratch("relock");
    SpentFiles::create(&dir).unwrap();
    let store = std::sync::Arc::new(SpentFiles::open(&dir).unwrap());
    assert_eq!(store.insert(&[1; 32], 100, 1), Ok(()));
    std::fs::write(dir.join("new"), b"").unwrap();
    std::fs::rename(dir.join("new"), dir.join("store")).unwrap();
    assert!(store.insert(&[2; 32], 100, 1) == Err(Error::Store) && store.stopped());
}

#[test]
fn double_spending() {
    let (dir, now) = (scratch("spent"), now());
    SpentFiles::create(&dir.join("B192")).unwrap();
    assert!(SpentFiles::create(&dir.join("B192")).is_err(), "made once");
    let o = origin("B192", 0, Some(&dir));
    let tokens = obtain(&newest("B192"), &offer(&o, now));
    let accepted = AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| {
                accepted.fetch_add(
                    tokens[..20].iter().filter(|x| redeem(&o, x, now).is_ok()).count(),
                    Relaxed,
                )
            });
        }
    });
    assert_eq!(accepted.into_inner(), 20);
    assert!(SpentFiles::open(dir.join("B192")).is_err(), "the store is locked");
    drop(o);
    // A restart after a partial write.
    let log = std::fs::read_dir(dir.join("B192"))
        .unwrap()
        .map(|f| f.unwrap().path())
        .find(|p| !p.ends_with("store"));
    let log = log.unwrap();
    std::fs::write(&log, [std::fs::read(&log).unwrap(), vec![9; 5]].concat()).unwrap();
    let o = origin("B192", 0, Some(&dir));
    assert!(tokens[..20].iter().all(|x| redeem(&o, x, now) == Err(Error::Spent)));
    assert!(tokens[20..].iter().all(|x| redeem(&o, x, now) == Ok(())));
    drop(o);
    let o = origin("B192", 0, Some(&dir));
    assert!(tokens.iter().all(|x| redeem(&o, x, now) == Err(Error::Spent)));

    assert!(SpentFiles::open(dir.join("expiry")).is_err(), "not created");
    ["expiry", "torn", "broken"].iter().for_each(|n| SpentFiles::create(&dir.join(n)).unwrap());
    let s = SpentFiles::open(dir.join("broken")).unwrap();
    std::fs::create_dir(dir.join("broken/9000")).unwrap();
    assert_eq!(s.insert(&[1; 32], 9000, 0), Err(Error::Store));
    assert_eq!(s.insert(&[1; 32], 9001, 0), Ok(()), "a failed open does not last");
    std::os::unix::fs::symlink("/dev/null", dir.join("broken/9002")).unwrap();
    assert_eq!(s.insert(&[2; 32], 9002, 0), Err(Error::Store));
    assert_eq!(s.insert(&[2; 32], 9001, 0), Err(Error::Store), "nothing after a failed write");
    let stores: [Box<dyn SpentStore>; 2] = [
        Box::new(SpentMemory::default()),
        Box::new(SpentFiles::open(dir.join("expiry")).unwrap()),
    ];
    for s in stores {
        assert!(s.insert(&[1; 32], 100, 50).is_ok());
        assert!(!s.insert(&[1; 32], 100, 200).is_ok());
        assert!(
            !s.insert(&[1; 32], 90, 60).is_ok(),
            "the key's window was shortened"
        );
        assert!(s.insert(&[3; 32], 150, 60).is_ok());
        assert!(s.insert(&[2; 32], 9000, 4000).is_ok());
        assert!(
            !s.insert(&[1; 32], 100, 50).is_ok(),
            "the clock ran ahead and was set back"
        );
    }
    assert!(!dir.join("expiry/100").exists() && dir.join("expiry/9000").exists());
    let s = SpentFiles::open(dir.join("torn")).unwrap();
    assert!(s.insert(&[1; 32], 9000, 0).is_ok());
    std::fs::File::options().append(true).open(dir.join("torn/9000")).unwrap().write_all(&[7; 5]).unwrap();
    assert!(s.insert(&[2; 32], 9000, 0).is_ok());
    drop(s);
    assert_eq!(SpentFiles::open(dir.join("torn")).unwrap().insert(&[2; 32], 9000, 0), Err(Error::Spent));
    let s = SpentFiles::open(dir.join("expiry")).unwrap();
    assert!(!s.insert(&[3; 32], 150, 50).is_ok() && s.insert(&[3; 32], 151, 50).is_ok());
    assert!(!dir.join("expiry/100.gone").exists());
    std::fs::remove_dir_all(dir).unwrap();
}

/// Runs again in a process of its own with few descriptors.
#[test]
fn a_store_outlives_a_lack_of_descriptors() {
    let name = "a_store_outlives_a_lack_of_descriptors";
    if std::env::var("FEW_DESCRIPTORS").is_err() {
        let mut again = Command::new("sh");
        again.args(["-c", "ulimit -n 64 && exec \"$0\" --exact \"$1\""]).arg(std::env::current_exe().unwrap()).arg(name);
        return assert!(again.env("FEW_DESCRIPTORS", "1").output().unwrap().status.success());
    }
    let dir = scratch("descriptors");
    SpentFiles::create(&dir).unwrap();
    let s = SpentFiles::open(&dir).unwrap();
    // Each round makes a log, and marks and removes the one before.
    for round in 1..7 {
        let (nonce, t) = ([round as u8; 32], round as u64 * DAY);
        let mut held: Vec<_> = std::iter::from_fn(|| std::fs::File::open("/dev/null").ok()).collect();
        held.truncate(held.len() - round % 3);
        let first = s.insert(&nonce, t + 1, t);
        drop(held);
        assert_eq!(first, if round % 3 < 2 { Err(Error::Store) } else { Ok(()) });
        assert_eq!(s.insert(&nonce, t + 1, t), if first.is_ok() { Err(Error::Spent) } else { Ok(()) });
        assert_eq!(s.insert(&nonce, t + 1, t), Err(Error::Spent));
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn periodic_contexts() {
    let (o, start) = (origin("B192", 600, None), now() / 600 * 600);
    let c = offer(&o, start + 100);
    assert_eq!(c.max_age, Some(1100));
    assert!(same(&c.challenge, &offer(&o, start + 599).challenge));
    assert!(!same(&c.challenge, &offer(&o, start + 600).challenge));
    let x = bound(&newest("B192"), &c);
    assert_eq!(redeem(&o, &x[0], start - 1), Err(Error::Challenge));
    assert_eq!(redeem(&o, &x[0], start), Ok(()));
    assert_eq!(redeem(&o, &x[0], start + 1199), Err(Error::Spent));
    assert_eq!(redeem(&o, &x[1], start + 1199), Ok(()));
    assert_eq!(redeem(&o, &x[2], start + 1200), Err(Error::Challenge));
}

fn agent() -> ureq::Agent {
    ureq::Agent::config_builder().http_status_as_error(false).proxy(None).build().into()
}

/// Serves the keys in `dir`. Returns the address.
fn start(dir: &Path, site: Option<&str>, quota: usize) -> String {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let (here, dir) = (listener.local_addr().unwrap().to_string(), dir.to_owned());
    let open = server::open(&dir, site.unwrap_or(&here), quota).unwrap();
    std::thread::spawn(move || open.serve(&dir, &listener, || ()));
    here
}

fn served(name: &str) -> PathBuf {
    let dir = scratch(name);
    std::fs::create_dir_all(dir.join("keys/0")).unwrap();
    for (i, f) in files().iter().enumerate() {
        std::fs::write(dir.join(format!("keys/0/{i}.secret")), &f[0]).unwrap();
        std::fs::write(dir.join(format!("keys/0/{i}.public")), &f[1]).unwrap();
    }
    std::fs::write(dir.join("base"), "http://issuer.example").unwrap();
    NAMES.iter().for_each(|n| SpentFiles::create(&dir.join(n)).unwrap());
    dir
}

type Web = Client<RecordFiles, client::Web>;

/// A client with the files of its periods, of the next shelf and of this one. A file is named by the digest of the record's name.
fn open(s: Settings, bearer: &str, state: &Path) -> Result<(Web, [PathBuf; 3]), Error> {
    let mut c = defaults(s.token_type.kind, &s.issuer, &s.base);
    c.cells = s.cells.iter().map(|x| Cell { info: x.info.clone(), extensions: x.extensions.clone() }).collect();
    let name = |(r, op)| hex(&logic::sha256::sha256(&desk::name(&c, r, desk::shelf(&c, op, now()))));
    let records = [(machine::DONE, machine::REFILL), (machine::WALLET, machine::REFILL), (machine::WALLET, machine::SHOW)];
    let files = records.map(|x| state.join(String::from_utf8(name(x)).unwrap()));
    Ok((Client::new(s, RecordFiles::open(state).unwrap(), client::Web(Some(bearer.repeat(4))))?.with_clock(now), files))
}

/// A refill, also if there was one in this period. Then its tokens age by a period.
fn again(client: &mut Web, [done, next, this]: &[PathBuf; 3]) -> Result<(), Error> {
    let _ = std::fs::remove_file(done);
    client.refill(&mut SysRng)?;
    let stored = std::fs::read(next).unwrap();
    let mut w = record::read_wallet(&stored[..stored.len() - 16]).unwrap();
    w.held.iter_mut().for_each(|x| x.ends -= DAY);
    std::fs::remove_file(next).unwrap();
    let (name, new) = (this.file_name().unwrap().to_str().unwrap(), record::write_wallet(&w));
    let digest: Vec<u8> = (0..32).map(|i| u8::from_str_radix(&name[2 * i..2 * i + 2], 16).unwrap()).collect();
    let check = logic::sha256::sha256(&[&digest[..], &new].concat());
    Ok(std::fs::write(this, [&new, &check[..16]].concat()).unwrap())
}

#[test]
fn shipped_lists_end() {
    let date = now() + 1234;
    let list = publish(History::Launch, "https://i", &issuer().directory(), date).unwrap().list.unwrap();
    let refill = |now| {
        let mut c = Steps::open(settings("V192", "issuer.example", &[]), &[1; 32], machine::REFILL, b"").unwrap();
        c.start(&[0], now, &mut SysRng);
        c.step(Event::Bytes(Vec::new()), now, &mut SysRng);
        matches!(c.step(Event::Bytes(list.clone()), now, &mut SysRng), Io::Read(..))
    };
    // The last period is the one whose refills start within a window of the date.
    let last = (date + WEEK + desk::CLOSE) / DAY * DAY - DAY / 2;
    assert!(refill(last) && !refill(last + DAY));
    let first = (date - DAY).div_ceil(DAY) * DAY - DAY / 2;
    assert!(refill(first) && !refill(first - DAY), "dated ahead");
}

#[test]
fn http_end_to_end() {
    let dir = served("http");
    for bad in ["# clients\n", "alice secretsecretsecret\n", "short\n"] {
        std::fs::write(dir.join("clients"), bad).unwrap();
        assert!(server::open(&dir, "s", 1).is_err());
    }
    std::fs::write(dir.join("clients"), ["alice", "bobby", "carol", "david"].map(|n| n.repeat(4) + "\n").concat()).unwrap();
    let here = start(&dir, None, 110);
    let url = |path: &str| format!("http://{here}{path}");
    let config = |name| {
        let mut s = Settings::new(kind(name), "issuer.example", &url(""), dated(now(), &issuer().directory()), &here);
        s.cells[0].extensions = if name == "V192T" { vec![0, 0] } else { vec![] };
        Settings { secret: Some(Zeroizing::new([9; 32])), ..s }
    };
    let visit = client::visit;
    for name in NAMES {
        let (mut c, files) = open(config(name), "alice", &dir.join("c").join(name)).unwrap();
        let page = url(&format!("/protected/{name}"));
        assert_eq!(visit(&mut c, &page), Err(Error::Empty));
        again(&mut c, &files).unwrap();
        assert_eq!(visit(&mut c, &page), Ok(200), "{name}");
        assert_eq!(c.refill(&mut SysRng), Ok(0));
        assert_eq!(c.held(), Ok([kind(name).kind.outputs - 1, 0]));
        c.forget(&mut SysRng).unwrap();
        assert_eq!(c.held(), Ok([0, 0]));
        assert_eq!(visit(&mut c, &url("/x")), Ok(404));
    }
    let mode = std::os::unix::fs::PermissionsExt::mode(&dir.join("c/V192").metadata().unwrap().permissions());
    assert!(mode & 0o777 == 0o700 && RecordFiles::open("/tmp").is_err());
    // 33 of 110 tokens are used. Two more batches, then refusals, which are not failed sessions.
    let (mut c, files) = open(config("B192"), "alice", &dir.join("c/B192")).unwrap();
    let errors: Vec<_> = (0..12).filter_map(|_| again(&mut c, &files).err()).collect();
    assert_eq!(errors, [Error::Refused; 10]);

    // An issuer that answers wrongly gets eight tries.
    let cheat = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let base = format!("http://{}", cheat.local_addr().unwrap());
    std::thread::spawn(move || {
        for mut s in cheat.incoming().flatten() {
            let head = b"HTTP/1.1 200 OK\r\nContent-Type: application/private-token-response\r\nContent-Length: 123\r\nConnection: close\r\n\r\n";
            let _ = s.read_exact(&mut [0; 50_000]).and(s.write_all(&[&head[..], &[0; FP_BYTES + DIGEST_BYTES]].concat())).and(s.read_to_end(&mut vec![]));
        }
    });
    let (mut c, files) = open(Settings { request_url: base + "/", ..config("V192") }, "alice", &dir.join("c/V192")).unwrap();
    let errors: Vec<_> = (0..10).map(|_| again(&mut c, &files).unwrap_err()).collect();
    assert_eq!(errors, [&[Error::Oprf(sylvanite::Error::Verify); 8][..], &[Error::Budget; 2]].concat());

    let wrong = |change: &dyn Fn(&mut Settings), bearer| {
        let mut s = config("V192");
        change(&mut s);
        let (mut c, files) = open(s, bearer, &dir.join("wrong"))?;
        again(&mut c, &files)?;
        visit(&mut c, &url("/protected/V192"))
    };
    assert_eq!(wrong(&|_| (), "bobby"), Ok(200));
    let (state, web) = (dir.join("count"), client::Web(Some("bobby".repeat(4))));
    assert_eq!(client::demand(&url("/protected/V192"), state.to_str().unwrap(), dated(sylvanite::tokens::now(), &issuer().directory()), ("issuer.example", &url("")), web).unwrap(), 200);
    // On demand, nothing goes in the clear to another host. 127.0.0.2 stands for one, since the client does not take that name.
    for (page, base) in [(url("/protected/V192").replace(".1:", ".2:"), url("")), (url("/protected/V192"), url("").replace(".1:", ".2:"))] {
        let r = client::demand(&page, state.to_str().unwrap(), vec![], ("issuer.example", &base), client::Web(None));
        assert_eq!(r.unwrap_err().to_string(), "not a loopback address");
    }
    assert_eq!(wrong(&|_| (), "nobody"), Err(Error::Refused));
    assert_eq!(wrong(&|s| s.issuer = "x".into(), "bobby"), Err(Error::Challenge));
    assert_eq!(wrong(&|s| s.token_type = kind("B192"), "bobby"), Err(Error::Unsupported));
    let elsewhere = write_directory(&Directory { uri: "http://127.0.0.1:1/".into(), ..listed() });
    assert_eq!(wrong(&|s| s.list = dated(now(), &elsewhere), "bobby"), Err(Error::Directory));
    for base in ["http://a.example", "http://127.0.0.1@a.example", "http://127.0.0.1\\@a.example", "127.0.0.1", "ftp://localhost", "http:a.example/://localhost"] {
        assert_eq!(wrong(&|s| s.base = base.into(), "bobby"), Err(Error::Malformed));
    }
    // Requests that find no server are not failed sessions.
    assert!((0..9).all(|_| wrong(&|s| s.base = "http://127.0.0.1:1".into(), "bobby") == Err(Error::Network)));
    assert_eq!(wrong(&|_| (), "bobby"), Ok(200));

    // The clock passes the deadline at any reading after the start of a visit: the client releases no token.
    let (page, late) = (url("/protected/B192"), || open(config("B192"), "david", &dir.join("late")).unwrap());
    let (mut c, files) = late();
    again(&mut c, &files).unwrap();
    for jump in 1..8 {
        let reads = AtomicUsize::new(0);
        let mut c = late().0.with_clock(move || now() + 301 * (reads.fetch_add(1, Relaxed) >= jump) as u64);
        assert_eq!(visit(&mut c, &page).is_ok(), jump == 7, "{jump}");
    }
    // A writer waits for the lock of its record, and of no other.
    let held = std::fs::File::create(files[2].with_extension("lock")).unwrap();
    held.lock().unwrap();
    again(&mut c, &files).unwrap();
    let release = std::thread::spawn(move || (std::thread::sleep(std::time::Duration::from_millis(600)), std::time::Instant::now(), drop(held)).1);
    assert_eq!(visit(&mut c, &page), Ok(200));
    let end = std::time::Instant::now();
    assert!(release.join().unwrap() < end);
    // Visits that overlap all get tokens.
    std::thread::scope(|s| {
        let all: Vec<_> = (0..8).map(|_| s.spawn(|| visit(&mut late().0, &page))).collect();
        all.into_iter().for_each(|v| assert_eq!(v.join().unwrap(), Ok(200)));
    });

    let post = |media: &str, body: &[u8]| {
        let r = agent().post(url("/token-request")).header("Authorization", format!("Bearer {}", "carol".repeat(4)));
        let mut r = r.header("Content-Type", media).send(body).unwrap();
        (r.status().as_u16(), r.body_mut().read_to_vec().unwrap())
    };
    let (single, amortized, generic) = (&media(0), &media(1), &media(GENERIC));
    let c = read_offers(agent().get(url("/protected/V192")).call().unwrap().headers()["WWW-Authenticate"].as_bytes());
    let begin = |name, extensions| {
        let e = newest(name);
        let o = Offer { challenge: Challenge { kind: e.kind, ..c[0].challenge.clone() }, extensions, ..dup(&c[0]) };
        let mut client = Local::under(&e, &o);
        (client.request(now()).unwrap(), client)
    };
    let ((one, mut pending), (two, _)) = (begin("V192", vec![]), begin("V192T", vec![0, 0]));
    let (many, mut more) = begin("B192", vec![]);
    let join = |r: &[&[u8]]| join_requests(&r.iter().map(|x| x.to_vec()).collect::<Vec<_>>());
    let mut bad = two.clone();
    bad[1000] ^= 1;
    assert_eq!([post("text/plain", &one).0, post(amortized, &one).0, post(single, &many).0], [415; 3]);
    for body in [&one[..500], &bad, &[&one[..2], &[!one[2]], &one[3..]].concat()] {
        assert_eq!(post(single, body), (422, vec![]));
    }
    assert_eq!(post(single, &vec![0; 200_000]).0, 413);
    let batches: [&[&[u8]]; 5] = [&[&one[..]; 17], &[&bad], &[], &[&two, &two], &[&many[..]; 4]];
    assert_eq!((post(generic, &one).0, batches.map(|b| post(generic, &join(b)).0)), (422, [422, 400, 400, 200, 429]));
    let (code, body) = post(generic, &join(&[&one, &bad, &many]));
    assert_eq!(code, 206);
    let types = NAMES.map(|n| kind(n).kind);
    let parts = split_responses(&body, &types).unwrap();
    assert!(split_responses(&body, &types[..2]).is_err());
    assert!(split_responses(&body, &[types[2], types[1], types[0]]).is_err());
    assert!(parts[1].is_none());
    assert_eq!(more.finalize(parts[2].as_ref().unwrap()).unwrap().len(), 31);
    let x = pending.finalize(parts[0].as_ref().unwrap()).unwrap().remove(0);
    let show = |x: &Credential| agent().get(url("/protected/V192")).header("Authorization", write_credential(x)).call().unwrap().status().as_u16();
    assert_eq!((show(&altered(&x, 120)), show(&x), show(&x)), (401, 200, 401));
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn rotation_writes_lawful_lists() {
    let (dir, t) = (scratch("rotate").join("d"), now());
    server::init(&dir, "https://i", t).unwrap();
    let count = || std::fs::read_dir(dir.join("keys")).unwrap().count();
    let before = count();
    for days in [13, 999] {
        assert!(server::rotate(&dir, t + days * DAY, t).is_err() && count() == before, "{days}");
    }
    // A new key can by chance share its truncated id with the old one. Then rotate refuses, and is tried again.
    assert!((0..3).any(|_| server::rotate(&dir, t + 19 * DAY, t).is_ok()) && count() == before + 1);
    let other = |d| server::publisher(&dir.with_file_name("p"), "https://i", &issuer().directory(), if d == 0 { "publish-new" } else { "publish" }, t + d * DAY).is_ok() && dir.with_file_name("p/list").exists();
    assert_eq!([other(0), other(7), other(8)], [false, false, true], "a new history waits");
    server::relist(&dir, t + 20 * DAY).unwrap();
    assert!((0..3).any(|_| server::rotate(&dir, t + 42 * DAY, t + 27 * DAY).is_ok()) && count() == before + 1);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_key_serves_one_entry() {
    let later = |i: usize| {
        let mut b = sylvanite::strip_check(&files()[0][i]).unwrap().to_vec();
        b[2..18].copy_from_slice(&[40, 80].map(|d| (now() + d * DAY).to_be_bytes()).concat());
        sylvanite::add_check(&b).unwrap().to_vec()
    };
    let both = vec![load(&files()[0]), load(&[later(0), files()[0][1].clone(), vec![]])];
    assert!(matches!(Issuer::new("/", both), Err(Error::Directory)));
    let keys = [&files()[0][2], &later(2)].map(|k| OriginKey::from_bytes(k).unwrap()).into();
    assert!(Origin::new(kind("V192"), ("i", ""), keys, vec![], SpentMemory::default()).is_err());
}

/// Copies of `good` with a few bytes changed, inserted, removed or repeated.
fn mutants(good: &[u8], count: usize) -> impl Iterator<Item = Vec<u8>> {
    const PIECES: [&[u8]; 16] = [
        b"\"",
        b",",
        b"=",
        b"\\",
        b" ",
        b"\t",
        b"\r\n",
        b"\xc3\xa9",
        b"\xe2\x80\x83",
        b"\xff\xff",
        b"\0",
        b"[",
        b"{",
        b"18446744073709551615",
        b"-1e999",
        b"PrivateToken ",
    ];
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    let mut below = move |n: usize| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x >> 11) as usize % n.max(1)
    };
    (0..count).map(move |_| {
        let mut b = good.to_vec();
        for _ in 0..1 + below(4) {
            // Half of the changes fall on the ends, where long messages keep their structure.
            let at = [
                below(b.len() + 1),
                below(b.len() + 1),
                below(16),
                b.len().saturating_sub(below(16)),
            ][below(4)];
            let at = at.min(b.len());
            let end = (at + below(40)).min(b.len());
            match below(6) {
                0 if at < b.len() => b[at] ^= 1 << below(8),
                1 if at < b.len() => b[at] = below(256) as u8,
                2 => drop(b.splice(at..at, PIECES[below(16)].iter().copied())),
                3 => drop(b.drain(at..end)),
                4 => drop(b.splice(at..at, b[at..end].repeat(1 + below(200)))),
                _ => b.truncate(if below(8) == 0 { at } else { b.len() }),
            }
        }
        b
    })
}

#[test]
fn mutated_messages() {
    let (t, n) = (now(), 200_000);
    let o = origin("V192T", 600, None);
    let c = offer(&o, t);
    for b in mutants(&write_challenge(&c.challenge), n) {
        assert!(read_challenge(&b).map_or(true, |x| write_challenge(&x) == b));
    }
    let a = settings("V192T", "issuer.example", &[gold()]);
    for f in mutants(&[b"Basic realm=\"a,b\", ", &write_offer(&c)[..]].concat(), n) {
        let offers = read_offers(&f);
        let _ = accept::choose(&a, &offers, b"origin.example");
        assert!(offers.iter().all(round_trip));
    }
    let good = write_credential(&bound(&newest("V192T"), &c)[0]);
    for f in mutants(&good, n / 10) {
        assert!(read_credential(&f).map_or(true, |x| write_credential(&x) == good || o.redeem(&f, t).is_err()));
    }

    let request = Local::under(&newest("V192T"), &c).request(t).unwrap();
    let write = |r: &Request| write_request(r.kind.value, r.truncated, &r.blinded, &r.extensions);
    for b in mutants(&request, n / 100) {
        if let Ok(r) = read_request(&b) {
            assert_eq!(write(&r), b);
            assert!(b == request || answer(&b, t).is_err());
        }
    }
    for b in mutants(&join_requests(&[request.clone(), request.clone()]), n / 20) {
        assert!(split_requests(&b).map_or(true, |r| join_requests(&r.iter().map(write).collect::<Vec<_>>()) == b));
    }
    let v = kind("V192").kind;
    for b in mutants(&join_responses(&[v.value; 3], &[Some(vec![1; FP_BYTES + DIGEST_BYTES]), None, Some(vec![2; FP_BYTES + DIGEST_BYTES])]), n) {
        assert!(split_responses(&b, &[v; 3]).map_or(true, |r| join_responses(&[v.value; 3], &r) == b));
    }

    for b in mutants(&issuer().directory(), n / 4) {
        let Ok(x) = read_directory(&b) else { continue };
        let other = serde_json::from_str::<serde_json::Value>(&String::from_utf8_lossy(&b));
        assert!(other.as_ref().err().is_none_or(|e| e.to_string().contains("out of range")), "{other:?}");
        assert!(same(&read_directory(&write_directory(&x)).unwrap(), &x));
        if let Ok(y) = shipped(x, WEEK) {
            [0, t, t + DAY, u64::MAX].into_iter().for_each(|when| drop(current(&y, v.value, when)));
        }
    }
}

#[test]
fn mutated_http_requests() {
    let dir = served("raw");
    let here = start(&dir, Some("s"), 1000);
    let post = "POST /token-request HTTP/1.1\r\nContent-Type: application/private-token-request\r\n\
        Content-Length: 8\r\n\r\n\x53\x03\0\x04abcd";
    let get = "GET /protected/V192T?x HTTP/1.1\r\nAuthorization: PrivateToken token=\"AAAA\"\r\n\r\n";
    let file = "GET /a/../../0.secret HTTP/1.1\r\n\r\n";
    for b in [post, get, file].iter().flat_map(|m| mutants(m.as_bytes(), 1000)) {
        let mut raw = std::net::TcpStream::connect(&here).unwrap();
        let _ = raw.write_all(&b);
        let _ = raw.shutdown(std::net::Shutdown::Write);
        let mut reply = Vec::new();
        let _ = raw.read_to_end(&mut reply);
        assert!(!reply.starts_with(b"HTTP/1.1 200") && !reply.starts_with(b"HTTP/1.1 5"));
    }
    let alive = agent().get(format!("http://{here}{DIRECTORY_PATH}")).call().unwrap();
    assert_eq!(alive.status(), 200);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn keys_may_come_in_any_order() {
    let issuer = Issuer::new("/r", files().iter().rev().map(load).collect()).unwrap();
    assert!(read_directory(&issuer.directory()).ok().unwrap().keys.is_sorted_by_key(|e| std::cmp::Reverse(e.not_before)));
    let keys = files().iter().rev().map(|f| OriginKey::from_bytes(&f[2]).unwrap()).collect();
    let o = Origin::new(kind("V192"), ("i", ""), keys, vec![], SpentMemory::default()).unwrap();
    assert_eq!(offer(&o, now()).token_key, Some(newest("V192").key));
}
