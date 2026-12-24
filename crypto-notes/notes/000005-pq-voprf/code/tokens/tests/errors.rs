//! Which error each refusal gives.
use sylvanite_core::error::ApiError;
use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};
use sylvanite_core::scheme::Plain;
use sylvanite_tokens::accept::Config;
use sylvanite_tokens::auth::{Credential, MAX_FIELD, read_credential};
use sylvanite_tokens::b64::encode;
use sylvanite_tokens::desk::{self, Io};
use sylvanite_tokens::directory::{Entry, key_id};
use sylvanite_tokens::engine;
use sylvanite_tokens::error::TokenError::{self as Error, Challenge, Extensions, Malformed, NoKey, Oprf, Spent, Unsupported};
use sylvanite_tokens::kind::kind;
use sylvanite_tokens::machine::{Action, Event, SHOW};
use sylvanite_tokens::message::*;
use sylvanite_tokens::origin::{self, Origin};
use sylvanite_tokens::{issuer, spent};

const PLAIN: u16 = 0x5303;
const TAGGED: u16 = 0x5304;

fn token(kind: u16) -> Token {
    Token { kind, nonce: [1; 32], digest: [2; 32], key_id: [3; 32], auth: [4; DIGEST_BYTES] }
}

fn request(ty: u16, extensions: &[u8]) -> Vec<u8> {
    write_request(ty, 9, &vec![0; kind(ty).unwrap().min_request], extensions)
}

/// The prefixes that are shorter than 200 bytes or lack fewer than 200, and the message with one more byte, are malformed.
fn only_whole<T>(read: impl Fn(&[u8]) -> Result<T, Error>, b: &[u8]) {
    assert!(read(b).is_ok());
    for n in (0..b.len()).filter(|n| *n < 200 || b.len() - n < 200) {
        assert_eq!(read(&b[..n]).err(), Some(Malformed), "{n} bytes");
    }
    assert_eq!(read(&[b, &[0]].concat()).err(), Some(Malformed));
}

#[test]
fn messages() {
    let c = origin::challenge_at(&site(PLAIN), 0, 0).0;
    only_whole(read_challenge, &write_challenge(&c));
    only_whole(read_token, &write_token(&token(PLAIN)));
    only_whole(read_request, &request(PLAIN, &[]));
    only_whole(read_request, &request(TAGGED, &[0, 0]));
    only_whole(split_requests, &join_requests(&[request(PLAIN, &[])]));
    assert_eq!(read_request(&write_request(PLAIN, 9, &[0; 9], &[])).err(), Some(Malformed));
    assert_eq!(read_request(&write_request(1, 9, &[0; 9], &[])).err(), Some(Unsupported));
    assert_eq!(split_requests(&join_requests(&[vec![0]])).err(), Some(Malformed));
}

#[test]
fn credentials() {
    let text = |ty| String::from_utf8(encode(&write_token(&token(ty)))).unwrap();
    let read = |s: String| read_credential(format!("PrivateToken {s}").as_bytes()).err();
    let (plain, tagged) = (text(PLAIN), text(TAGGED));
    assert_eq!(read(format!("token=\"{plain}\"")), None);
    assert_eq!(read(format!("token=\"{}\"", text(1))), Some(Unsupported));
    for bad in [
        "token=\"*\"".into(),
        "other=1".into(),
        format!("token=\"{plain}\", token=\"{plain}\""),
        format!("token=\"{plain}\", PrivateToken token=\"{plain}\""),
        format!("token=\"{tagged}\", extensions=\"AA==\""),
        format!("token=\"{plain}\"{}", " ".repeat(MAX_FIELD)),
    ] {
        assert_eq!(read(bad), Some(Malformed));
    }
}

fn entry(kind: u16) -> Entry {
    Entry { kind, key: vec![kind as u8; REF_LEN], not_before: 0, not_after: 99 }
}

fn site(ty: u16) -> Origin {
    let (issuer, origin_info) = (b"i.example".to_vec(), b"o.example".to_vec());
    Origin { kind: kind(ty).unwrap(), issuer, origin_info, keys: vec![entry(ty)], extensions: vec![], period: 9, secret: [5; 32] }
}

#[test]
fn servers() {
    let r = |extensions: &[u8]| Request { extensions: extensions.into(), ..read_request(&request(PLAIN, &[])).ok().unwrap() };
    assert_eq!(issuer::find(&[], &[], &r(&[0, 0]), 0), Err(Extensions));
    assert_eq!(issuer::find(&[], &[], &r(&[]), 0), Err(NoKey));
    let check = |token, extensions: &[u8]| origin::check(&site(PLAIN), &Credential { token, extensions: extensions.into() }, 0).err();
    let keyed = || Token { key_id: key_id(&entry(PLAIN)), ..token(PLAIN) };
    assert_eq!(check(token(TAGGED), &[]), Some(Unsupported));
    assert_eq!(check(token(PLAIN), &[]), Some(NoKey));
    assert_eq!(check(keyed(), &[0, 0]), Some(Extensions));
    assert_eq!(check(keyed(), &[]), Some(Challenge));

    struct Fine;
    impl spent::Disk for Fine {
        fn append(&mut self, _: u64, _: &[u8; 32]) -> bool { true }
        fn remove(&mut self, _: u64) -> bool { true }
        fn mark(&mut self, _: u64) -> bool { true }
        fn unmark(&mut self, _: u64) -> bool { true }
    }
    let mut s = spent::new([6; 32]);
    assert_eq!([0, 1].map(|_| spent::insert(&mut s, &mut Fine, &[1; 32], 9, 0)), [Ok(()), Err(Spent)]);
}

fn config() -> Config {
    Config {
        kind: kind(PLAIN).unwrap(), issuer: b"i.example".to_vec(), base: b"https://i.example".to_vec(), request_url: vec![], key_base: vec![],
        origins: None, cells: vec![], batch: 1, window: 86400, period: 86400, failures: 8, sealed: false,
    }
}

#[test]
fn clients() {
    let mut unknown = config();
    unknown.kind.value = 1;
    assert_eq!(engine::new::<Plain>(unknown, [0; 32]).err(), Some(Unsupported));
    assert_eq!(engine::new::<Plain>(Config { batch: 0, ..config() }, [0; 32]).err(), Some(Malformed));
    assert_eq!(desk::open::<Plain>(config(), [0; 32], 9, vec![]).err(), Some(Malformed));
    // Actions that are the caller's are refused where the engine performs actions.
    let mut d = desk::open::<Plain>(config(), [0; 32], SHOW, vec![]).ok().unwrap();
    assert!(matches!(engine::perform::<Plain>(&mut d.client.engine, Action::List, vec![]), Event::Failed(Malformed)));
    d.clerk.stage = desk::WORK;
    assert!(matches!(desk::emit::<Plain>(&mut d), Io::Fail(Malformed)));
}

#[test]
fn a_state_without_its_key_fails_as_a_bad_response() {
    use sylvanite_core::api::{PublicKey, Server};
    let key = PublicKey::validate_any(2, &Server::generate(2, &[1; DIGEST_BYTES]).unwrap().1).unwrap();
    let mut e = engine::new::<Plain>(config(), [0; 32]).ok().unwrap().engine;
    e.states.push(key.blind(vec![vec![1]], b"", &[2; DIGEST_BYTES]).unwrap().1);
    assert!(matches!(engine::perform::<Plain>(&mut e, Action::Finalize(vec![]), vec![]), Event::Failed(Oprf(0))));
    assert_eq!(e.error, ApiError::Verify);
}
