//! Issuer, origin and the record of spent tokens, at the bounds of their rules.
use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};
use sylvanite_core::scheme::Plain;
use sylvanite_tokens::auth::Credential;
use sylvanite_tokens::directory::{Entry, key_id};
use sylvanite_tokens::error::TokenError as Error;
use sylvanite_tokens::issuer::{self, Answer, Plan};
use sylvanite_tokens::kind::{GENERIC, SINGLE, kind};
use sylvanite_tokens::message::*;
use sylvanite_tokens::origin::{self, Origin};
use sylvanite_tokens::{serve, spent};

fn entry(from: u64, to: u64) -> Entry {
    Entry { kind: 0x5303, key: vec![3; REF_LEN], not_before: from, not_after: to }
}

fn request() -> Vec<u8> {
    write_request(0x5303, key_id(&entry(0, 1))[31], &vec![0; kind(0x5303).unwrap().min_request], &[])
}

fn site(period: u64, e: Entry) -> Origin {
    Origin {
        kind: kind(0x5303).unwrap(),
        issuer: b"i".to_vec(),
        origin_info: vec![],
        keys: vec![e],
        extensions: vec![],
        period,
        secret: [5; 32],
    }
}

#[test]
fn keys_serve_from_their_start_until_their_end() {
    for (from, to) in [(10, 20), (11, 21)] {
        for (now, valid) in [(from - 1, false), (from, true), (to - 1, true), (to, false)] {
            let keys = [entry(from, to)];
            assert_eq!(issuer::plan(&keys, &[], SINGLE, &request(), now).is_ok(), valid);
            assert_eq!(issuer::plan(&keys, &[], GENERIC, &join_requests(&[request()]), now).ok().map(|p| p.charge), Some(valid as usize));
            assert_eq!(origin::offer(&site(0, entry(from, to)), now).is_ok(), valid);
        }
    }
}

#[test]
fn the_longest_request_fits() {
    let longest =
        |ty| write_request(ty, 0, &vec![0; kind(ty).unwrap().max_request], &vec![0; if ty == 0x5304 { MAX_EXTENSIONS } else { 0 }]).len();
    assert_eq!(
        issuer::limit(b"application/private-token-request"),
        Ok((SINGLE, [0x5303, 0x5304, 0x5305].map(longest).into_iter().max().unwrap()))
    );
}

#[test]
fn plans_and_answers_of_other_lengths() {
    let plan = |requests, keys| Plan {
        form: GENERIC,
        requests: (0..requests).map(|_| read_request(&request()).ok().unwrap()).collect(),
        keys: vec![None; keys],
        charge: 0,
    };
    assert_eq!([(1, 1), (2, 1), (1, 2)].map(|(r, k)| issuer::reply(&plan(r, k), &[Answer::Refused]).0), [400, 500, 500]);
    assert_eq!([(1, 1), (2, 1), (1, 2)].map(|(r, k)| serve::answer::<Plain>(&[], &plan(r, k)).0), [400, 500, 500]);
}

#[test]
fn a_challenge_serves_for_two_periods() {
    let o = site(9, entry(0, 99));
    for start in [9, 18] {
        let c = origin::offer(&o, start).ok().unwrap();
        assert_eq!((c.max_age, origin::offer(&o, start - 1).ok().unwrap().max_age), (Some(18), Some(10)));
        let token = Token {
            kind: 0x5303,
            nonce: [0; 32],
            digest: challenge_digest(&c.challenge),
            key_id: key_id(&o.keys[0]),
            auth: [0; DIGEST_BYTES],
        };
        let check = |now| origin::check(&o, &Credential { token: token.clone(), extensions: vec![] }, now).map(|c| c.expires);
        let end = Ok(start + 18);
        assert_eq!(
            [start - 1, start, start + 8, start + 9, start + 17, start + 18].map(check),
            [Err(Error::Challenge), end, end, end, end, Err(Error::Challenge)]
        );
    }
    assert_eq!([0, 1 << 63].map(|period| origin::challenge_at(&site(period, entry(0, 1)), 0, 0).1), [u64::MAX; 2]);
}

#[test]
fn extensions_of_an_origin() {
    let with = |list: &[&[u8]]| Origin { extensions: list.iter().map(|x| x.to_vec()).collect(), ..site(0, entry(0, 1)) };
    assert!(
        origin::origin_ok(&with(&[&[0, 0], &[0, 0]]))
            && !origin::origin_ok(&with(&[&[0], &[0, 0]]))
            && !origin::origin_ok(&with(&[&[0, 0], &[0]]))
    );
    assert!(origin::offer(&with(&[&[0, 0]]), 0).ok().unwrap().extensions.is_empty());
}

struct Fine;

impl spent::Disk for Fine {
    fn append(&mut self, _: u64, _: &[u8; 32]) -> bool {
        true
    }
    fn remove(&mut self, _: u64) -> bool {
        true
    }
    fn mark(&mut self, _: u64) -> bool {
        true
    }
    fn unmark(&mut self, _: u64) -> bool {
        true
    }
}

#[test]
fn spent_tokens() {
    let mut s = spent::new([1; 32]);
    [7, 9, 8].into_iter().for_each(|t| spent::load_mark(&mut s, t));
    assert_eq!(s.dropped, 9);
    assert!((0..4096).all(|i| spent::load_log(&mut s, 100 + i, &[])));
    assert!(!spent::load_log(&mut s, 99, &[]) && s.logs.len() == 4096);
    for last in [30, 31] {
        let dropped = |now| {
            let mut s = spent::new([1; 32]);
            assert!([10, last, 20].into_iter().all(|t| spent::load_log(&mut s, t, &[t as u8; 32])));
            (spent::insert(&mut s, &mut Fine, &[last as u8; 32], 9999, now), s.dropped)
        };
        assert_eq!([0, last + 3599, last + 3600].map(dropped), [(Err(Error::Spent), 0), (Err(Error::Spent), 20), (Ok(()), last)]);
    }
}
