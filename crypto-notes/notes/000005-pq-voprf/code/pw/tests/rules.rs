//! Bounds, encodings and single rules of the password layer, using hosts that log what they are asked.
use std::cell::RefCell;
use std::collections::BTreeMap;
use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};
use sylvanite_core::{scheme, xof::shake256};
use sylvanite_pw::fail::Error;
use sylvanite_pw::gate::{self, Ask, Budget, Cache};
use sylvanite_pw::harden::{self, Record, Web};
use sylvanite_pw::hashing::{frame, tag};
use sylvanite_pw::host::{Host, Named, Shape};
use sylvanite_pw::limit::{Ledger, Limit};
use sylvanite_pw::porter::{Errand, Next, Records, Visit, begin, renew, resume};
use sylvanite_pw::quota::{self, Rate, Table};
use sylvanite_pw::session::{self, Pending};
use sylvanite_pw::stretch::Stretch;
use sylvanite_pw::{ready::ready, refs, strings};

/// An output depends on key, tag and input if the response is 1, and is the response otherwise.
struct Toy(u8);
impl Host for Toy {
    type Key = u8;
    type State = Vec<u8>;
    type Secret = ();
    fn rand(&mut self, n: usize) -> Result<Vec<u8>, Error> { self.0 += 1; Ok(vec![self.0; n]) }
    fn hard(&mut self, _: Stretch, salt: &[u8], x: &[u8]) -> Result<Vec<u8>, Error> { Ok([salt, x].concat()) }
    fn shape(&self, _: &[u8]) -> Option<Shape> { Some(Shape { verifiable: true, min_request: 1, max_request: 9, response: 1 }) }
    fn blind(&mut self, k: &u8, tag: &[u8], x: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> { Some((vec![*k], [&[*k], tag, x].concat())) }
    fn finalize(&mut self, s: Vec<u8>, r: &[u8]) -> Option<Vec<u8>> { Some(if r[0] == 1 { s } else { r.to_vec() }) }
    fn evaluate(&mut self, _: &(), _: &[u8], _: &[u8]) -> Option<Vec<u8>> { Some(vec![1]) }
}

/// Per-server buckets for two servers, along with the servers named in the calls.
#[derive(Default)]
struct Book([u64; 2], Vec<usize>);
impl Ledger for Book {
    fn read(&mut self, server: usize) -> Result<u64, Error> { self.1.push(server); Ok(self.0[server]) }
    fn write(&mut self, server: usize, x: u64) -> Result<(), Error> { self.1.push(server); self.0[server] = x; Ok(()) }
}

/// The records, or an error for every call.
#[derive(Default)]
struct Shelf(BTreeMap<Vec<u8>, Vec<u8>>, Option<Error>);
impl Records for Shelf {
    fn get(&mut self, a: &[u8]) -> Result<Option<Vec<u8>>, Error> { self.1.map_or(Ok(self.0.get(a).cloned()), Err) }
    fn swap(&mut self, a: &[u8], _: &Option<Vec<u8>>, new: &[u8]) -> Result<(), Error> { self.0.insert(a.to_vec(), new.to_vec()); Ok(()) }
}

#[derive(Default)]
struct Asked(RefCell<Vec<Vec<u8>>>);
impl Cache for Asked {
    fn get(&self, id: &[u8]) -> Option<Vec<u8>> { self.0.borrow_mut().push(id.to_vec()); None }
}
#[derive(Default)]
struct Taken(Vec<(u64, bool)>);
impl Budget for Taken {
    fn take(&mut self, n: u64, commit: bool) -> Result<(), Error> { self.0.push((n, commit)); Ok(()) }
}
#[derive(Default)]
struct Names(Vec<Vec<u8>>);
impl Table for Names {
    fn read(&mut self, id: &[u8]) -> ([u64; 2], bool) { self.0.push(id.to_vec()); ([0; 2], false) }
    fn write(&mut self, _: &[u8], _: [u64; 2], _: bool) -> Result<(), Error> { Ok(()) }
}

/// The prefix, then each field after its length in eight bytes.
fn framed(fields: &[&[u8]]) -> Vec<u8> {
    let mut m = b"Sylvanite-v1-Password\0".to_vec();
    for f in fields {
        m.extend((f.len() as u64).to_le_bytes());
        m.extend(*f);
    }
    m
}
fn hashed(fields: &[&[u8]], n: usize) -> Vec<u8> {
    let mut out = vec![0; n];
    shake256(&framed(fields), &mut out);
    out
}
fn named<K>(k: u8, key: K) -> Named<K> { Named { kref: vec![k; REF_LEN], key } }
fn costs(passes: u32) -> Stretch { Stretch::new(19 << 10, passes, 1).unwrap() }
fn web() -> Web<u8> { Web { tenant: b"t".to_vec(), keys: vec![named(1, 1)], stretch: costs(2), decoy: vec![9; 32] } }
const RATE: Rate = Rate { burst: 4, every_ms: 1000 };
fn limit() -> Limit<Book> { Limit { ledger: Book::default(), rate: RATE, now: 1 << 20 } }
fn check(account: &[u8], password: &[u8]) -> Visit { Visit::Check { account: account.to_vec(), password: password.to_vec() } }
fn enrolled(h: &mut Toy, w: &Web<u8>) -> Shelf {
    let (mut r, mut l) = (Shelf::default(), limit());
    let Next::Send(_, job) = begin(h, w, &mut l, &mut r, Visit::Enrol { account: b"a".to_vec(), password: b"p".to_vec() }) else { panic!() };
    assert!(matches!(resume(h, &mut l, &mut r, job, Ok(vec![1])), Next::Done(Ok(_))));
    r
}

#[test]
fn long_fields_and_streams() {
    let long = vec![7; 300];
    assert_eq!(frame(b"l").put(&long).hash(32), hashed(&[b"l", &long], 32));
    // Block i of the stream hashes i as one more field.
    let pad: Vec<u8> = (0..3u64).flat_map(|i| hashed(&[b"l", &i.to_le_bytes()], 136)).collect();
    assert_eq!(frame(b"l").mask(&[0; 400]), pad[..400]);
}

#[test]
fn the_cache_is_asked_by_key_tag_and_request() {
    let (cache, mut budget) = (Asked::default(), Taken::default());
    let asks = [Ask { kref: vec![2; REF_LEN], request: vec![5, 6] }];
    let (_, fresh) = gate::evaluate(&mut Toy(0), &[named(1, ()), named(2, ())], &cache, b"tag", &asks, &mut budget).unwrap();
    let id = hashed(&[b"seen", &[2; REF_LEN], b"tag", &[5, 6]], DIGEST_BYTES);
    assert_eq!((&cache.0.borrow()[0], &fresh[0].id), (&id, &id));
}

#[test]
fn a_bad_request_before_a_good_one_refuses_both() {
    let ask = |n| Ask { kref: vec![1; REF_LEN], request: vec![0; n] };
    let mut budget = Taken::default();
    let r = gate::evaluate(&mut Toy(0), &[named(1, ())], &Asked::default(), b"", &[ask(10), ask(1)], &mut budget);
    assert_eq!((r.err(), budget.0), (Some(Error::Malformed), vec![]));
}

#[test]
fn every_answer_is_counted() {
    let asks: Vec<_> = (0..300).map(|_| Ask { kref: vec![1; REF_LEN], request: vec![0] }).collect();
    let mut budget = Taken::default();
    gate::evaluate(&mut Toy(0), &[named(1, ())], &Asked::default(), b"", &asks, &mut budget).unwrap();
    assert_eq!(budget.0, [(300, false), (300, true)]);
}

#[test]
fn the_quota_is_named_by_tenant_and_handle() {
    let msg = [&[3; 32][..], &[REF_LEN as u8], &[1; REF_LEN], &[0, 0, 0, 1, 8]].concat();
    let (_, _, t) = harden::serve(&mut Toy(0), &[named(1, ())], &Asked::default(), [RATE; 2], b"shop", &msg, 0, Names::default()).unwrap();
    let id = hashed(&[b"quota", &tag(b"harden", b"shop", &[3; 32]).unwrap()], 16);
    assert_eq!(t.0, [id.clone(), id]);
}

#[test]
fn waits_round_up_and_products_saturate() {
    let r = [Rate { burst: 1, every_ms: 2000 }; 2];
    assert_eq!(quota::charge(r, [2000; 2], 1, 0), Err(Error::Limited(2)));
    assert_eq!(quota::charge(r, [1001; 2], 1, 0), Err(Error::Limited(2)));
    assert_eq!(quota::charge(r, [1; 2], 1, 0), Err(Error::Limited(1)));
    assert_eq!(quota::charge([Rate { burst: u64::MAX, every_ms: 2 }; 2], [0; 2], u64::MAX, 0), Ok([u64::MAX; 2]));
}

#[test]
fn ready_reads_and_restores_one_bucket() {
    let mut l = limit();
    l.ledger.0 = [u64::MAX, 5];
    assert_eq!(ready(&mut l, 1), Ok(()));
    assert!(ready(&mut l, 0).is_err());
    assert_eq!((l.ledger.0, l.ledger.1), ([u64::MAX, 5], vec![1, 1, 0, 0]));
}

#[test]
fn the_web_server_uses_bucket_zero() {
    let (mut h, mut w) = (Toy(0), web());
    let (mut r, mut l) = (enrolled(&mut h, &w), limit());
    w.stretch = costs(3);
    let Next::Send(_, job) = begin(&mut h, &w, &mut l, &mut r, check(b"a", b"p")) else { panic!() };
    let Next::Passed(n) = resume(&mut h, &mut l, &mut r, job, Ok(vec![1])) else { panic!() };
    assert_eq!((&n.password[..], n.handle.is_some()), (&b"p"[..], true));
    assert!(matches!(renew(&mut h, &w, &mut l, n), Next::Send(..)));
    assert!(l.ledger.1.len() == 8 && l.ledger.1.iter().all(|&s| s == 0));
}

/// If no record can open, the check runs on an envelope of zeros, keeping no input.
#[test]
fn checks_that_cannot_pass() {
    let (mut h, mut w) = (Toy(0), web());
    let mut r = enrolled(&mut h, &w);
    let handle = Record::parse(&r.0[&b"a"[..]]).unwrap().handle;
    w.keys = vec![named(2, 2)];
    for (account, gone) in [(b"a", true), (b"b", false)] {
        let Next::Send(msg, Errand::Check { p, record, retired, new, moves }) = begin(&mut h, &w, &mut limit(), &mut r, check(account, b"p")) else { panic!() };
        assert_eq!((record, retired, new, moves), (None, gone, None, false));
        assert_eq!((&p.account[..], p.record.envelope), (&account[..], vec![0; 120]));
        assert_eq!(msg[..32] == handle, gone);
    }
}

#[test]
fn a_store_that_denies_is_no_retired_key() {
    let mut r = Shelf(BTreeMap::new(), Some(Error::Denied));
    assert!(matches!(begin(&mut Toy(0), &web(), &mut limit(), &mut r, check(b"a", b"p")), Next::Done(Err(Error::Denied))));
}

#[test]
fn lengths_at_the_web_server() {
    let (mut h, w) = (Toy(0), web());
    let mut sent = |n| begin(&mut h, &w, &mut limit(), &mut Shelf::default(), check(b"a", &vec![0; n]));
    assert!(matches!(sent(1 << 20), Next::Done(Err(Error::Malformed))));
    for (n, e) in [((1 << 23) - 1, Error::BadServer), (1 << 23, Error::Host)] {
        let Next::Send(_, job) = sent((1 << 20) - 1) else { panic!() };
        assert!(matches!(resume(&mut Toy(0), &mut limit(), &mut Shelf::default(), job, Ok(vec![1; n])), Next::Done(Err(x)) if x == e));
    }
}

#[test]
fn one_other_output_among_three_is_refused() {
    let three = || (0..3).map(|_| Some(Pending { state: vec![], len: 1 })).collect::<Vec<_>>();
    assert_eq!(session::agree(&mut Toy(0), three(), &[2, 2, 2]), Ok(vec![2]));
    for b in [[3, 2, 2], [2, 3, 2], [2, 2, 3]] {
        assert_eq!(session::agree(&mut Toy(0), three(), &b), Err(Error::BadServer));
    }
}

#[test]
fn only_tagged_schemes_harden() {
    let mut seen = 0;
    for c in 0..=255 {
        let Some(s) = scheme::shape(c) else { continue };
        assert_eq!(refs::code(&vec![c; s.key_ref]), (s.tagged && s.outputs == 1).then_some(c));
        seen += 1;
    }
    assert!(seen >= 4);
}

#[test]
fn costs_at_their_bounds() {
    let ok = |kib, passes, lanes| Stretch::new(kib, passes, lanes).is_ok();
    assert!(ok(19 << 10, 3, 1) && !ok((19 << 10) - 1, 3, 1));
    assert!(ok(1 << 21, 1, 1) && !ok((1 << 21) + 1, 1, 1));
    assert!(ok(38 << 10, 1, 1) && !ok((38 << 10) - 1, 1, 1));
    assert!(ok(1 << 21, 2, 1) && ok(1 << 20, 4, 1) && !ok((1 << 20) + 1, 4, 1));
    assert!(ok(1 << 20, 1, 16) && !ok(1 << 20, 1, 17) && !ok(1 << 20, 1, 0));
    let s = costs(2);
    for other in [Stretch { kib: s.kib + 1, ..s }, Stretch { passes: 3, ..s }, Stretch { lanes: 2, ..s }] {
        assert!(s.same(&s) && !s.same(&other));
    }
}

#[test]
fn strings_compare_every_bit_and_the_length() {
    for equal in [strings::same, strings::eq] {
        assert!(equal(b"abc", b"abc") && equal(b"", b""));
        assert!(!equal(b"ab", b"abc") && !equal(b"abc", b"ab"));
        for bit in 0..24 {
            let mut b = *b"abc";
            b[bit / 8] ^= 1 << (bit % 8);
            assert!(!equal(b"abc", &b));
        }
    }
}

#[test]
fn fields_at_their_bounds() {
    let mut out = vec![];
    assert_eq!(strings::put8(&mut out, &[1; 255]), Ok(()));
    assert_eq!(strings::field8(&out), Ok((&[1; 255][..], &[][..])));
    assert_eq!(strings::put8(&mut out, &[1; 256]), Err(Error::Malformed));
    assert_eq!(strings::get8(&[7]), Ok((7, &[][..])));
    assert_eq!(strings::get32(&[0, 0, 1, 2]), Ok((258, &[][..])));
    assert!(strings::get8(&[]).is_err() && strings::get32(&[0; 3]).is_err());
}
