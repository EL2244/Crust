//! Bounds and single rules of the table, the operations and the counting client, with a scheme that shows its arguments.
use sylvanite_bridge::codec::{bytes, number};
use sylvanite_bridge::handles::Table;
use sylvanite_bridge::holder::{self, Call, Holder, Reply, Turn, Why};
use sylvanite_bridge::ops::{self, Fail, Object, Objects};
use sylvanite_core::error::{ApiError, Rand};
use sylvanite_core::params::DIGEST_BYTES;
use sylvanite_core::scheme::{self, Scheme};

type B = Vec<u8>;
type R<T> = Result<T, ApiError>;

/// A request lists the input lengths; a response repeats tag and request.
struct Echo;
impl Scheme for Echo {
    type Key = ();
    type State = ();
    type Secret = ();
    type Eval = ();
    fn validate(_: u8, _: &[u8], _: &[u8]) -> R<()> { Ok(()) }
    fn shorten(_: u8, pk: &[u8]) -> R<B> { Ok(pk.into()) }
    fn from_short(_: u8, _: &[u8], _: &[u8]) -> R<()> { Ok(()) }
    fn blind_coins(_: &()) -> usize { 1 }
    fn blind(_: &(), x: Vec<B>, _: &[u8], _: &[u8]) -> R<(B, ())> { Ok((x.iter().map(|x| x.len() as u8).collect(), ())) }
    fn finalize(_: &(), _: &mut (), _: &[u8]) -> R<Vec<[u8; DIGEST_BYTES]>> { Ok(vec![]) }
    fn generate_coins(code: u8) -> usize { code as usize }
    fn generate(_: u8, coins: &[u8]) -> R<((), B)> { Ok(((), coins.into())) }
    fn load(_: u8, _: &[u8]) -> R<()> { Ok(()) }
    fn secret_ref(_: &()) -> B { vec![] }
    fn secret_bytes(_: &()) -> B { vec![] }
    fn evaluation_key(_: &()) -> B { vec![] }
    fn blind_evaluate(_: &(), request: &[u8], tag: &[u8]) -> R<B> { Ok([tag, b"/", request].concat()) }
    fn evaluator(_: u8, _: &[u8]) -> R<()> { Ok(()) }
    fn eval_ref(_: &()) -> B { vec![] }
    fn evaluate(_: &(), _: &[u8], _: &[u8]) -> R<[u8; DIGEST_BYTES]> { Err(ApiError::Fault) }
    fn verify(_: &(), _: &[u8], _: &[u8], _: &[u8]) -> bool { false }
}
struct Coins;
impl Rand for Coins {
    fn draw(&mut self, n: usize) -> Option<B> { Some(vec![0; n]) }
}

fn client(name: &[u8]) -> Holder<(), ()> {
    let mut h = holder::new::<Echo>(scheme::code_of(name).unwrap(), 8, 8, 10, false, &[vec![]]).unwrap();
    h.key = Some(());
    h
}
fn call(h: &mut Holder<(), ()>, c: Call) -> Reply {
    match holder::begin::<Echo, _>(h, Some(vec![]), c, &mut Coins) {
        Turn::End(r) => r,
        Turn::Save(_) => panic!(),
    }
}
fn sent(r: Reply) -> bool { matches!(r, Reply::Request(_)) }

#[test]
fn the_table_holds_two_to_the_sixteen() {
    let mut t = Table::new();
    let all: Vec<u64> = (0..1u64 << 16).map(|i| t.add(i).unwrap()).collect();
    assert!(t.add(0).is_none());
    assert!(all.iter().enumerate().all(|(i, &h)| h == (i as u64) << 16 | i as u64 && t.get(h) == Some(&(i as u64))));
    // A freed slot gets a new number.
    assert!(t.take(all[300]).is_some());
    assert_eq!(t.add(7), Some(1 << 32 | 300));
    assert!(t.get(all[300]).is_none());
}

#[test]
fn limits_up_to_1024() {
    let made = |limit| holder::new::<Echo>(3, limit, 1, 1, false, &[vec![]]);
    assert!(made(1024).is_some_and(|h| (h.era, h.spent) == (0, 0)));
    assert!(made(1025).is_none());
}

#[test]
fn sixty_four_jobs_and_their_places() {
    let mut h = client(b"V192");
    let blind = |h: &mut _, job| call(h, Call::Blind(job, vec![], vec![vec![1]], 0));
    assert!((0..64).all(|job| sent(blind(&mut h, job))));
    assert!(matches!(blind(&mut h, 64), Reply::Fail(Why::Limit)));
    assert!(matches!(call(&mut h, Call::Cancel(5)), Reply::Done));
    assert!(sent(blind(&mut h, 64)));
    assert_eq!((h.jobs.len(), h.jobs[5].as_ref().map(|j| j.number)), (64, Some(64)));
}

#[test]
fn lengths_of_tags_and_inputs() {
    let mut h = client(b"V192T");
    let mut job = 0;
    let mut blind = |tag, input| { job += 1; call(&mut h, Call::Blind(job, vec![0; tag], vec![vec![0; input]], 0)) };
    assert!(sent(blind(0xfffe, 0xfffe)));
    assert!(matches!(blind(0xffff, 0), Reply::Fail(Why::Input)));
    assert!(matches!(blind(0, 0xffff), Reply::Fail(Why::Input)));
    let mut h = client(b"B192");
    for long in 0..h.shape.outputs {
        let inputs = (0..h.shape.outputs).map(|i| vec![0; if i == long { 0xffff } else { 1 }]).collect();
        assert!(matches!(call(&mut h, Call::Blind(1, vec![], inputs, 0)), Reply::Fail(Why::Input)));
    }
}

#[test]
fn shapes_are_four_numbers() {
    for name in [&b"P192T"[..], b"V192", b"V192T", b"B192"] {
        let s = scheme::shape(scheme::code_of(name).unwrap()).unwrap();
        let got: Vec<_> = ops::shape(&[name.to_vec()]).ok().unwrap().iter().map(|b| number(b).unwrap() as usize).collect();
        assert_eq!(got, [s.outputs, s.tagged as usize, s.max_public_key, s.response]);
    }
}

#[test]
fn operations_pass_on_all_arguments() {
    let mut t: Objects<Echo, ()> = Table::new();
    let (key, server) = (bytes(t.add(Object::Key(())).unwrap()), bytes(t.add(Object::Secret(())).unwrap()));
    assert!(matches!(ops::blind::<Echo, _, _>(&mut t, &mut Coins, &[key.clone()]), Err(Fail::Malformed)));
    let out = ops::blind::<Echo, _, _>(&mut t, &mut Coins, &[key, vec![], vec![0; 1], vec![0; 2], vec![0; 3]]).ok().unwrap();
    assert_eq!(out[0], [1, 2, 3]);
    let out = ops::blind_evaluate::<Echo, _>(&t, &[server, b"tag".to_vec(), b"request".to_vec()]).ok().unwrap();
    assert_eq!(out, [b"tag/request"]);
    let out = ops::generate::<Echo, _>(&mut Coins, &[b"V192".to_vec()]).ok().unwrap();
    assert_eq!(out[1].len(), Echo::generate_coins(3));
}
