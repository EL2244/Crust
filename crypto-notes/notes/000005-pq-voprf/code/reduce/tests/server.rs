//! Single rules of the simulated server, of the victim and of the routing of hash calls.
mod common;
use common::*;
use sylvanite_core::params::{DIGEST_BYTES, HW, MAX_BLIND_ATTEMPTS, MAX_INPUT_LEN, REF_LEN};
use sylvanite_core::{params_ctx::Ctx, suites, wire::ct_words};
use sylvanite_reduce::layer::{not_coins, num, reply};
use sylvanite_reduce::serve::{self, Slots};
use sylvanite_reduce::trie::{Trie, get, set};
use sylvanite_reduce::victim::{self, Held, VictimPhase::*};
use sylvanite_reduce::keys::{Start, symbol};
use sylvanite_reduce::omu::{self, Conf, Phase};
use sylvanite_reduce::{act::Msg, dummy, publish::Published};

#[test]
fn requests_are_indexed_by_ciphertext_and_tag() {
    let cx = p192t();
    let req: Vec<u8> = (0..8 * ct_words(&cx) + 9).map(|i| i as u8).collect();
    assert_eq!(serve::seen_key(&cx, b"tag", &req), [&req[..req.len() - 9], b"tag"].concat());
}

#[test]
fn answers_are_counted_by_tag_and_allow_one_more_input() {
    let cx = p192t();
    let one = cx.fc.from_wide(&[1]);
    let (req, ans) = (vec![0; 8 * ct_words(&cx)], symbol(&cx, &one, &cx.fc.to_bytes(&one)));
    let mut s = serve::begin(key(&cx), &one);
    let tag = vec![1; MAX_INPUT_LEN - 1];
    for _ in 0..2 {
        s = serve::close(&cx, s, &tag, &req, Slots { mu: vec![one], gamma: vec![one] }, &ans).0;
    }
    let left = |cx: &Ctx, tag: &[u8]| serve::tally(cx, &s, tag).left;
    assert_eq!([left(&cx, &tag), left(&cx, b""), left(&Ctx::new(&suites::B192), &tag)], [3, 1, 63]);
    assert!(serve::probe(&cx, &s, &tag, &tag).is_some() && serve::enter(serve::tally(&cx, &s, &tag), &tag).ok);
}

#[test]
fn coins_and_output_hashes_are_private() {
    let string = |kind, len| [vec![0, 0, 0, 0, kind], vec![0; len - 5]].concat();
    for kind in 0..=255 {
        let coins = (0x18..=0x1d).contains(&kind) || kind == 0x47;
        assert_eq!(not_coins(&string(kind, 24 + DIGEST_BYTES)), !coins);
        assert!(not_coins(&string(kind, 23 + DIGEST_BYTES)) && not_coins(&string(kind, 25 + DIGEST_BYTES)));
        assert_eq!([7, 8, 24 + DIGEST_BYTES].map(|n| victim::shared(&string(kind, n))), [true, kind != 2, kind != 2 && !coins]);
    }
    let mut long = vec![0; 1 << 31];
    long[4] = 2;
    assert!(victim::shared(&long) && !victim::shared(&long[..long.len() - 1]));
}

fn held() -> Held {
    Held { pw: None, keys: Trie::Empty, loads: 3, valid: Trie::Empty, sessions: Trie::Empty, starts: 5 }
}
fn call(cx: &Ctx, s: Held, op: u8, m: Msg) -> (Held, Msg) {
    let (Ready(s), a) = victim::step(cx, Called(s, op, m), 0, vec![], vec![]) else { panic!("not ready") };
    (s, returned(a))
}

#[test]
fn the_victim_numbers_loads_and_starts() {
    let cx = p192t();
    let (s, _) = call(&cx, held(), 15, msg(&[b"no key"]));
    let (s, refused) = call(&cx, s, 16, msg(&[b"", &[0; REF_LEN]]));
    let (s, a) = call(&cx, s, 15, msg(&[public_key()]));
    assert!(s.loads == 6 && get(&s.keys, &num(5)).is_some() && refused == reply(vec![], None, None, false));
    let (s, wrong) = call(&cx, s, 15, msg(&[public_key(), b"another reference"]));
    let (s, again) = call(&cx, s, 15, msg(&[public_key(), &a[2]]));
    assert_eq!((s.loads, wrong, again), (8, reply(vec![0], None, None, false), a));
    let (s, _) = call(&cx, s, 17, msg(&[&num(0), b""]));
    let (s, _) = call(&cx, s, 17, msg(&[&num(5), &vec![0; MAX_INPUT_LEN]]));
    assert_eq!(s.starts, 7);
    let m = msg(&[&num(5), b"t"]);
    let tw = || dummy::prepare(&cx, &key(&cx), b"t", &msg(&[b""]), 0).unwrap();
    let (Ready(s), a) = victim::step(&cx, Trying(s, m, tw(), 1), 0, vec![], vec![]) else { panic!() };
    assert!(s.starts == 8 && matches!(get(&s.sessions, &num(7)), Some(Some(_))) && returned(a)[0] == [2]);
    // Without a key every attempt fails.
    let failed = |a| victim::step(&cx, Trying(held(), msg(&[&num(0), b"t"]), tw(), a), 0, vec![], vec![]).0;
    assert!(matches!(failed(MAX_BLIND_ATTEMPTS - 2), Trying(.., a) if a == MAX_BLIND_ATTEMPTS - 1));
    assert!(matches!(failed(MAX_BLIND_ATTEMPTS - 1), Ready(s) if s.starts == 6));
}

#[test]
fn calls_on_the_password() {
    let cx = Ctx::new(&suites::B192);
    let m = msg(&[b"key", b"tag"]);
    let [steal, watch, start] = [12, 13, 14].map(|op| victim::on_password(&cx, op, &m, b"p"));
    assert_eq!(steal, msg(&[&[6], b"key", b"tag", b"p"]));
    assert_eq!(watch, [msg(&[&[8], b"key", b"tag", &[0]]), vec![b"p".to_vec(); 31]].concat());
    assert_eq!(start, [msg(&[&[9], b"key", b"tag"]), vec![b"p".to_vec(); 31]].concat());
    assert_eq!(asked(victim::step(&cx, Called(held(), 10, m), 0, vec![], vec![]).1), msg(&[&[10], b"key", b"tag"]));
    let (s, _) = call(&cx, held(), 11, msg(&[b"first"]));
    assert_eq!(call(&cx, s, 11, msg(&[b"second"])).0.pw, Some(b"first".to_vec()));
    let mut s = held();
    s.sessions = set(s.sessions, num(1), None);
    let (s, spent) = call(&cx, s, 18, msg(&[&num(1)]));
    assert_eq!([spent, call(&cx, s, 18, msg(&[&num(2)])).1], [reply(vec![0], None, None, false), reply(vec![], None, None, false)]);
}

#[test]
fn steps_of_the_reduction() {
    let (mut cx, cf) = (p192t(), Conf { kind: 2, col: 0, cs: vec![], bits: 2 });
    let zero = cx.fc.zero();
    let start = || Start { a: vec![], b: vec![], u: vec![], v: vec![], k0: zero, k1: zero };
    let step = |cx: &Ctx, p, op, m: &[&[u8]]| omu::step(&cf, cx, p, op, msg(m), vec![0; HW]);
    // Nothing is won before a forgery; a failing test is no part of one.
    let p = step(&cx, Phase::Putting(start(), Published { pk: vec![], key: key(&cx), entries: vec![] }, 0), 0, &[]).0;
    let (Phase::Ready(mut sv), a) = step(&cx, p, 6, &[]) else { panic!() };
    assert!(returned(a).is_empty());
    (sv.count.ok, sv.right) = (true, true);
    let p = step(&cx, Phase::Ready(sv), 3, &[b"", b"x", b"short"]).0;
    let (Phase::Ready(sv), a) = step(&cx, p, 6, &[]) else { panic!() };
    assert_eq!(returned(a).len(), 1);
    let (p, a) = omu::asking(&cf, &cx, sv, vec![], Slots { mu: vec![], gamma: vec![] }, msg(&[b"a", b"b"]), vec![], 0);
    assert_eq!([asked(a), asked(step(&cx, p, 0, &[b""]).1)], [msg(&[b"a"]), msg(&[b"b"])]);
    // No key is short enough.
    cx.s.lc_sq = 0;
    assert!(matches!(step(&cx, Phase::Seeded(start(), 2), 0, &[]).0, Phase::Marked(_, 1)));
    assert!(matches!(step(&cx, Phase::Seeded(start(), 1), 0, &[]).0, Phase::Dead));
}
