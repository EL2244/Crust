//! Single rules of the forger, each from a state made for it.
mod common;
use common::*;
use sylvanite_core::params::{DIGEST_BYTES, HW, MAX_INPUT_LEN, REF_LEN};
use sylvanite_core::{params_ctx::Ctx, suites};
use sylvanite_reduce::act::{Act, Msg};
use sylvanite_reduce::books::{count, join, member, pair};
use sylvanite_reduce::dummy;
use sylvanite_reduce::forger::{ForgerPhase::*, *};
use sylvanite_reduce::layer::{has, num, reply};
use sylvanite_reduce::trie::{Trie, get, set};

fn ready((p, a): (ForgerPhase, Act)) -> (St, Msg) {
    let Ready(s) = p else { panic!("not ready") };
    (s, returned(a))
}
fn empty(cx: &Ctx) -> St {
    ready(step(cx, 0, Fresh, 0, vec![], vec![])).0
}
/// Key 0 is given out.
fn live(cx: &Ctx) -> St {
    let mut s = empty(cx);
    let mut r = vec![5; REF_LEN];
    r[0] = cx.s.id;
    (s.keys.live, s.keys.given) = (set(s.keys.live, num(0), (vec![], r)), 1);
    s
}
fn half(a: bool, b: bool) -> Msg {
    reply(vec![], a.then(|| b"pk".to_vec()), b.then(|| b"ref".to_vec()), false)
}

#[test]
fn a_key_needs_both_strings() {
    let cx = p192t();
    for (a, b) in [(true, true), (true, false), (false, true)] {
        let (s, _) = ready(step(&cx, 1, Making(empty(&cx).keys, 0), 0, half(a, b), vec![]));
        assert_eq!(get(&s.keys.names, &half(a, b)[3]).is_some(), a && b);
        assert_eq!(get(&enliven(Trie::Empty, 0, &half(a, b)), &num(0)).is_some(), a && b);
    }
}

#[test]
fn labels_are_both_fields() {
    let mut labels = Trie::Empty;
    for (a, b, new) in [(1, 2, true), (1, 3, true), (4, 2, true), (1, 2, false)] {
        let fresh;
        (labels, fresh) = label(labels, &msg(&[&[a], &[b]]));
        assert_eq!(fresh, new);
    }
}

#[test]
fn points_are_key_tag_and_input() {
    let m = msg(&[&num(7), b"tag", b"x", b"y"]);
    assert_eq!(point(&m, 3), [&num(7)[..], &num(3), b"tag", b"y"].concat());
}

#[test]
fn right_outputs_are_paid_for_or_forged() {
    let cx = Ctx::new(&suites::B192);
    let (m, yes) = (msg(&[&num(0), b"", b"x", b"y", b"v"]), reply(vec![], None, None, true));
    let checked = |s| step(&cx, 1, Checked(s, m.clone()), 0, yes.clone(), vec![]).0;
    let served = |paid| {
        let mut s = live(&cx);
        s.book.cnt = set(s.book.cnt, pair(&num(0), b""), 1);
        s.fun.paid = set(s.fun.paid, pair(&num(0), b""), paid);
        s
    };
    // One answer pays for 31 inputs.
    assert!(matches!(checked(served(30)), Patch(_, k, _) if k == point(&m, 2)));
    assert!(matches!(checked(served(31)), Ready(s) if s.forgery.is_some()));
    // A key that was not given out is not excused by its corruption.
    let mut s = empty(&cx);
    s.book.corrupt = set(s.book.corrupt, num(0), true);
    assert!(matches!(checked(s), Ready(s) if s.forgery.is_some()));
}

#[test]
fn only_given_keys_are_corrupted() {
    let cx = p192t();
    for given in [0, 1] {
        let mut s = live(&cx);
        s.keys.given = given;
        let (Relay(s), a) = step(&cx, 1, Ready(s), 3, msg(&[&num(0)]), vec![]) else { panic!() };
        assert_eq!((member(&s.book.corrupt, &num(0)), asked(a)), (given == 1, msg(&[&[3], &num(0)])));
    }
}

#[test]
fn answered_requests_count_once() {
    let cx = p192t();
    let mut s = live(&cx);
    for (request, answered, n) in [(1, false, 0), (1, true, 1), (1, true, 1), (2, true, 2)] {
        let ans = reply(vec![], answered.then(Vec::new), None, false);
        s = ready(step(&cx, 1, Evaluated(s, msg(&[&num(0), b"t", &[request]])), 0, ans, vec![])).0;
        assert_eq!(count(&s.book.cnt, &pair(&num(0), b"t")), n);
    }
}

#[test]
fn values_and_tests_follow_the_input() {
    let cx = p192t();
    let value = |s, x: &[u8], w| ready(step(&cx, 1, Valued(s, msg(&[&num(0), b"t", x])), 0, vec![], vec![w; HW]));
    let test = |s, x: &[u8], y: &[u8]| ready(step(&cx, 1, Tested(s, msg(&[&num(0), b"t", x, y])), 0, vec![], vec![9; HW]));
    let long = vec![0; MAX_INPUT_LEN];
    let (s, a) = value(live(&cx), b"a", 1);
    let (s, b) = value(s, b"b", 2);
    let (s, c) = value(s, &long, 3);
    assert!(a[2] != b[2] && a[2].len() == DIGEST_BYTES);
    let (s, right) = test(s, b"a", &a[2]);
    let (s, wrong) = test(s, b"a", &b[2]);
    let (s, too_long) = test(s, &long, &c[2]);
    assert_eq!([has(&right, 3), has(&wrong, 3), has(&too_long, 3)], [true, false, false]);
    let (_, refused) = ready(step(&cx, 1, Ready(s), 6, msg(&[&num(0), b"t", &long]), vec![]));
    assert_eq!(refused, reply(vec![0], None, None, false));
}

#[test]
fn sessions_are_numbered_by_calls_of_start() {
    let cx = p192t();
    let call = msg(&[&num(0), b"t", b"x"]);
    let (s, _) = ready(step(&cx, 1, Ready(empty(&cx)), 8, call.clone(), vec![]));
    assert_eq!(s.cl.started, 0);
    let (s, _) = ready(step(&cx, 1, Ready(s), 9, call.clone(), vec![]));
    assert_eq!(s.cl.started, 1);
    let key = key(&cx);
    let tw = dummy::prepare(&cx, &key, b"t", &call, 2).unwrap();
    let (req, d) = dummy::blind(&cx, &key, b"t", &tw).unwrap();
    let (s, _) = ready(step(&cx, 1, Made(s, call, false, key, 1, req, d), 0, vec![], vec![]));
    assert!(s.cl.started == 2 && matches!(get(&s.cl.sessions, &num(1)), Some(Some(_))));
    let (s, _) = ready(step(&cx, 1, Finishing(s, msg(&[&num(1), b""]), vec![0]), 0, vec![], vec![]));
    assert!(s.cl.started == 2 && matches!(get(&s.cl.sessions, &num(1)), Some(None)));
}

#[test]
fn each_input_gets_an_output() {
    let cx = p192t();
    let mut p = Outs(empty(&cx), msg(&[&num(0), b"t", &[1], b"a", b"b"]), idle(), vec![], 3);
    p = step(&cx, 1, p, 0, vec![], vec![1; HW]).0;
    assert_eq!(ready(step(&cx, 1, p, 0, vec![], vec![2; HW])).1.len(), 6);
}

#[test]
fn the_forgery_is_read_once_and_ends_at_a_gap() {
    let cx = p192t();
    for (stored, want) in [(&[0u8, 1][..], [2, 2, 0, 0]), (&[0], [0; 4])] {
        let mut s = empty(&cx);
        for &i in stored {
            s.fun.found = set(s.fun.found, join(b"p", &num(i as u128)), msg(&[&[i], b"y"]));
        }
        let mut p = Rest(s, b"p".to_vec(), 2);
        for (i, n) in want.into_iter().enumerate() {
            let a;
            (p, a) = step(&cx, 1, p, 0, vec![], vec![]);
            let m = returned(a);
            assert!(m.len() == n && (n == 0 || m[0] == [1 - i as u8]));
        }
    }
}
