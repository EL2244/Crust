//! Single rules of the layers cache, guess and victim, and of the strings that index their tables.
mod common;
use common::*;
use sylvanite_core::params::{HW, MAX_INPUT_LEN};
use sylvanite_core::{client, params_ctx::Ctx, suites, wire::ct_words};
use sylvanite_reduce::cache::{self, CachePhase};
use sylvanite_reduce::guess::{self, GuessPhase, Kept};
use sylvanite_reduce::layer::{has, num, reply};
use sylvanite_reduce::trie::Trie;
use sylvanite_reduce::{books, draw, dummy};

#[test]
fn words_and_fields_end_with_the_string() {
    let b = [&3u64.to_le_bytes()[..], b"abc"].concat();
    assert_eq!([books::word(&b[..8], 0), books::word(&b[..7], 0), books::word(&b, 4)], [Some(3), None, None]);
    assert!(books::word(&b, 3).is_some());
    let at = [&[0; 5], &b[..]].concat();
    assert_eq!([books::field(&at, 5), books::field(&at[..15], 5)], [Some(16), None]);
    assert_eq!(books::pair(b"i", b"tag"), [b"i", &num(3)[..], b"tag"].concat());
}

#[test]
fn the_cache_is_indexed_by_ciphertext_and_tag() {
    let cx = p192t();
    let held = || cache::Held { key: key(&cx), pk: vec![], seen: Trie::Empty };
    let eval = |req: &[u8]| cache::step(&cx, CachePhase::Ready(held()), 5, msg(&[b"tag", req]), vec![]).0;
    let n = 8 * ct_words(&cx);
    let req: Vec<u8> = (0..1 << 20).map(|i| i as u8).collect();
    for len in [n, n + 9, (1 << 20) - 1] {
        assert!(matches!(eval(&req[..len]), CachePhase::Waiting(_, k) if k == [&req[..n], b"tag"].concat()));
    }
    assert!(matches!((eval(&req[..n - 1]), eval(&req)), (CachePhase::Ready(_), CachePhase::Ready(_))));
    for (answer, ok) in [(msg(&[]), false), (msg(&[b""]), true)] {
        assert_eq!(has(&returned(cache::step(&cx, CachePhase::Checking(held()), 0, answer, vec![]).1), 3), ok);
    }
}

#[test]
fn every_call_for_a_key_takes_a_number() {
    let state = || guess::State { challenge: vec![], told: false, count: 5, keys: Trie::Empty, labels: Trie::Empty };
    let count = |p| if let GuessPhase::Ready(s) = p { s.count } else { 0 };
    // KeyGen fails, since no suite has the number 0.
    assert_eq!(count(guess::step(0, 9, GuessPhase::Seeding(state()), 0, vec![], vec![0; HW]).0), 6);
    assert_eq!(count(guess::step(0, 5, GuessPhase::Ready(state()), 2, msg(&[b"one field"]), vec![]).0), 6);
    let mut s = state();
    for (a, b, new) in [(1, 2, true), (1, 3, true), (4, 2, true), (1, 2, false)] {
        s = match guess::step(0, 9, GuessPhase::Ready(s), 2, msg(&[&[a], &[b]]), vec![]).0 {
            GuessPhase::Seeding(s) if new => s,
            GuessPhase::Ready(s) if !new => s,
            _ => panic!(),
        };
    }
    assert_eq!(s.count, 6);
}

#[test]
fn tests_need_no_secret_key_and_the_forgery_passes() {
    let k = Kept { sk: vec![], pk: vec![], ek: vec![] };
    assert_eq!(guess::answer(2, &k, 7, &msg(&[b"", b"", b"", b""])), reply(vec![0], None, None, false));
    let after = |op| {
        let p = guess::step(2, 0, GuessPhase::Fresh, 0, vec![], vec![]).0;
        returned(guess::step(2, 0, p, op, msg(&[b"part"]), vec![]).1)
    };
    assert_eq!([after(10), after(11)], [reply(vec![], None, None, false), msg(&[b"part"])]);
}

#[test]
fn dummies_read_every_length_and_the_zero_seed() {
    let long = vec![0; MAX_INPUT_LEN];
    assert!(dummy::short(&msg(&[&long, b"", &long[1..]]), 1) && !dummy::short(&msg(&[b"", &long]), 0));
    let cx = Ctx::new(&suites::V192);
    assert_eq!(dummy::pick(&cx), client::sources(&cx, &[0; HW]));
}

/// Odd squares fail against a zero constant; the last try passes.
#[test]
fn the_sampler_makes_all_its_tries() {
    let mut c = vec![1; draw::gauss_words(&[0], 1)];
    c[2 * (draw::TRIES - 1)] = 0;
    assert_eq!(draw::gauss(&[0], 2, 1, &c), [-2]);
}
