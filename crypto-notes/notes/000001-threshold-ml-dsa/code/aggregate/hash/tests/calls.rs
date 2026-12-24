//! Each call against SHA-512 of its bytes, written out here from the framing, and the limits of the framing.
use aggregate_hash::{Blocks, Chain, Class, Hash, One, Strings, Tree, calls, frame, keccak, sha512};
use aggregate_hash::{keyed_start, statement_key, stream_block, tree_call_from};
use core::cell::Cell;
use sha2::Digest;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn bytes(w: &[u64]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_le_bytes()).collect()
}
fn call(label: &str, key: &[u64; 8], head: [u8; 8], body: &[u8]) -> Vec<u8> {
    let mut b0 = label.as_bytes().to_vec();
    b0.resize(64, 0);
    sha2::Sha512::digest([&b0[..], &bytes(key), &head, body].concat()).to_vec()
}
fn counted(words: usize, number: u8, byte: u8) -> [u8; 8] {
    let w = (words as u32).to_le_bytes();
    [w[0], w[1], w[2], w[3], number, 0, byte, 0]
}
fn round(label: &str, key: &[u64; 8], i: u8, cv: &[u8], m: &[u64], j: u32) -> Vec<u8> {
    let z = [(14, 3), (15, 2), (0, 1)].iter().find(|x| x.0 == (9 + m.len()) % 16).map_or(0, |x| x.1);
    call(label, key, counted(m.len(), i, 24), &[cv, &vec![0; 8 * z], &bytes(m), &j.to_le_bytes()].concat())
}
fn panics<T>(f: impl FnOnce() -> T) -> bool {
    catch_unwind(AssertUnwindSafe(f)).is_err()
}

#[test]
fn keyed_calls_are_their_bytes() {
    for (strings, name) in
        [(Strings::Outer, "outer"), (Strings::Flat, "flat-203"), (Strings::Flat142, "flat-142")]
    {
        let label = |what: &str| format!("aggregate/{name}-{what}");
        for n in (0..70).chain([200, 300]) {
            let known: Vec<u64> = (1..=n).collect();
            let key = statement_key(&One, strings, 24, &known);
            assert_eq!(
                bytes(&key),
                call(&label("key"), &[0; 8], counted(known.len(), 0, 24), &bytes(&known))
            );
            let mut chain = Chain::keyed(One, strings, &key, 24);
            let place = frame::tree_tail(1, 0, 5);
            let row: [u64; 6] = tree_call_from(&One, chain.tree_start(), known.len(), |k| known[k], place);
            let head = [5, 0, 0, 0, 0, 1, n as u8, (n >> 8) as u8];
            assert_eq!(bytes(&row), call(&label("tree"), &key, head, &bytes(&known))[..48]);
            chain.absorb_words(&known);
            let (t, with) = (chain.trial(), [&known[..], &[77]].concat());
            let tried = t.word(&One, &t.spread(&One), 77);
            assert_eq!(bytes(&[tried]), round(&label("round"), &key, 0, &[0; 64], &with, 1)[..8]);
            let block = |j| round(&label("round"), &key, 0, &[0; 64], &known, j);
            let got: Vec<u64> = (0..21).map(|_| chain.squeeze()).collect();
            assert_eq!(bytes(&got), [block(1), block(2), block(3)].concat()[..168]);
            chain.absorb(7);
            assert_eq!(bytes(&[chain.squeeze()]), round(&label("round"), &key, 1, &block(0), &[7], 1)[..8]);
        }
    }
}

#[test]
fn calls_with_no_key_are_their_bytes() {
    let plain = |label: &str, w: &[u64]| call(label, &[0; 8], (w.len() as u64).to_le_bytes(), &bytes(w));
    for n in 0..50 {
        let w: Vec<u64> = (0..n).collect();
        assert_eq!(bytes(&aggregate_hash::any_id(&One, &w)), plain("aggregate/any-id", &w));
        assert_eq!(bytes(&aggregate_hash::list_name(&One, &w)), plain("aggregate/flat-name", &w));
        assert_eq!(bytes(&aggregate_hash::list_id(&One, &w)), plain("aggregate/id", &w));
        assert_eq!(bytes(&aggregate_hash::flat_id(&One, &w)), plain("aggregate/flat-id", &w));
        let salt = call("aggregate/salt", &[0; 8], counted(w.len(), 0, 0x7d), &bytes(&w));
        assert_eq!(bytes(&aggregate_hash::list_salt(&One, 0x7d, &w)), salt[..56]);
    }
    assert_eq!(bytes(&aggregate_hash::any_salt(&One)), plain("aggregate/any-salt", &[])[..56]);
    let keys = [[3; frame::KEY_BYTES], [4; frame::KEY_BYTES]];
    let name: [u64; 8] = core::array::from_fn(|i| 0x0123_4567_89ab_cdef ^ (i as u64) << 60);
    let want = call("aggregate/flat-keys", &name, 488u64.to_le_bytes(), keys.as_flattened());
    assert_eq!(bytes(&aggregate_hash::key_digest(&One, &name, &keys)), want);
    for (start, label) in [
        (frame::MATRIX_START, "aggregate/matrix"),
        (frame::RING_PAIR_START, "aggregate/ring-pair"),
        (frame::ANY_PAIR_START, "aggregate/any-pair"),
        (frame::FLAT_PAIR_START, "aggregate/flat-pair"),
    ] {
        for (j, body) in [(0u32, &[9u64][..]), (905, &[9]), (70_000, &[1, 2, 3, 4, 5, 6, 7, 8])] {
            let head = (u64::from(j) | (body.len() as u64) << 32).to_le_bytes();
            assert_eq!(bytes(&stream_block(&One, &start, j, body)), call(label, &[0; 8], head, &bytes(body)));
        }
    }
}

#[test]
fn system_version_round_and_counter_enter_whole() {
    let (key, w) = ([3; 8], [1, 2, 3]);
    for byte in [0, 1, 24, 0x80, 0xff] {
        let want = call("aggregate/outer-key", &[0; 8], counted(3, 0, byte), &bytes(&w));
        assert_eq!(bytes(&statement_key(&One, Strings::Outer, byte, &w)), want);
        let salt = call("aggregate/salt", &[0; 8], counted(3, 0, byte), &bytes(&w));
        assert_eq!(bytes(&aggregate_hash::list_salt(&One, byte, &w)), salt[..56]);
        let (mut chain, mut cv) = (Chain::keyed(One, Strings::Outer, &key, byte), vec![0; 64]);
        for i in 0..600u16 {
            let head = [1, 0, 0, 0, i as u8, (i >> 8) as u8, byte, 0];
            let block = |j: u32| {
                let body = [&cv[..], &bytes(&[i.into()]), &j.to_le_bytes()].concat();
                call("aggregate/outer-round", &key, head, &body)
            };
            chain.absorb(i.into());
            assert_eq!(bytes(&[chain.squeeze()]), block(1)[..8]);
            if i == 599 {
                let rest: Vec<u64> = (1..8 * 70_000).map(|_| chain.squeeze()).collect();
                for j in [255, 256, 257, 65_535, 65_536, 70_000] {
                    assert_eq!(bytes(&rest[8 * (j - 1) - 1..][..8]), block(j as u32))
                }
            }
            cv = block(0)
        }
    }
    assert_eq!([frame::OUTER_DIGEST, frame::LEVEL3_DIGEST, frame::LIST_SALT_WORDS], [4, 6, 7]);
}

#[test]
fn draws_with_no_message_between_read_one_round() {
    let mut chain = Chain::keyed(One, Strings::Outer, &[3; 8], 24);
    chain.absorb(1);
    for i in 0..200 {
        chain.absorb_words(&[]);
        let block = round("aggregate/outer-round", &[3; 8], 0, &[0; 64], &[1], 1 + i / 8);
        assert_eq!(bytes(&[chain.squeeze()]), block[8 * (i as usize % 8)..][..8]);
    }
}

#[test]
fn a_chain_ends_before_its_count_of_rounds_wraps() {
    let mut chain = Chain::keyed(One, Strings::Outer, &[0; 8], 1);
    let mut round = || {
        chain.absorb(0);
        chain.squeeze()
    };
    (1..1 << 16).for_each(|_| _ = round());
    assert!(panics(round));
}

#[test]
fn labels_heads_and_digests_have_their_limits() {
    assert_eq!([0, 1, 64, 65].map(|n| panics(|| frame::prefix(&[7; 65][..n]))), [true, false, false, true]);
    assert!(panics(|| frame::prefix(b"a\0")));
    assert_eq!(frame::tree_tail(0x12, 3, 0x3456_789a), 0x1203_3456_789a);
    assert_eq!(frame::counted_head(0x1234_5678, 0x9abc, 0xde), 0xde_9abc_1234_5678);
    assert!(panics(|| frame::counted_head(1 << 32, 0, 0)));
    for (words, refused) in [(0, true), (1, false), (8, false), (9, true)] {
        let class = Class { number: 3, digest_words: words };
        assert_eq!(panics(|| class.level_under(Strings::Flat)), refused);
        assert_eq!(panics(|| Tree::of_level(0xc500_0103 | u32::from(words) << 16)), refused)
    }
}

#[test]
fn keccak_gives_sha3() {
    use aggregate_hash::States;
    for len in [0, 1, 71, 135] {
        let input: Vec<u8> = (0..len).map(|i| (3 * i + 1) as u8).collect();
        let mut block = [0u8; 200];
        block[..len].copy_from_slice(&input);
        block[len] ^= 0x06;
        block[135] ^= 0x80;
        let state: [u64; 25] = core::array::from_fn(|i| u64::from_le_bytes(block.as_chunks().0[i]));
        assert_eq!(bytes(&One.f1600_head::<4>(state)), sha3::Sha3_256::digest(&input)[..]);
        assert_eq!(bytes(&keccak::f1600_head::<u64, 4>(state)), sha3::Sha3_256::digest(&input)[..]);
        assert_eq!(state[16] & frame::LAST, frame::LAST);
        assert_eq!(frame::LAST.count_ones(), 1);
    }
}

#[test]
fn labels_and_trees_are_apart() {
    use frame::*;
    let labels = [
        TREE,
        ROUND,
        STATEMENT,
        LIST,
        NAME,
        FLAT_ID,
        KEYS,
        FLAT_PAIR,
        OUTER_TREE,
        OUTER_ROUND,
        OUTER_KEY,
        LIST_ID,
        RING_PAIR_LABEL,
        LIST_SALT,
        MATRIX_LABEL,
        ANY_PAIR_LABEL,
        ANY_SALT,
        ANY_ID,
        TREE_142,
        ROUND_142,
        STATEMENT_142,
        LIST_142,
    ];
    assert_eq!(labels.iter().collect::<std::collections::BTreeSet<_>>().len(), labels.len());
    for (label, text) in [(LIST, "aggregate/flat-203-list"), (LIST_142, "aggregate/flat-142-list")] {
        let row: [u64; 8] = tree_call_from(&One, &keyed_start(&One, label, &[5; 8]), 1, |_| 9, 0);
        assert_eq!(bytes(&row), call(text, &[5; 8], [0, 0, 0, 0, 0, 0, 1, 0], &bytes(&[9])));
    }
    assert_eq!([REGISTRY, C1, C2, LEVEL_0], [0, 1, 2, 16]);
    assert_eq!([0, 1, 2, 3, 63].map(outer_tree), [1, 16, 17, 18, 78]);
    assert!(panics(|| outer_tree(64)));
}

#[test]
fn level_words_name_their_parts() {
    let class = Class { number: 0x93, digest_words: 6 };
    for (strings, code) in [(Strings::Flat, 0xc5), (Strings::Flat142, 0xc6)] {
        let word = class.level_under(strings);
        assert_eq!(word, code << 24 | 0x06_0093);
        assert_eq!(
            (Hash::of_level(word.into()), Strings::of_level(word.into())),
            (Hash::Sha512(class), strings)
        );
        let tree = frame::tree_level(word, 17);
        assert_eq!(tree, code << 24 | 0x06_1193);
        assert_eq!(frame::tree_level(tree, 2), code << 24 | 0x06_0293);
        assert_eq!(Tree::of_level(tree), Some(Tree { number: 17, digest_words: 6 }));
        assert!(panics(|| Tree::of_level(word)));
    }
    assert_eq!(Hash::of_level(0xc406_0093), Hash::Keccak12);
    assert_eq!((frame::tree_level(0x1234, 17), Tree::of_level(0x1234)), (0x1234, None));
}

/// The plain form, which counts its compressions.
struct Counted(Cell<usize>);
impl Blocks for Counted {
    type V = u64;
    fn all(&self, x: u64) -> u64 {
        x
    }
    fn mix(&self, a: u64, b: u64) -> u64 {
        a ^ b
    }
    fn turn(&self, a: u64) -> u64 {
        a.swap_bytes()
    }
    fn compress(&self, h: &mut [u64; 8], block: &[u64; 16]) {
        self.0.set(self.0.get() + 1);
        *h = sha512::compress_plain(*h, *block)
    }
}

#[test]
fn the_forms_of_the_compression_agree() {
    for words in 0..80 {
        let counted = Counted(Cell::new(0));
        let word = |k: usize| (k as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let plain: [u64; 8] = tree_call_from(&counted, &sha512::IV, words, word, 3);
        assert_eq!(plain, tree_call_from::<_, 8>(&One, &sha512::IV, words, word, 3));
        assert_eq!(counted.0.get(), calls::tree_blocks(words));
    }
}

#[test]
fn calls_past_their_limits_panic() {
    let row = |n: usize| panics(|| tree_call_from::<_, 4>(&One, &sha512::IV, n, |_| 0, 0));
    assert_eq!([row((1 << 16) - 1), row(1 << 16)], [false, true]);
    let block = |n: usize| panics(|| stream_block(&One, &sha512::IV, 0, &vec![0; n]));
    assert_eq!([block(12), block(13)], [false, true]);
    /// A list that names one key more than it holds.
    struct Short<'a>(core::slice::Iter<'a, [u8; frame::KEY_BYTES]>);
    impl<'a> Iterator for Short<'a> {
        type Item = &'a [u8; frame::KEY_BYTES];
        fn next(&mut self) -> Option<Self::Item> {
            self.0.next()
        }
    }
    impl ExactSizeIterator for Short<'_> {
        fn len(&self) -> usize {
            self.0.len() + 1
        }
    }
    assert!(panics(|| aggregate_hash::key_digest(&One, &[0; 8], Short([[0; frame::KEY_BYTES]].iter()))));
}
