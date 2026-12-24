//! The hedge of section 7: each of its inputs moves it, and no pair key does. tests/messages.rs holds each call to it.
use glaze::dealer;
use glaze::session::{Key, hedge, step};
use glaze_proof::Params;

fn key() -> Key {
    (0..8).find_map(|s| dealer::deal(8, 8, Params::level192(), &[s; 32]).ok()).expect("a key").1.remove(3)
}

#[test]
fn each_input_moves_the_hedge_and_no_pair_key_does() {
    let seed = |change: fn(&mut Key), step: u8, request: &[u8], fresh: &[u8]| {
        let mut k = key();
        change(&mut k);
        hedge(&k, step, request, fresh).key()
    };
    let first = seed(|_| {}, step::COMMIT, b"ab", b"c");
    assert_eq!(first, seed(|k| (k.pairs[2], k.pairs[4]) = ([1; 32], [2; 32]), step::COMMIT, b"ab", b"c"));
    let others = [
        seed(|k| k.pairs[3][0] ^= 1, step::COMMIT, b"ab", b"c"),
        seed(|k| k.pairs[3][31] ^= 1, step::COMMIT, b"ab", b"c"),
        seed(|k| k.group[63] ^= 1, step::COMMIT, b"ab", b"c"),
        seed(|k| (k.id, k.pairs[4]) = (4, k.pairs[3]), step::COMMIT, b"ab", b"c"),
        seed(|_| {}, step::SCORE, b"ab", b"c"),
        seed(|_| {}, step::COMMIT, b"aa", b"c"),
        seed(|_| {}, step::COMMIT, b"ab", b"d"),
        seed(|_| {}, step::COMMIT, b"a", b"bc"),
    ];
    assert!(others.iter().all(|x| *x != first));
    let steps = [step::ENGINE, step::START, step::CHECK, step::COMMIT, step::SCORE, step::PROVE];
    assert_eq!(steps, [0, 1, 2, 3, 4, 5]);
}
