//! The hedge: equal inputs and tapes give equal draws, and any change gives unrelated ones.

use prime_native::hedge::{hedge, Sizes};

fn draws(key: u8, input: &[u8], t0: u8, last: u8) -> Vec<u8> {
    let mut t1 = vec![0; 100_000];
    *t1.last_mut().unwrap() = last;
    hedge(&[key; 32], input, &[t0; 32], &mut t1);
    t1
}

#[test]
fn one_change_renews_all_draws() {
    let base = draws(0, b"in", 0, 0);
    assert_eq!(base, draws(0, b"in", 0, 0));
    for other in [draws(1, b"in", 0, 0), draws(0, b"im", 0, 0), draws(0, b"in", 1, 0), draws(0, b"in", 0, 1)] {
        let equal = base.iter().zip(&other).filter(|(a, b)| a == b).count();
        assert!((250..550).contains(&equal));
    }
}

#[test]
fn the_draws_take_67_mb() {
    assert_eq!(Sizes::mergeable().draws(), 66_800_112);
}
