//! A stored share loads only whole, and only for its own instance and party. A seed of zeros serves no call.
mod common;

use common::*;
use harness::seed::Seeds;
use quorum_lock::field::{BYTES, ZERO};
use quorum_lock::hash::salt;
use quorum_lock::{Abort, K, Params, deal, load};

/// Whether the bytes load, and whether the vote on them then opens to anyone under the key 0.
fn shows(w: &World, i: usize, bytes: &[u8]) -> Result<bool, Abort> {
    let vote = load(&w.p, &INSTANCE, i, bytes)?.vote(b"m", &w.payloads[i], &w.seed(i))?;
    Ok(vote.decrypt(&digest(b"m"), i, &[ZERO]).as_ref() == Some(&w.payloads[i]))
}

#[test]
fn an_erased_or_torn_share_does_not_load() {
    for n in [4, 25, 100] {
        let w = World::new(n, Seeds::Fixed("torn"), 0);
        let (body, columns) = (w.p.share_len(), BYTES * (K + 1) * (w.p.f() + 1));
        assert_eq!(shows(&w, 3, &w.stored[3]), Ok(false), "the twin");
        for from in [0, columns, 512, body - BYTES, body, w.p.stored_len() - 1] {
            let mut torn = w.stored[3].clone();
            torn[from..].fill(0);
            assert_eq!(shows(&w, 3, &torn), Err(Abort::Malformed), "zeros from {from} on");
        }
        let mut kept = w.stored[3].clone();
        kept[columns..body].fill(0);
        assert_eq!(shows(&w, 3, &kept), Err(Abort::Malformed), "zero columns before the old check");
        assert_eq!(shows(&w, 3, &checked(&w.p, 3, &kept[..body])), Ok(true), "what the check prevents");
    }
}

#[test]
fn each_byte_of_a_stored_share_counts() {
    let w = World::new(4, Seeds::Fixed("each byte"), 0);
    for at in 0..w.p.stored_len() {
        for bit in [1, 128] {
            let mut changed = w.stored[1].clone();
            changed[at] ^= bit;
            assert_eq!(shows(&w, 1, &changed), Err(Abort::Malformed), "byte {at}");
        }
    }
    for cut in [0, 31, 32, w.p.share_len(), w.p.stored_len() - 1] {
        assert_eq!(shows(&w, 1, &w.stored[1][..cut]), Err(Abort::Malformed));
    }
    assert_eq!(shows(&w, 1, &[&w.stored[1][..], &[0]].concat()), Err(Abort::Malformed));
}

#[test]
fn a_share_loads_under_its_own_names_alone() {
    let w = World::new(7, Seeds::Fixed("names"), 0);
    for i in 0..7 {
        for j in (0..9).chain([i + 256, usize::MAX]) {
            assert_eq!(load(&w.p, &INSTANCE, j, &w.stored[i]).is_ok(), i == j, "{i} as {j}");
        }
        for at in [0, 31] {
            let mut other = INSTANCE;
            other[at] ^= 1;
            assert!(load(&w.p, &other, i, &w.stored[i]).is_err());
        }
    }
    // Six polynomials of 4 parties and five of 5 take the same bytes.
    let (four, five) =
        (World::new(4, Seeds::Fixed("sizes"), 0), World::weakened(5, K - 1, 10, Seeds::Fixed("sizes"), 0));
    assert_eq!(four.p.stored_len(), five.p.stored_len());
    assert!(
        load(&five.p, &INSTANCE, 0, &four.stored[0]).is_err()
            && load(&five.p, &INSTANCE, 0, &five.stored[0]).is_ok()
    );
}

/// Under a known seed the salt of a vote tests guesses of a payload that never opened. Only zeros are refused.
#[test]
fn a_voter_refuses_a_seed_of_zeros() {
    let w = World::new(4, Seeds::Fixed("erased seed"), 0);
    assert_eq!(w.share(1).vote(b"m", &w.payloads[1], &[0; 32]), Err(Abort::Malformed));
    assert_eq!(w.share(1).lock(b"m", &w.payloads[1], &[0; 32]), Err(Abort::Malformed));
    for at in 0..32 {
        let mut seed = [0; 32];
        seed[at] = 128;
        let vote = w.share(1).vote(b"m", &w.payloads[1], &seed).unwrap();
        assert_eq!(vote.salt, salt(&seed, 2, &digest(b"m"), &w.payloads[1]), "a known seed tests a guess");
        assert_eq!(w.share(1).lock(b"m", &w.payloads[1], &seed), Ok(vote.encode()));
    }
}

#[test]
fn the_dealer_refuses_a_seed_of_zeros() {
    let p = Params::new(4, 0).unwrap();
    assert_eq!(deal(&p, &INSTANCE, &[0; 32]), Err(Abort::Malformed));
    for at in 0..32 {
        let mut seed = [0; 32];
        seed[at] = 128;
        assert!(deal(&p, &INSTANCE, &seed).is_ok());
    }
}
