//! Settings, encodings and malformed input. Each refusal stands beside a case that passes.
mod common;

use common::*;
use harness::seed::Seeds;
use mldsa::{Q, Xof};
use quorum_lock::field::{BYTES, decode, encode};
use quorum_lock::hash::multipliers;
use quorum_lock::{Abort, K, MAX_N, MAX_PAYLOAD, Params, TAG, Vote, deal, lab, load, open};

#[test]
fn settings_have_bounds() {
    assert!(lab::weakened(MAX_N, MAX_PAYLOAD, K, 32).is_ok() && lab::weakened(1, 0, 0, 0).is_ok());
    for (n, payload, terms, tag) in
        [(0, 0, K, 1), (MAX_N + 1, 0, K, 1), (4, MAX_PAYLOAD + 1, K, 1), (4, 0, K + 1, 1), (4, 0, K, 33)]
    {
        assert_eq!(lab::weakened(n, payload, terms, tag), Err(Abort::Params));
    }
    let cells = [4, 6, 7, 25, 100].map(|n| Params::new(n, 0).map(|p| (p.t(), p.f())).unwrap());
    assert_eq!(cells, [(3, 1), (5, 1), (5, 2), (17, 8), (67, 33)]);
}

#[test]
fn an_element_has_one_encoding() {
    for place in 0..9 {
        for (value, reduced) in [(Q - 1, true), (Q, false), ((1 << 23) - 1, false)] {
            let (mut a, mut bytes) = (elem(place as u64), Vec::new());
            a[place] = value;
            encode(&a, &mut bytes);
            assert_eq!(bytes.len(), BYTES);
            assert_eq!(decode(&bytes, 0, 1), reduced.then(|| vec![a]));
            for bit in 0..207 {
                assert_eq!(bytes[bit / 8] >> (bit % 8) & 1, (a[bit / 23] >> (bit % 23) & 1) as u8);
            }
            bytes[25] ^= 128;
            assert_eq!(decode(&bytes, 0, 1), None);
        }
    }
}

#[test]
fn two_values_out_of_range_do_not_cancel() {
    let (mut one, mut two, mut bytes) = (elem(1), elem(2), Vec::new());
    (one[0], two[0], two[1]) = (Q, Q, Q);
    [one, one, two].iter().for_each(|a| encode(a, &mut bytes));
    assert_eq!((decode(&bytes, 0, 2), decode(&bytes, 2 * BYTES, 1)), (None, None));
}

#[test]
fn votes_and_shares_have_one_length_and_reduced_elements() {
    let w = World::new(7, Seeds::Fixed("parts"), 0);
    let (p, vote) = (&w.p, w.vote(2, b"m"));
    let sent = vote.encode();
    assert_eq!(sent, w.share(2).lock(b"m", &w.payloads[2], &w.seed(2)).unwrap());
    assert_eq!(Vote::decode(p, &sent), Ok(vote));
    // Each string gets a check that fits it, so that the tests of form decide.
    let load = |i: usize, body: &[u8]| load(p, &INSTANCE, i, &checked(p, i, body)).map(|_| ());
    let body = w.stored[6][..p.share_len()].to_vec();
    assert_eq!(checked(p, 6, &body), *w.stored[6]);
    assert_eq!(load(6, &body), Ok(()));
    assert_eq!(load(7, &body), Err(Abort::Malformed));
    for (bytes, element) in [(&sent, 40 + 2 * BYTES), (&body, 0), (&body, p.share_len() - BYTES)] {
        let mut over = bytes.clone();
        over[element + 25] = 255;
        for bad in [over, bytes[1..].to_vec(), [bytes, &[0][..]].concat(), Vec::new()] {
            assert_eq!(Vote::decode(p, &bad), Err(Abort::Malformed));
            assert_eq!(load(6, &bad), Err(Abort::Malformed));
        }
    }
    assert_eq!(w.share(2).lock(b"m", &[0; 31], &w.seed(2)), Err(Abort::Malformed));
    let all: Vec<_> = w.votes(b"m").iter().map(Vote::encode).collect();
    assert!(open(p, &INSTANCE, b"m", &all).is_ok());
    assert_eq!(open(p, &INSTANCE, b"m", &all[..6]).err(), Some(Abort::Malformed));
    assert_eq!(open(p, &INSTANCE, b"m", &[&all[..], &all[..1]].concat()).err(), Some(Abort::Malformed));
    assert_eq!(open(p, &[8; 32], b"m", &all).err(), Some(Abort::Closed));
}

#[test]
fn each_byte_of_a_tag_and_of_a_check_counts() {
    let w = World::new(4, Seeds::Fixed("bytes"), 0);
    let (votes, d) = (w.votes(b"m"), digest(b"m"));
    let keys = interpolate(4, &[0, 1, 2].map(|j| (j, &votes[j].row[..])));
    assert!(!votes[1].rejects(&w.p, &d, 1, 2, &votes[2].row) && votes[1].passes(&d, 1, &keys));
    for k in 0..24 {
        let mut vote = votes[1].clone();
        vote.tags[2 * TAG + k % TAG] ^= 128;
        vote.check[k] ^= 128;
        assert!(vote.rejects(&w.p, &d, 1, 2, &votes[2].row) && !vote.passes(&d, 1, &keys));
        assert!(!vote.rejects(&w.p, &d, 1, 3, &votes[3].row));
    }
    assert!([(4, 2), (1, 4), (257, 2)].iter().all(|&(i, j)| votes[1].rejects(&w.p, &d, i, j, &votes[2].row)));
    assert!([0, 255, 257, usize::MAX].iter().all(|&i| votes[1].decrypt(&d, i, &keys).is_none()));
}

/// A digest whose stream holds the value q itself among its first candidates.
#[test]
fn the_sampler_skips_q() {
    let candidates = |d: &[u8; 48]| {
        let mut bytes = [0; 135];
        Xof::labelled(b"quorum-lock/multipliers").with(d).finish().squeeze(&mut bytes);
        bytes.chunks(3).map(|b| u32::from_le_bytes([b[0], b[1], b[2] % 128, 0])).collect::<Vec<_>>()
    };
    let d = (0u32..).map(|k| digest(&k.to_le_bytes())).find(|d| candidates(d).contains(&Q)).unwrap();
    let kept: Vec<_> = candidates(&d).into_iter().filter(|&x| x < Q).collect();
    assert_eq!(multipliers(&d).concat()[..kept.len()], kept);
}

#[test]
fn one_seed_deals_each_instance_apart() {
    let p = Params::new(4, 0).unwrap();
    let first = |instance: &[u8; 32]| deal(&p, instance, &[1; 32]).unwrap()[0][..p.share_len()].to_vec();
    assert!(first(&[1; 32]) == first(&[1; 32]) && first(&[1; 32]) != first(&[2; 32]));
}

#[test]
fn a_vote_counts_only_at_the_place_of_its_sender() {
    let w = World::new(4, Seeds::Fixed("places"), 0);
    let mut votes: Vec<_> = w.votes(b"m").into_iter().map(Some).collect();
    votes[3] = None;
    assert!(w.open(b"m", &votes).is_ok());
    votes.swap(2, 3);
    assert_eq!(w.open(b"m", &votes).err(), Some(Abort::Closed));
}
