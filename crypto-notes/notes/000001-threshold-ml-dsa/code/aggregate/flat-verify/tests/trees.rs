//! Tests of trees, the transcript, grinding and query positions of the forms with an opening of their own.
#![cfg(not(feature = "gf128"))]
include!("kit/name.rs");
mod parts;

use aggregate_hash::One;
use aggregate_hash::frame::LIST;
use aggregate_hash::frame::LIST_142;
use aggregate_hash::frame::tree_tail;
use aggregate_hash::keyed_start;
use aggregate_hash::tree_call_from;
use flat_verify::Check;
use flat_verify::Refusal;
use flat_verify::opening::positions;
use flat_verify::opening::positions_of_sets;
use flat_verify::oracle::Start;
use flat_verify::oracle::list_start;
use flat_verify::oracle::tree_calls;
use flat_verify::pins::Pin;
use flat_verify::pins::REGISTERED;
use flat_verify::primes;
use flat_verify::transcript::DIGEST as D;
use flat_verify::transcript::Reader;
use flat_verify::tree;
use flat_verify::tree::root;
use parts::*;

const NAME: [u64; 8] = [3; 8];
fn start() -> Start {
    list_start(&NAME)
}

#[test]
fn a_root_needs_fitting_inputs() {
    let (rows, siblings) = ([1, 2, 3, 4], [9; 3 * D + 1]);
    let at = |positions: &[u32], sent: usize| root(&start(), 1, 3, positions, &rows, 2, &siblings[..sent]);
    assert!(at(&[1, 2], 3 * D).is_some());
    assert_eq!(at(&[1, 2], 3 * D + 1), None, "a word past the last sibling");
    assert_eq!(at(&[1, 2], 2 * D), None, "a sibling too few");
    assert_eq!(at(&[2, 1], 3 * D), None, "positions that fall");
    assert!(at(&[2, 3], 2 * D).is_some());
    assert_eq!(at(&[2, 3], 3 * D), None, "a sibling left over");
    assert_eq!(at(&[3, 2], 2 * D), None, "a pair in falling order");
    assert_eq!(at(&[10, 11], 2 * D), None, "positions past the tree");
    assert_eq!(root(&start(), 1, 1, &[0, 0], &rows, 2, &siblings[..2 * D]), None, "a position twice");
}
#[test]
fn trees_fit_their_inputs() {
    let words: Vec<u64> = (0..200).collect();
    let root = |at: &[u32], rows: usize, siblings: usize| {
        root(&start(), 1, 4, at, &words[..rows], 5, &words[100..100 + D * siblings])
    };
    for (at, count) in [(&[3][..], 4), (&[2, 3], 3), (&[0, 15], 6), (&[7, 8], 6)] {
        assert_eq!(tree::siblings(4, at), count);
        let rows = 5 * at.len();
        assert!(root(at, rows, count).is_some());
        assert_eq!(root(at, rows, count - 1), None);
        for wrong in [rows - 5, rows - 1, rows + 1, rows + 5] {
            assert_eq!(root(at, wrong, count), None)
        }
    }
    assert_eq!(root(&[], 0, 4), None);
}
/// A tree built from its rows has the root that the check computes, and its tree number changes that root.
#[test]
fn a_built_tree_meets_its_check() {
    let rows: Vec<u64> = (0..6).collect();
    let top = |t: u8| tree::parents_of(&start(), t, 1, 0, &tree::leaves_from(&start(), t, 0, &rows, 3))[0];
    for t in [0, 2, 16] {
        assert_eq!(root(&start(), t, 1, &[0, 1], &rows, 3, &[]), Some(top(t)))
    }
    assert_ne!(top(0), top(2))
}
#[test]
fn calls_in_batches_equal_single_calls() {
    let words: Vec<u64> = (0..9 * 40).map(mix).collect();
    let at: Vec<u32> = (0..9).map(|i| 5 * i).collect();
    let state = keyed_start(&One, if cfg!(feature = "gf192") { LIST_142 } else { LIST }, &NAME);
    for width in 1..=40 {
        let single =
            |i: usize| tree_call_from(&One, &state, width, |k| words[i * width + k], tree_tail(3, 1, at[i]));
        let want: Vec<[u64; D]> = (0..9).map(single).collect();
        assert_eq!(tree_calls(&start(), 3, 1, &at, &words[..9 * width], width), want)
    }
    assert!(tree_calls(&start(), 3, 1, &[], &[], 2 * D).is_empty())
}
/// GRIND(g) accepts a nonce exactly when the drawn word has at least g low zero bits.
#[test]
fn grinding_tests_its_exact_bits() {
    for (before, bits) in [(0, 1), (7, 9), (8, 11)] {
        let zeros = |nonce: u64| {
            let proof = [vec![5; before], vec![nonce]].concat();
            let mut tr = Reader::keyed(134, &[1, 2], &proof);
            tr.words(before + 1).unwrap();
            tr.draw().trailing_zeros()
        };
        let verdict = |want: u32| {
            let proof = [vec![5; before], vec![(0..).find(|n| zeros(*n) == want).unwrap()]].concat();
            let mut tr = Reader::keyed(134, &[1, 2], &proof);
            tr.words(before).unwrap();
            tr.grind(bits)
        };
        assert_eq!([bits - 1, bits, bits + 1].map(verdict), [Err(Refusal(Check::Grinding)), Ok(()), Ok(())])
    }
}
#[test]
fn a_transcript_is_bound_to_its_byte_and_statement() {
    let first = |byte: u8, statement: &[u64]| Reader::keyed(byte, statement, &[]).draw();
    assert!(first(134, &[1]) != first(136, &[1]) && first(134, &[1]) != first(134, &[2]));
    let mut tr = Reader::keyed(134, &[1], &[4, 5]);
    assert_eq!(tr.words(3).err(), Some(Refusal(Check::ProofShort)));
    assert!(tr.words(1).is_ok());
    assert_eq!(tr.finish(), Err(Refusal(Check::ProofLong)))
}
/// Queries take the low halves of the drawn words first and then their high halves.
#[test]
fn queries_read_both_halves_of_their_words() {
    let words = [7 << 32 | 1, 9 << 32 | 2];
    assert_eq!((positions(&words, 3, 32), positions(&words, 4, 3)), (vec![1, 2, 7], vec![1, 2, 7, 1]));
    assert_eq!(positions_of_sets(&words, &[(1, 8), (3, 2)]), [vec![1], vec![2, 3, 1]])
}
/// With two ciphertexts at n = 14, the ring rounds bind a fifth digit bit in a round on F' alone.
#[test]
fn two_ciphertexts_add_one_round() {
    for (n, ciphertexts) in [(12, 1), (14, 2)] {
        let pin = Pin { grind_first: 0, n, ..REGISTERED[1].base };
        let (both, alone) = (n + 8, 3 + ciphertexts);
        let proof: Vec<u64> = (0..20 * both as u64 + 10 * alone as u64).collect();
        let run = |proof: &[u64]| {
            let mut tr = Reader::keyed(pin.byte, &[1], proof);
            let r = primes::rounds(&mut tr, &pin)?;
            tr.finish().map(|_| r)
        };
        let r = run(&proof).unwrap();
        let lengths = [&r.digit, &r.digest.coefficient, &r.digest.slot].map(Vec::len);
        assert_eq!(lengths, [alone, 8, n]);
        assert_eq!([r.ring.coefficient.len(), r.ring.slot.len()], [8, n]);
        assert!(run(&proof[1..]).is_err() && run(&[&proof[..], &[0]].concat()).is_err());
        let mut other = proof.clone();
        other[20 * both] ^= 1;
        let moved = run(&other).unwrap();
        assert_eq!((&moved.digest, &moved.ring), (&r.digest, &r.ring));
        assert_ne!(moved.digit[alone - 1], r.digit[alone - 1]);
        let mut other = proof.clone();
        other[20 * both + 10] ^= 1;
        let moved = run(&other).unwrap();
        assert_eq!(moved.digit[alone - 1], r.digit[alone - 1]);
        assert_ne!(moved.digit[alone - 2], r.digit[alone - 2])
    }
}
