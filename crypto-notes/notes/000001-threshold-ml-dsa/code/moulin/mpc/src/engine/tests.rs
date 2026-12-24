use num_bigint::BigInt;

use super::multiply::top_bits;
use super::params::*;
use super::recent::Recent;
use super::relations::split;
use super::sample::{Draws, interval, narrow, small};
use crate::crs::Crs;
use crate::layout::{Layout, SLOTS};
use crate::ring::{I192, Modulus, Residues};
use crate::testing::tape;

/// The chain of n draws whose extra weight is k fifths of the last weight, rounded down.
pub fn fifths((n, k): (usize, u64)) -> Chain {
    let whole = Chain::times(n, k / 5).extra;
    Chain { draws: n, extra: whole.add(I192::from_i128(Chain::times(n, k % 5).extra.low_i128() / 5)) }
}

#[test]
fn split_keeps_both_bounds_to_the_last_value() {
    let (gap, bound, rest) = (UPSILON.low_i128(), I192::from_i64(1_000), I192::from_i64(77));
    let holds = |x: i128| split(&Residues::of_wide(Modulus::Q2, &[x]), UPSILON, bound, rest);
    for sign in [1, -1] {
        assert_eq!(holds(sign * (1_000 * gap + 77)), (vec![sign as i64 * 1_000], true));
        assert!(!holds(sign * (1_000 * gap + 78)).1 && !holds(sign * 1_001 * gap).1);
    }
    assert_eq!(
        [holds(gap / 2 - 1).0, holds(gap / 2).0, holds(-gap / 2).0, holds(-gap / 2 - 1).0],
        [[0], [1], [0], [-1]]
    );
}

#[test]
fn top_bits_round_at_each_half() {
    let big = |x: I192| BigInt::from_signed_bytes_le(&x.0.map(u64::to_le_bytes).concat());
    let (q, b) = (Modulus::Q1.value(), product_bits(128));
    for k in [0u64, 1, 12_345_678_901, (1 << b) - 1] {
        let half: BigInt = (big(q) * (2 * k + 1)) >> (b + 1);
        let words = half.to_u64_digits().1;
        let below = I192([words[0], words[1], words.get(2).copied().unwrap_or(0)]);
        assert_eq!([top_bits(below, b), top_bits(below.add(I192::ONE), b)], [k, (k + 1) % (1 << b)]);
    }
}

#[test]
fn samplers_have_their_widths_and_ranges() {
    let (draws, count) = (Draws::fresh(tape("widths")), 1 << 16);
    let deviation = |x: &[i64]| (x.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / x.len() as f64).sqrt();
    let width = |s: f64, x: &[i64]| (deviation(x) / s - 1.0).abs() < 0.02;
    assert!(width(4.2, &small(&draws, "a", 0, count)) && !width(4.5, &small(&draws, "a", 0, count)));
    assert!(width(13.2 * (1.0f64 + 36.0 + 1_681.0).sqrt(), &narrow(&draws, "b", 0, MASK, count)));
    let (masks, size) = (interval(&draws, "c", 0, KEY_INTERVAL, count), KEY_INTERVAL.size);
    assert!(masks.iter().all(|x| x.less(size) != 0 && x.less(size.negate()) == 0));
    assert!(width(size.low_i64() as f64 / 3f64.sqrt(), &Vec::from_iter(masks.iter().map(|x| x.low_i64()))));
    let inner = size.sub(KEY_INTERVAL.margin);
    let edges = [inner.sub(I192::ONE), inner, inner.negate(), inner.negate().sub(I192::ONE)];
    assert_eq!(edges.map(|x| KEY_INTERVAL.outside(x) != 0), [false, true, false, true]);
}

#[test]
fn a_string_holds_what_was_expanded_alone() {
    let (mut crs, layout) = (Crs::new(), Layout::new(2, &[], &[], 3, 0));
    crs.expand_for(Some([1; 64]), &[1, 3], &layout);
    assert!(crs.holds(Some([1; 64]), &[1, 3], &layout) && !crs.holds(Some([2; 64]), &[1, 3], &layout));
    assert!(!crs.holds(Some([1; 64]), &[2], &layout));
    assert!(!crs.holds(Some([1; 64]), &[1], &Layout::new(3, &[], &[], 3, 0)));
}

#[test]
fn opened_and_held_places_part_the_pairs() {
    let layout = Layout::new(2, &[[1, 0], [0, 0], [1, 1]], &[(1, 0..3), (1, 9..SLOTS), (2, 4..5)], 3, 0);
    let mut seen = Vec::from_iter((0..2).flat_map(|place| layout.held(place, 2)).flatten());
    assert_eq!(layout.held_count(0, 2) + layout.held_count(1, 2), seen.len());
    let opened = Vec::from_iter(layout.products().filter(|&place| layout.shown(place)));
    assert!(opened.iter().enumerate().all(|(k, &place)| layout.shown_index(place) == Some(k)));
    assert_eq!((opened.len(), layout.held_count(1, 2)), (layout.shown_count(), 6));
    seen.extend(opened);
    seen.sort();
    assert_eq!(seen, Vec::from_iter(layout.products()));
    assert_eq!([layout.product(SLOTS + 7, 7), layout.square(SLOTS)], [2 * SLOTS + 7, 4 * SLOTS]);
}

#[test]
fn the_ciphertext_used_longest_ago_leaves() {
    let mut recent = Recent::new();
    (0..7).for_each(|k| assert_eq!(recent.position(k), (k, true)));
    assert_eq!(
        [recent.position(0), recent.position(9), recent.position(0)],
        [(0, false), (1, true), (0, false)]
    );
}

#[test]
#[should_panic(expected = "a product takes two slots of ciphertexts")]
fn a_product_of_a_pair_slot_is_refused() {
    let layout = Layout::new(2, &[[1, 0], [0, 0], [1, 1]], &[], 3, 0);
    layout.product(0, layout.products().start + 1);
}

#[test]
#[should_panic(expected = "a pair joins two ciphertexts")]
fn a_pair_beyond_the_ciphertexts_is_refused() {
    Layout::new(2, &[[0, 2]], &[], 3, 0);
}

#[test]
#[should_panic(expected = "whole groups of four")]
fn small_takes_whole_groups_of_four() {
    small(&Draws::fresh(tape("draws")), "x", 0, 6);
}
