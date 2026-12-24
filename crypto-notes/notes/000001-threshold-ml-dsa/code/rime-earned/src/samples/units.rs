//! Tests of the pairs of the key check.
#![allow(missing_docs)]
use super::*;
use crate::units::OnRow;

const KEY: Key = [1; 32];
const LABEL: Digest = [2; 64];

fn blocks(purpose: u8, label: &Digest, from: u32, n: usize) -> Vec<[u8; 136]> {
    let mut out = vec![[0; 136]; n];
    hash::f(&KEY, purpose, from, label, &mut out);
    out
}
fn part(x: u64) -> Digest {
    h(b"part").part(&LABEL).part(&x.to_le_bytes()).public()
}
fn signs(x: &Sparse) -> Vec<i16> {
    (0..256).map(|i| x.back[255 - i]).collect()
}

fn terms_fill_their_places_evenly_and_leave_the_first(row: Row) {
    let (mut seen, mut sum, count, mut last) = ([0u32; 256], 0, row.terms(), 0);
    for b in blocks(CHECK, &LABEL, 0, 20_000) {
        let c = terms(&b, count).unwrap();
        assert_eq!(c.iter().filter(|&&x| x != 0).count(), count);
        (0..256).for_each(|i| seen[i] += u32::from(c[i] != 0));
        sum += c.iter().map(|&x| i32::from(x)).sum::<i32>();
        let mut other = b;
        other[(count - 1) / 8] ^= 1 << ((count - 1) % 8);
        last += u32::from(terms(&other, count).unwrap() != c);
    }
    // The deviation of a count is at most 60, and that of the sum of all signs at most 1,090.
    let mean = 20_000 * count as u32 / 255;
    assert!(seen[0] == 0 && seen[1..].iter().all(|&x| x.abs_diff(mean) < 300) && sum.abs() < 5500);
    assert_eq!(last, 20_000);
}

fn terms_read_from_byte_8_up_to_the_last_byte(row: Row) {
    let (mut b, at) = ([255; 136], 136 - row.terms());
    b[at..].fill(0);
    assert!(terms(&b, row.terms()).is_some());
    b[at] = 255;
    assert!(terms(&b, row.terms()).is_none());
    // Byte 7 holds signs alone, and byte 8 names the first place.
    let (mut b, count) = ([0; 136], row.terms());
    for n in 0..count {
        b[8 + n] = (255 - count + n) as u8;
    }
    let c = terms(&b, count).unwrap();
    assert!(c[..256 - count].iter().all(|&x| x == 0) && c[256 - count..].iter().all(|&x| x == 1));
}

fn places_are_met_evenly(_row: Row) {
    let (mut seen, mut set) = ([0u32; 256], [0u8; 40]);
    for b in blocks(CHECK, &LABEL, 0, 20_000) {
        read_set(&b, 0, &mut set);
        set.iter().for_each(|&x| seen[usize::from(x)] += 1);
    }
    // The mean is 3,125 and the deviation 51.
    assert!(seen.iter().all(|&x| x.abs_diff(3125) < 260));
}

fn sets_read_up_to_the_last_byte(row: Row) {
    // A byte 255 serves the last place of a row alone, and the first bytes meet no such place.
    let with = |first: usize| {
        let b: Vec<u8> = (0..408).map(|x| if x < first { 255 } else { 0 }).collect();
        read_sets(&row, &b.chunks(136).map(|x| x.try_into().unwrap()).collect::<Vec<_>>()).is_some()
    };
    assert!(with(408 - row.refined()) && !with(409 - row.refined()));
}

fn each_sample_is_the_first_try_that_passes_under_its_own_label(row: Row) {
    let tables = Tables::new();
    for first in [0, (1 << 20) - 64, 5 << 20, (1 << 33) + 64] {
        let (found, short) = batch(&row, &tables, &KEY, &LABEL, first, 64);
        let (label, mut late) = (part(first >> 20), 0);
        assert!(short == 0 && found.len() == 64);
        for (a, x) in found.iter().enumerate() {
            let s = (first % (1 << 20)) as u32 + a as u32;
            let tries = blocks(AGAIN, &label, 256 * s, 256);
            let r = tries.iter().position(|b| passing(&row, &tables, b).is_some()).unwrap();
            late += usize::from(r > 0);
            assert_eq!(signs(&x.c), terms(&tries[r], row.terms()).unwrap());
            assert!(
                x.auto == x.c.auto() && pick::flat(&row, &x.auto) && pick::low(&row, &x.c.spectrum(&tables))
            );
            assert!(Some(x.sets) == read_sets(&row, &blocks(CHECK, &label, 3 * s, 3)));
        }
        assert!(late > 20);
    }
}

fn both_filters_bind_and_a_sample_with_no_passing_try_is_counted(row: Row) {
    let tables = Tables::new();
    for (squares, peak) in [(0, u32::MAX), (u32::MAX, 0)] {
        let strict = Row { squares, peak, ..row.clone() };
        let (found, short) = batch(&strict, &tables, &KEY, &LABEL, 0, 2);
        assert!(found.is_empty() && short == 2);
    }
    // A try after number 200 counts: no earlier one meets a filter at its values.
    let tries = blocks(AGAIN, &part(0), 0, 256 * 40);
    let peak = |b| *Sparse::of_signs(&terms(b, row.terms()).unwrap()).spectrum(&tables).iter().max().unwrap();
    let best = |s: usize| (0..256).min_by_key(|&r| peak(&tries[256 * s + r])).unwrap();
    let s = (0..40).max_by_key(|&s| best(s)).unwrap();
    let exact = Row { squares: u32::MAX, peak: peak(&tries[256 * s + best(s)]), ..row.clone() };
    assert!(best(s) > 200 && batch(&exact, &tables, &KEY, &LABEL, s as u64, 1).1 == 0);
}

/// A try passes, and the bytes of the sets run out.
fn a_sample_whose_sets_run_out_is_not_kept(row: Row) {
    let (tables, sets) = (Tables::new(), blocks(CHECK, &part(0), 0, 3));
    assert!(sample(&row, &tables, &KEY, &part(0), 0, &sets).is_some());
    assert!(sample(&row, &tables, &KEY, &part(0), 0, &[[255; 136]; 3]).is_none());
}

fn a_batch_ends_at_a_multiple_of_its_size(_row: Row) {
    assert_eq!(
        [(0, 500), (0, 9), (60, 500), (60, 62), (64, 128)].map(|x| batch_len(x.0, x.1)),
        [64, 9, 4, 2, 64]
    );
}

pub const ALL: &[(&str, OnRow)] = &[
    (
        "terms_fill_their_places_evenly_and_leave_the_first",
        terms_fill_their_places_evenly_and_leave_the_first,
    ),
    ("terms_read_from_byte_8_up_to_the_last_byte", terms_read_from_byte_8_up_to_the_last_byte),
    ("places_are_met_evenly", places_are_met_evenly),
    ("sets_read_up_to_the_last_byte", sets_read_up_to_the_last_byte),
    (
        "each_sample_is_the_first_try_that_passes_under_its_own_label",
        each_sample_is_the_first_try_that_passes_under_its_own_label,
    ),
    (
        "both_filters_bind_and_a_sample_with_no_passing_try_is_counted",
        both_filters_bind_and_a_sample_with_no_passing_try_is_counted,
    ),
    ("a_sample_whose_sets_run_out_is_not_kept", a_sample_whose_sets_run_out_is_not_kept),
    ("a_batch_ends_at_a_multiple_of_its_size", a_batch_ends_at_a_multiple_of_its_size),
];
