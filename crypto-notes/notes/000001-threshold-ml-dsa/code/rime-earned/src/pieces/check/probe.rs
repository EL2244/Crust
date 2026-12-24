//! Tests of each bound of the check at its edge.
#![allow(missing_docs)]
use super::*;
use crate::test::shift;
use mldsa::Q;

/// The hits of the first samples, by set and level, in four bytes each, with lv lowered to 2 lv // 3.
pub(crate) fn hits(row: &Row, gid: &Digest, i: Party, shares: &Shares, count: u64) -> Vec<u8> {
    let s = Sampled::new(&Row { lv: 2 * row.lv / 3, ..row.clone() }, gid, i, shares);
    let tally = [s.part(&Tables::new(), 0, count)];
    (0..row.counts.len() * s.rests).flat_map(|p| (total(&tally, p) as u32).to_le_bytes()).collect()
}

/// The end of a run whose first sum of hits is raised above the number of samples.
pub fn fails(search: crate::pieces::Search) -> Option<crate::Abort> {
    let mut tally = search.part(0, search.samples());
    tally.hits.0[0] += search.samples() + 1000;
    search.finish(vec![tally]).err()
}

const KEY: Key = [1; 32];
const LABEL: Digest = [2; 64];
/// Two blocks and a part of a third.
const RESTS: usize = 2 * LANES + 3;

/// A vector of the variances of a rest, times den, with a fraction.
fn rest(row: &Row, n: u64) -> Vec<Long> {
    let shape = gauss::Shape::new((row.x1, 1), (row.x2, 1), row.l1(), row.k2());
    let mut key = [0; 32];
    key[..8].copy_from_slice(&n.to_le_bytes());
    let (x, good) =
        rime::parts::gaussian(if row.l1() == 5 { 65 } else { 87 }, &shape, &key, 7, &[row.number; 64]);
    let den = row.den() as i64;
    assert!(good);
    let lift = |v: i32| i64::from(v) * den + (i64::from(v) * 7919).rem_euclid(den) - den / 2;
    [x.one(), x.two()].concat().iter().map(|p| p.map(lift)).collect()
}
fn sampled(row: &Row, rests: &[Vec<Long>]) -> Sampled {
    let mut s = Sampled::empty(row, &KEY, &LABEL, rests.len());
    rests.iter().enumerate().for_each(|(a, x)| s.put(a, x));
    s
}
fn rests(row: &Row) -> Vec<Vec<Long>> {
    (0..RESTS as u64).map(|n| rest(row, n)).collect()
}
/// Row 5 or, for ML-DSA-87's format, row 12 with the check of row 10.
fn checked(number: u8) -> Row {
    let mut row = Row::find(number).unwrap();
    if row.nc == 0 {
        let other = Row::find(10).unwrap();
        (row.a1, row.a2, row.nr, row.lv, row.dl) = (other.a1, other.a2, other.nr, other.lv, other.dl);
        (row.nc, row.counts, row.nb1, row.nb2) = (other.nc, other.counts, 15, 14);
    }
    row
}
/// A row whose line 2 takes all drawn rests, and whose levels lie about the mean.
fn wide(number: u8) -> Row {
    let mut row = checked(number);
    (row.nr, row.lv) = (2 * row.nr, row.lv * 9 / 10);
    row
}
fn room(row: &Row) -> Vec<u64> {
    vec![0; row.counts.len() * LANES * RESTS.div_ceil(LANES)]
}

/// The tables of a check, and some of their entries as bytes in memory.
pub struct Held(#[allow(dead_code)] Sampled);
pub fn held() -> (Held, Vec<Vec<u8>>) {
    let row = checked(5);
    let s = sampled(&row, &rests(&row));
    let two = [0, 300, 2000].map(|a| s.two.0[a].0.iter().flat_map(|x| x.to_ne_bytes()).collect());
    let gram = [0, 200].map(|a| s.gram.0[a].iter().flat_map(|x| x.to_ne_bytes()).collect());
    (Held(s), two.into_iter().chain(gram).collect())
}
/// E by its definition, place by place.
fn energy(row: &Row, w: &[Long], sets: &[u8]) -> u128 {
    let square = |l: usize, j: usize| u128::from(w[l][j].unsigned_abs()).pow(2);
    let b = |r: usize, j: usize| match r {
        0 => row.bw,
        _ if sets[row.m * (r - 1)..row.m * r].contains(&(j as u8)) => row.bb,
        _ => row.ba,
    };
    let one: u128 = (0..256 * row.l1()).map(|p| square(p / 256, p % 256)).sum();
    let term = |p: usize| u128::from(b(p / 256, p % 256)) * square(row.l1() + p / 256, p % 256);
    u128::from(row.b1) * one + (0..row.places()).map(term).sum::<u128>()
}

/// Each lane counts the energy on c' with the weights of row 0, of the set and of the other places.
fn each_lane_counts_the_energy_of_the_test() {
    let tables = Tables::new();
    for number in [5, 12, 203, 204] {
        let mut row = checked(number);
        let x = rests(&row);
        row.counts = vec![0; 3];
        let mut s = sampled(&row, &x);
        let (found, short) = samples::batch(&row, &tables, &KEY, &LABEL, 0, 4);
        assert!(short == 0 && found.len() == 4);
        for (n, y) in found.iter().enumerate() {
            let c: [u32; 256] = core::array::from_fn(|i| (y.c.back[255 - i] as i32 + Q as i32) as u32 % Q);
            assert!(c[0] == 0 && y.c.len == row.terms());
            for a in 0..RESTS {
                let long: Vec<Long> = rounded(&row, &x[a]).0.iter().map(|p| p.map(i64::from)).collect();
                let want = energy(&row, &shift(&c, &long).0, &y.sets);
                (s.row.lv, s.row.dl) = (want.div_ceil(1 << 36) as u64 - 2, 1);
                let mut hits = room(&row);
                s.batch(&tables, n as u64, 1, &mut hits);
                assert_eq!(hits[3 * a..3 * a + 3], [1, 1, 0]);
            }
        }
    }
}

fn a_sample_that_runs_out_counts_at_each_level() {
    let (tables, mut row) = (Tables::new(), checked(5));
    row.lv = 1 << 40;
    let (s, mut hits) = (sampled(&row, &rests(&row)), room(&row));
    s.batch(&tables, 0, 64, &mut hits);
    assert!(hits.iter().all(|&x| x == 0));
    s.take(&[], 3, &mut hits);
    assert!(hits[..row.counts.len() * RESTS].iter().all(|&x| x == 3));
}

fn a_level_rounds_up() {
    let row = checked(5);
    let (s, mut hits) = (Sampled::empty(&row, &KEY, &LABEL, 1), vec![0; row.counts.len()]);
    let edge = i128::from(row.lv + 2 * row.dl) << 36;
    s.raise(edge, &mut hits);
    assert_eq!(hits[..4], [1, 1, 0, 0]);
    s.raise(edge + 1, &mut hits);
    assert_eq!(hits[..4], [2, 2, 1, 0]);
    s.raise(i128::from(row.lv) << 36, &mut hits);
    assert_eq!(hits[..4], [2, 2, 1, 0]);
}

fn parts_add_up_and_one_hit_too_many_in_any_lane_fails() {
    let (tables, mut row) = (Tables::new(), wide(5));
    row.nc = 333;
    let mut s = sampled(&row, &rests(&row));
    let (mut whole, levels) = ([s.part(&tables, 0, 333)], row.counts.len());
    let parts = [s.part(&tables, 0, 100), s.part(&tables, 100, 100), s.part(&tables, 100, 333)];
    assert!(s.tiled(&whole) && s.tiled(&parts) && !s.tiled(&parts[..2]));
    let back = Tally { label: LABEL, from: 100, to: 50, hits: Wiped::new(room(&row)) };
    assert!(!s.tiled(&[s.part(&tables, 0, 100), back, s.part(&tables, 50, 333)]));
    assert!((0..whole[0].hits.0.len()).all(|p| total(&parts, p) == whole[0].hits.0[p]));
    for z in 0..levels {
        s.row.counts[z] = (0..RESTS).map(|a| whole[0].hits.0[levels * a + z]).max().unwrap();
    }
    assert!(s.row.counts[0] > 0 && s.passes(&whole) && s.passes(&parts));
    for p in 0..whole[0].hits.0.len() {
        let (old, bound) = (whole[0].hits.0[p], s.row.counts[p % levels]);
        whole[0].hits.0[p] = bound;
        assert!(s.passes(&whole));
        whole[0].hits.0[p] = bound + 1;
        assert_eq!(s.passes(&whole), p >= levels * RESTS);
        whole[0].hits.0[p] = old;
    }
    // Two counts over their bounds do not cancel.
    (0..2).for_each(|z| whole[0].hits.0[z] = s.row.counts[z] + 1);
    assert!(!s.passes(&whole));
}

fn a_rest_that_fails_line_2_fails_the_check_in_any_lane() {
    let (tables, mut row) = (Tables::new(), wide(5));
    row.counts.fill(1 << 40);
    let verdict = |x: &[Vec<Long>]| {
        let s = sampled(&row, x);
        s.passes(&[s.part(&tables, 0, 3)])
    };
    let mut x = rests(&row);
    assert!(verdict(&x));
    for a in 0..RESTS {
        let old = x[a][10][255];
        x[a][10][255] = (row.den() << row.nb2) as i64;
        assert!(!verdict(&x));
        x[a][10][255] = old;
    }
}

fn ranges_refuse_one_past_their_edges() {
    for number in [5, 12, 203] {
        let row = wide(number);
        let (den, l1, mut x) = (row.den() as i64, row.l1(), vec![[0; 256]; row.both()]);
        for (l, nb) in [(0, row.nb1), (l1 - 1, row.nb1), (l1, row.nb2), (row.both() - 1, row.nb2)] {
            let (top, low) = ((den << nb) - den / 2, -(den << nb) - den / 2);
            for (value, fits) in
                [(top - 1, true), (top, false), (low, true), (low - 1, false), (den << 28, false)]
            {
                x[l][7] = value;
                assert_eq!(refused(&row, &x, &rounded(&row, &x).0) == 0, fits);
            }
            x[l][7] = 0;
        }
    }
}

fn the_test_of_norms_reads_the_exact_rest_and_the_lower_variances() {
    let mut row = checked(5);
    let (x, den) = (rest(&row, 0), u128::from(row.den()));
    let size = |p: &[Long]| p.iter().flatten().map(|&v| u128::from(v.unsigned_abs()).pow(2)).sum::<u128>();
    let passes = |row: &Row, x: &[Long]| refused(row, x, &rounded(row, x).0) == 0;
    for (r1, r2) in [(row.x1, row.x2), (row.x1 >> 20, row.x2 >> 20)] {
        (row.x1, row.x2) = (r1, r2);
        let sum =
            u128::from(row.a1 * (r2 - 1)) * size(&x[..5]) + u128::from(row.a2 * (r1 - 1)) * size(&x[5..]);
        row.nr = sum.div_ceil(u128::from((r1 - 1) * (r2 - 1)) * den * den) as u64;
        assert!(passes(&row, &x));
        row.nr -= 1;
        assert!(!passes(&row, &x));
    }
    // One coefficient of den meets the bound with equality, and a fraction that rounds to zero passes it.
    (row.x1, row.x2, row.a1, row.a2, row.nr) = (2, 2, 1, 1, 1);
    for l in [0, 5] {
        let mut y = vec![[0; 256]; 11];
        y[l][0] = row.den() as i64;
        assert!(passes(&row, &y));
        y[l][1] = 1;
        assert!(!passes(&row, &y));
    }
}

fn all_sets_of_the_party_are_read_under_its_own_key_and_label() {
    for number in [5, 203, 204] {
        let mut row = wide(number);
        row.lv = 3 * row.lv / 4;
        let (sets, levels, tables) = (family::quorums(&row, 2), row.counts.len(), Tables::new());
        let shares = crate::pieces::probe::shares(&row, 2).0;
        let s = Sampled::new(&row, &[3; 64], 2, &shares);
        let want = (0..1u64 << row.n).filter(|s| s & 2 != 0 && s.count_ones() as usize == row.t);
        assert!(want.clone().count() == sets.len() && want.clone().all(|s| sets.contains(&s)));
        assert!(s.rests == sets.len() && *s.key.0 == *shares.own());
        assert!(s.label == h(b"check").part(&[3; 64]).part(&[2, 0]).public());
        let a = sets.len() - 1;
        let mut one = Sampled::empty(&row, shares.own(), &s.label, 1);
        one.put(0, &shares.sums(&row, sets[a]).0.rest.0);
        let all = s.part(&tables, 0, 70);
        assert!(all.hits.0[levels * a] > 0);
        assert_eq!(all.hits.0[levels * a..levels * (a + 1)], one.part(&tables, 0, 70).hits.0[..levels]);
    }
}

pub const ALL: &[(&str, fn())] = &[
    ("each_lane_counts_the_energy_of_the_test", each_lane_counts_the_energy_of_the_test),
    ("a_sample_that_runs_out_counts_at_each_level", a_sample_that_runs_out_counts_at_each_level),
    ("a_level_rounds_up", a_level_rounds_up),
    (
        "parts_add_up_and_one_hit_too_many_in_any_lane_fails",
        parts_add_up_and_one_hit_too_many_in_any_lane_fails,
    ),
    (
        "a_rest_that_fails_line_2_fails_the_check_in_any_lane",
        a_rest_that_fails_line_2_fails_the_check_in_any_lane,
    ),
    ("ranges_refuse_one_past_their_edges", ranges_refuse_one_past_their_edges),
    (
        "the_test_of_norms_reads_the_exact_rest_and_the_lower_variances",
        the_test_of_norms_reads_the_exact_rest_and_the_lower_variances,
    ),
    (
        "all_sets_of_the_party_are_read_under_its_own_key_and_label",
        all_sets_of_the_party_are_read_under_its_own_key_and_label,
    ),
];
