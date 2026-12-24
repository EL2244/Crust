//! Tests of the key check on one piece.
#![allow(missing_docs)]
use super::*;
use crate::fixed_set::piece;
use crate::params::Places;
use crate::test::shift;
use crate::test::units::{energy, long};
use crate::units::OnRow;
use mldsa::Q;

fn drawn(row: &Row, n: u8) -> Vec<SignedPoly> {
    piece::draw(row, &piece::shape(row), &[n; 32], &[row.number; 64], &[1, 0], 0).unwrap().0.to_vec()
}
/// The hits of the first n samples under the key of 32 bytes 1 and the label of 64 bytes 2.
fn hits(row: &Row, x: &[SignedPoly], n: u64) -> Vec<u64> {
    Sampled::new(row, x, &[1; 32], &[2; 64]).part(&Tables::new(), 0, n).hits.0.to_vec()
}

fn a_level_is_the_energy_of_the_test_rounded_up(row: Row) {
    {
        let x = drawn(&row, 0);
        let sampled = Sampled::new(&row, &x, &[1; 32], &[2; 64]);
        for s in samples::batch(&row, &Tables::new(), &[3; 32], &[4; 64], 0, 20).0 {
            let mut at = s.sets[..row.refined()].to_vec();
            at.chunks_mut(row.m).for_each(|r| r.sort());
            let c = core::array::from_fn(|i| [Q - 1, 0, 1][(s.c.back[255 - i] + 1) as usize]);
            let want = energy(&row, &shift(&c, &long(&x)).0, &Places { m: row.m, at });
            assert!(c[0] == 0 && want % (1 << 36) != 0);
            assert_eq!(sampled.level(&s), want.div_ceil(1 << 36) as u64);
        }
    }
}

fn a_sample_that_runs_out_counts_at_each_level(row: Row) {
    let x = drawn(&row, 0);
    assert_eq!(hits(&row, &x, 200).last(), Some(&0));
    let mut hits = vec![0; row.counts.len()];
    Sampled::new(&row, &x, &[1; 32], &[2; 64]).take(&[], 2, &mut hits);
    assert!(hits.iter().all(|&x| x == 2));
}

fn levels_counts_norms_and_bounds_refuse_one_past_their_edge(mut row: Row) {
    let (tables, l1) = (Tables::new(), row.l1());
    (row.lv, row.dl, row.counts, row.a1, row.a2) = (0, 1 << 10, vec![0; 40], 1500, 3000);
    let mut x = drawn(&row, 0);
    let sampled = Sampled::new(&row, &x, &[1; 32], &[2; 64]);
    let mut hits = vec![0; row.counts.len()];
    sampled.raise(row.lv + 2 * row.dl, &mut hits);
    sampled.raise(row.lv + 2 * row.dl + 1, &mut hits);
    assert_eq!(hits[..4], [2, 2, 1, 0]);
    // The last coefficient of each part is read too.
    for l in [l1 - 1, x.len() - 1] {
        let old = core::mem::replace(&mut x[l][255], 1 << 20);
        row.nr = 1 << 40;
        assert!(!norms(&row, &x));
        x[l][255] = old;
        assert!(norms(&row, &x));
    }
    let tallies = [sampled.part(&tables, 0, 100), sampled.part(&tables, 100, 333)];
    let mut whole = [sampled.part(&tables, 0, 333)];
    row.counts = whole[0].hits.0.to_vec();
    assert!(row.counts[0] > 0 && passes(&row, &whole) && passes(&row, &tallies));
    for z in 0..row.counts.len() {
        whole[0].hits.0[z] += 1;
        assert!(!passes(&row, &whole));
        whole[0].hits.0[z] -= 1;
    }
    row.counts[0] -= 1;
    assert!(!passes(&row, &whole) && !passes(&row, &tallies));
    let sum =
        u128::from(row.a1 * row.x2) * squares(&x[..l1]) + u128::from(row.a2 * row.x1) * squares(&x[l1..]);
    row.nr = sum.div_ceil(u128::from(row.x1 * row.x2)) as u64;
    assert!(norms(&row, &x));
    row.nr -= 1;
    assert!(!norms(&row, &x));
    row.nr *= 2;
    for (l, nb) in [(0, row.nb1), (l1, row.nb2)] {
        for (value, fits) in
            [((1 << nb) - 1, true), (1 << nb, false), (-(1 << nb), true), (-(1 << nb) - 1, false)]
        {
            x[l][7] = value;
            assert_eq!(norms(&row, &x), fits);
        }
        x[l][7] = 0;
    }
}

fn parts_cross_the_edge_of_a_label_and_of_a_batch(mut row: Row) {
    (row.lv, row.dl, row.counts, row.nc) = (0, row.lv / 16, vec![0; 40], 1 << 30);
    let (tables, from) = (Tables::new(), (1 << 20) - 70);
    let sampled = Sampled::new(&row, &drawn(&row, 0), &[1; 32], &[2; 64]);
    let whole = sampled.part(&tables, from, from + 150).hits.0.to_vec();
    let one = |s: u64| sampled.part(&tables, s, s + 1).hits.0.to_vec();
    let sum =
        (from..from + 150).map(one).fold(vec![0; 40], |a, b| a.iter().zip(b).map(|(x, y)| x + y).collect());
    assert!(whole == sum && whole[0] == 150 && whole[39] < 150);
}

pub const ALL: &[(&str, OnRow)] = &[
    ("a_level_is_the_energy_of_the_test_rounded_up", a_level_is_the_energy_of_the_test_rounded_up),
    ("a_sample_that_runs_out_counts_at_each_level", a_sample_that_runs_out_counts_at_each_level),
    (
        "levels_counts_norms_and_bounds_refuse_one_past_their_edge",
        levels_counts_norms_and_bounds_refuse_one_past_their_edge,
    ),
    ("parts_cross_the_edge_of_a_label_and_of_a_batch", parts_cross_the_edge_of_a_label_and_of_a_batch),
];
