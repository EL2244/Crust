//! Tests of fit values, the list of moves, candidates, scores and the pick.
#![allow(missing_docs)]
use super::*;
use crate::units::{Keyed, OnRow, below, fit_values, numbered, places, values};

fn split(a: &[u32]) -> (Vec<u8>, Vec<i32>) {
    (
        a.iter().map(|x| ((x + CELL / 2 - 1) / CELL % 16) as u8).collect(),
        a.iter().map(|&x| centred(x)).collect(),
    )
}
fn points(row: &Row, tag: u8) -> Vec<u32> {
    below(&[tag], row.places(), |_| 65536).iter().map(|&x| u32::from(x) * 127).collect()
}

fn a_fit_value_has_the_constant_term_1_and_its_rest_passes(row: Row) {
    let (tables, mut seen, tau) = (Tables::new(), [0; 3], row.terms() + 1);
    assert!(tau == row.set.params().tau && row.tilde() == row.set.params().hash);
    for x in numbered(&row).take(256) {
        let c = ball(&x, tau).unwrap();
        assert_eq!((c, true), mldsa::sample::try_challenge(row.set, &x));
        seen[if c[0] > 1 { 2 } else { c[0] as usize }] += 1;
        assert_eq!(short(&x, tau).is_some(), c[0] == 1);
    }
    assert!(seen.iter().all(|&n| n > 10));
    for value in fit_values(&row).take(3) {
        let (c, f) = (ball(&value, tau).unwrap(), fit(&row, &tables, &value).unwrap());
        assert!(f.c[0] == 0 && f.c[1..] == c[1..] && f.spec == Sparse::of(&f.c).spectrum(&tables));
        // Each filter takes a value at its bound, and refuses it one below.
        let auto = Sparse::of(&f.c).auto();
        let squares = auto[1..].iter().map(|x| (x * x) as u32).sum::<u32>();
        let peak = *f.spec.iter().max().unwrap();
        assert!(squares <= row.squares && peak <= row.peak && auto[0] == row.terms() as i32);
        let fits = |squares, peak| fit(&Row { squares, peak, ..row.clone() }, &tables, &value).is_some();
        assert!(fits(squares, peak) && !fits(squares - 1, peak) && !fits(squares, peak - 1));
    }
}

fn the_filters_read_their_first_and_last_entries(row: Row) {
    let root = row.squares.isqrt() as i32;
    for (at, read) in [(0, false), (1, true), (127, true)] {
        let (mut auto, mut spec) = ([0; ROOTS], [0; ROOTS]);
        (auto[at], spec[at]) = (-root - 1, row.peak + 1);
        assert!(flat(&row, &auto) != read && !low(&row, &spec));
        (auto[at], spec[at]) = (root, row.peak);
        assert!(flat(&row, &auto) && low(&row, &spec));
    }
}

/// The spectrum bounds the true one from above, by little.
fn the_spectrum_holds_at_the_number_of_terms(row: Row) {
    let tables = Tables::new();
    for value in numbered(&row).filter(|x| short(x, row.terms() + 1).is_some()).take(8) {
        let c = short(&value, row.terms() + 1).unwrap();
        let spec = Sparse::of(&c).spectrum(&tables);
        for t in 0..ROOTS {
            let angle = |i: usize| core::f64::consts::PI * (i * (2 * t + 1)) as f64 / 256.0;
            let sum = |f: fn(f64) -> f64| {
                (0..256).map(|i| f64::from(mldsa::ring::centre(c[i])) * f(angle(i))).sum::<f64>()
            };
            let want = 256.0 * (sum(f64::cos).powi(2) + sum(f64::sin).powi(2));
            assert!(f64::from(spec[t]) >= want && f64::from(spec[t]) < want + 1.2);
        }
    }
}

fn moves_follow_their_cost_and_then_their_lists(row: Row) {
    let mut want: Vec<Vec<u32>> = (0..1u32 << 16)
        .filter(|x| x.count_ones() <= 5)
        .map(|x| (0..16).filter(|r| x >> r & 1 == 1).collect())
        .collect();
    want.sort_by_key(|s| (s.iter().sum::<u32>() + 3 * s.len() as u32, s.clone()));
    let want: Vec<u16> = want.iter().map(|s| s.iter().map(|r| 1 << r).sum()).collect();
    assert!(want.len() == 6885 && moves(6885) == want && moves(row.listed) == want[..row.listed]);
    assert_eq!(moves(8), [0, 1, 2, 4, 8, 3, 16, 5]);
}

fn tri_follows_the_normal_tail_and_stays_in_range(_row: Row) {
    let (sigma, edge) = (30_000.0f64, CELL as i32 / 2);
    let w = Width::new((6.0 * sigma * sigma) as u64);
    for (d, tail) in [(0.0, 0.5), (0.5, 0.3085), (1.0, 0.1587), (2.0, 0.0228), (-1.0, 0.8413), (-3.0, 0.9987)]
    {
        let got = f64::from(w.tri(edge - (d * sigma) as i32)) / 131_072.0;
        assert!(
            (got - tail).abs() < 0.02 && w.tri(edge - (d * sigma) as i32) == w.tri((d * sigma) as i32 - edge)
        );
    }
    assert!(w.tri(0) == 0 && w.tri(i32::MAX) <= 1 << 17 && w.tri(i32::MIN) > 131_000);
    assert_eq!([0, 1, CELL / 2, CELL / 2 + 1, CELL].map(centred), [0, 1, edge, 1 - edge, 0]);
}

fn near_places_lie_in_the_set_and_the_lower_one_wins_a_tie(row: Row) {
    let (set, last) = (places(&row, 0), row.refined() - 1);
    let mut x = vec![261_000; row.places()];
    (0..row.refined()).for_each(|i| x[set.place(i)] = if i % 2 == 0 { 10 } else { -9 });
    assert_eq!(near(&x, &set).to_vec(), (0..16).map(|i| set.place(i)).collect::<Vec<_>>());
    (x[set.place(100)], x[set.place(40)], x[set.place(last)]) = (-11, 11, -10);
    assert_eq!(near(&x, &set)[..4], [100, 40, last, 0].map(|i| set.place(i)));
}

fn a_move_crosses_the_nearer_edge_mod_16(_row: Row) {
    let (mut w1, mut x, near) = ([1; 17], [1; 17], core::array::from_fn(|i| i));
    w1[..4].copy_from_slice(&[15, 0, 7, 7]);
    x[..4].copy_from_slice(&[1, 0, -5, 5]);
    assert_eq!(moved(&w1, &x, &near, 0), w1);
    assert_eq!(moved(&w1, &x, &near, 0x800b), [0, 15, 7, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1]);
}

fn ranks_break_ties_by_number_and_the_residue_reads_all_bytes(_row: Row) {
    let scores = [5, 3, 5, 1, 3];
    assert_eq!([0, 1, 2, 3, 4].map(|u| ranked(&scores, u)), [3, 1, 4, 0, 2]);
    let mut b = [0; 64];
    (b[0], b[63]) = (2, 1);
    // 256^63 is 1 mod 5 and mod 7.
    assert_eq!([1, 4, 5, 7].map(|k| residue(&b, k)), [0, 2, 3, 3]);
}

/// One unknown pad of top bits moves the high bits by itself mod 16, whatever sums and offsets the others chose.
fn the_top_bits_of_one_party_shift_the_high_bits_on_all_rows(row: Row) {
    {
        let (set, count, o, all) = (places(&row, 3), row.refined(), points(&row, 2), row.places());
        let base = below(b"1", all, |p| 16 * row.steps(p));
        let top: Vec<u8> = below(b"3", all, |_| 16).iter().map(|&x| x as u8).collect();
        let (sum, fine) = (below(b"4", count, |_| row.fine), below(b"5", count, |_| 13 * row.fine));
        let at = |top: &[u8]| split(&point(&row, &base, top, &sum, &fine, &set, &o));
        let (with, without) = (at(&top), at(&vec![0; all]));
        assert!((0..all).all(|p| (with.0[p] + top[p]) % 16 == without.0[p]) && with.1 == without.1);
        // Refinements move the set alone.
        let other = point(
            &row,
            &base,
            &top,
            &fine.iter().map(|x| x % row.fine as u16).collect::<Vec<_>>(),
            &fine,
            &set,
            &o,
        );
        let plain = |p: usize| {
            (CELL / row.steps(p)
                * ((u32::from(base[p]) + row.steps(p) * (16 - u32::from(top[p]))) % (16 * row.steps(p)))
                + o[p])
                % (Q - 1)
        };
        assert!((0..all).all(|p| other[p] == plain(p)));
        let (mut want, half): (Vec<i64>, i64) =
            ((0..all).map(|p| plain(p).into()).collect(), (row.fine / 2).into());
        for i in 0..count {
            let r = (i64::from(sum[i]) - i64::from(fine[i]) + half).rem_euclid(row.fine.into()) - half;
            want[set.place(i)] =
                (want[set.place(i)] + r * i64::from(row.fine_step())).rem_euclid((Q - 1).into());
        }
        let moved = point(&row, &base, &top, &sum, &fine, &set, &o);
        assert!((0..all).all(|p| i64::from(moved[p]) == want[p]));
    }
}

fn the_pick_is_a_fit_candidate_among_the_best_and_follows_its_label(g: &mut Group, _stored: &[u8]) {
    (g.row.ng, g.row.nk, g.low) = (5, 4, values(g.row.k2(), 7, 8191));
    let (set, a, mu, len) = (places(&g.row, 1), points(&g.row, 9), [3; 64], g.row.tilde());
    let (w1, x) = split(&a);
    let near = near(&x, &set);
    let found = candidates(g, &mu, &w1, &x, &near);
    let scores: Vec<u32> = found.iter().map(|c| score(&g.low, &widths(&g.row, &set), &x, &near, c)).collect();
    let fits = |n| fit(&g.row, &g.tables, &value(&mu, &moved(&w1, &x, &near, n), len)).is_some();
    assert!(found.iter().map(|c| c.n).eq(moves(g.row.listed).into_iter().filter(|&n| fits(n)).take(5)));
    for u in 0..8u8 {
        let mut label = [0; 64];
        label[0] = u;
        let p = pick(g, &mu, &label, &a, &set).unwrap();
        assert_eq!(p.ctilde, found[ranked(&scores, usize::from(u % 4))].ctilde);
        assert_eq!(p.ctilde, mldsa::hash::commitment_hash(g.row.set, &mu, &p.w1)[..len]);
        assert_eq!(Some(p.fit.c), short(&p.ctilde, g.row.terms() + 1));
    }
    let labels = [
        label(&[0; 64], &[0; 96], 0),
        label(&[1; 64], &[0; 96], 0),
        label(&[0; 64], &[1; 96], 0),
        label(&[0; 64], &[0; 96], 1),
    ];
    assert!((1..4).all(|i| labels[i] != labels[0]));
}

fn too_few_fit_candidates_give_no_pick_and_the_list_ends_at_its_length(g: &mut Group, _stored: &[u8]) {
    let (set, a, mu) = (places(&g.row, 1), points(&g.row, 9), [3; 64]);
    let (w1, x) = split(&a);
    assert_eq!(g.moves.len(), g.row.listed);
    g.row.ng = g.row.listed;
    let found = candidates(g, &mu, &w1, &x, &near(&x, &set));
    for (ng, some) in [(found.len(), true), (found.len() + 1, false)] {
        g.row.ng = ng;
        assert_eq!(pick(g, &mu, &[0; 64], &a, &set).is_some(), some);
    }
    // The last entry of the list is tried, and no entry past it.
    let last = g.moves.iter().position(|&n| n == found.last().unwrap().n).unwrap();
    g.row.ng = found.len();
    for (len, some) in [(last + 1, true), (last, false)] {
        g.moves.truncate(len);
        assert_eq!(pick(g, &mu, &[0; 64], &a, &set).is_some(), some);
    }
}

/// The score is the mean number of hints in a model with a triangular noise, at three widths.
fn the_score_reads_the_three_widths_the_moves_and_the_low_part(g: &mut Group, _stored: &[u8]) {
    let (set, row, zero, count) = (places(&g.row, 0), &g.row, vec![[0; 256]; g.row.k2()], g.row.places());
    let (all, near, edge) = (widths(row, &set), core::array::from_fn(|i| set.place(i)), CELL as i32 / 2);
    let fitted = fit(row, &g.tables, &fit_values(row).next().unwrap()).unwrap();
    let c = |n| Candidate { n, ctilde: Vec::new(), fit: fitted.clone() };
    let free = (256..count).rev().find(|p| (0..set.at.len()).all(|i| set.place(i) != *p)).unwrap();
    for (p, b) in [(255, row.bw), (free, row.ba), (set.place(row.refined() - 1), row.bb)] {
        let mut x = vec![0; count];
        x[p] = edge - 9000;
        let want = Width::new(6 * ((row.t as u64) << 40) / b).tri(x[p]);
        assert!(want > 0 && score(&zero, &all, &x, &near, &c(0)) == want);
    }
    for (sign, rank) in [(1, 1), (-1, 15)] {
        let mut x = vec![0; count];
        x[near[rank]] = sign * (edge - 9000);
        assert_eq!(score(&zero, &all, &x, &near, &c(1 << rank)), all[near[rank]].tri(edge + 9000));
    }
    let (mut low, mut x) = (zero.clone(), vec![0; count]);
    let at = count - 256 + (1..256).find(|&i| fitted.c[i] == 1).unwrap();
    (low[row.scored()][0], x[at]) = (4000, edge - 9000);
    assert_eq!(score(&low, &all, &x, &near, &c(0)), all[at].tri(edge - 5000));
}

pub const ALL: &[(&str, OnRow)] = &[
    (
        "a_fit_value_has_the_constant_term_1_and_its_rest_passes",
        a_fit_value_has_the_constant_term_1_and_its_rest_passes,
    ),
    ("the_filters_read_their_first_and_last_entries", the_filters_read_their_first_and_last_entries),
    ("the_spectrum_holds_at_the_number_of_terms", the_spectrum_holds_at_the_number_of_terms),
    ("moves_follow_their_cost_and_then_their_lists", moves_follow_their_cost_and_then_their_lists),
    ("tri_follows_the_normal_tail_and_stays_in_range", tri_follows_the_normal_tail_and_stays_in_range),
    (
        "near_places_lie_in_the_set_and_the_lower_one_wins_a_tie",
        near_places_lie_in_the_set_and_the_lower_one_wins_a_tie,
    ),
    ("a_move_crosses_the_nearer_edge_mod_16", a_move_crosses_the_nearer_edge_mod_16),
    (
        "ranks_break_ties_by_number_and_the_residue_reads_all_bytes",
        ranks_break_ties_by_number_and_the_residue_reads_all_bytes,
    ),
    (
        "the_top_bits_of_one_party_shift_the_high_bits_on_all_rows",
        the_top_bits_of_one_party_shift_the_high_bits_on_all_rows,
    ),
];

pub const KEYED: &[(&str, Keyed)] = &[
    (
        "the_pick_is_a_fit_candidate_among_the_best_and_follows_its_label",
        the_pick_is_a_fit_candidate_among_the_best_and_follows_its_label,
    ),
    (
        "too_few_fit_candidates_give_no_pick_and_the_list_ends_at_its_length",
        too_few_fit_candidates_give_no_pick_and_the_list_ends_at_its_length,
    ),
    (
        "the_score_reads_the_three_widths_the_moves_and_the_low_part",
        the_score_reads_the_three_widths_the_moves_and_the_low_part,
    ),
];
