//! Rests against the plain formula in exact fractions, the walk against single rests, and what the weights are for.
#[allow(dead_code)]
mod common;

use glaze_groups::class::Class;
use glaze_groups::copies::{Seeds, Source};
use glaze_groups::rests::{self, Fail, Job, Table};
use glaze_groups::sets;

/// Seeds that depend on the group alone, so that all members hold the same.
fn seeds(class: &Class, i: usize) -> Seeds {
    let seed = |set: u32| harness::seed::fixed("glaze-groups/seeds", set as u64);
    let shared = sets::holders(class.n(), class.h(), i).into_iter().map(seed).collect();
    Seeds { own: Box::new(seed(1 << i)), shared }
}

/// The copies in the rest of i for a set, with their weights, as the proof lists them.
fn terms(class: &Class, i: usize, set: u32) -> Vec<(u32, u32, i64)> {
    let (w, others) = (class.weights(set.count_ones() as usize).unwrap(), sets::all(class.n()) ^ 1 << i);
    let mut out = Vec::new();
    for z in 1..=class.m() {
        for more in sets::subsets(if z <= class.small() { others } else { others & !set }, z - 1) {
            let (g, j) = (more | 1 << i, (more & set).count_ones() as usize);
            out.extend(
                sets::windows(g, class.h())
                    .into_iter()
                    .filter(|x| x >> i & 1 == 1)
                    .map(|x| (g, x, w[z - 1][j])),
            );
        }
    }
    out
}

/// D times the rest from these terms, where shift is added to each copy whose set lies in inner.
fn plain(source: &Source, i: usize, held: &Seeds, set: u32, inner: u32, shift: i128) -> Vec<i64> {
    let class = source.class();
    let (mut sum, mut x) = (vec![0i128; 256 * class.polys()], vec![[0; 256]; class.polys()]);
    for (g, window, weight) in terms(class, i, set) {
        assert!(source.copy(i, held, g, window, &mut x));
        let moved = if g & !inner == 0 { 32 * shift } else { 0 };
        sum.iter_mut().zip(x.iter().flatten()).for_each(|(s, &v)| *s += weight as i128 * (v as i128 + moved));
    }
    let unit = (class.kappa_bar() as i128) << 29;
    sum.iter().map(|s| (s + unit / 2).div_euclid(unit) as i64).collect()
}

#[test]
fn a_rest_is_the_weighted_sum_of_its_copies() {
    for (row, i, counts) in [(148, 4, 49), (146, 0, 107), (141, 24, 844), (142, 7, 873), (143, 12, 892)] {
        let class = common::class(&[row], &[]);
        let (source, held) = (Source::new(&class, &[1; 64], &[2; 64]), seeds(&class, i));
        let table = Table::new(&source, i, &held).unwrap();
        let idle =
            (0..class.n()).filter(|&j| j != i).step_by(2).take(class.m() - 1).fold(0, |s, j| s | 1 << j);
        let (all, set) = (sets::all(class.n()), sets::all(class.n()) ^ idle);
        assert_eq!(terms(&class, i, set).len(), counts, "{row}");
        assert!(table.rest(set).unwrap().x.concat() == plain(&source, i, &held, set, 0, 0), "{row}");
        assert!(table.rest(all).unwrap().x.concat() == plain(&source, i, &held, all, 0, 0), "{row}");
        assert!(table.rest(set ^ 1 << i | idle & idle.wrapping_neg()).err() == Some(Fail::Form));
        assert!(table.rest(set | idle & idle.wrapping_neg()).err() == Some(Fail::Form));
        assert!(table.rest(set ^ set & set.wrapping_neg() ^ 1 << i | 1 << i | 1 << class.n()).is_err());
    }
}

/// A shift of all copies inside m parties moves the rest of each of the t among them that sign by the shift over t.
#[test]
fn a_shift_of_the_inner_copies_moves_a_rest_by_its_share() {
    for row in [148, 147] {
        let class = common::class(&[row], &[]);
        let (source, held, m) = (Source::new(&class, &[1; 64], &[2; 64]), seeds(&class, 0), class.m());
        for t in 1..=m {
            let inner = sets::all(m);
            let set = sets::all(t) | (sets::all(class.t() - t) << m);
            let (from, to) =
                (plain(&source, 0, &held, set, inner, 0), plain(&source, 0, &held, set, inner, 5));
            assert!(from.iter().zip(&to).all(|(a, b)| b - a == 5 * class.scale() / t as i64), "{row} {t}");
            // Control: with one more party counted as inner, the move is another one.
            let wider = plain(&source, 0, &held, set, sets::all(m + 1), 5);
            assert!(wider[0] - from[0] != 5 * class.scale() / t as i64);
        }
    }
}

#[test]
fn the_walk_gives_each_rest_once_at_each_depth() {
    let class = common::class(&[148], &[]);
    let (source, held) = (Source::new(&class, &[1; 64], &[2; 64]), seeds(&class, 3));
    let table = Table::new(&source, 3, &held).unwrap();
    for depth in 0..5 {
        let mut seen = Vec::new();
        for job in rests::jobs(&class, 3, depth) {
            let Job::From(first) = job else { panic!("a set") };
            let mut see = |idle: u32, rest: &glaze::key::Rest| {
                assert!(rest.x == table.rest(sets::all(10) ^ idle).unwrap().x);
                seen.push(idle);
            };
            table.visit(first, &mut see).unwrap();
        }
        seen.sort_by_key(|&s| sets::members(s));
        assert!(seen == sets::subsets(sets::all(10) ^ 1 << 3, 3) && rests::count(&class, 3) == 84);
    }
    for first in [0, 1 << 3, 1 << 10, 0b1_0111] {
        assert_eq!(table.check(Job::From(first)), Err(Fail::Form));
    }
}

/// The same where large sets have several windows, on the last pieces of the walk.
#[test]
fn the_walk_holds_on_windows() {
    for (row, i) in [(146, 18), (147, 11), (142, 20), (143, 2)] {
        let class = common::class(&[row], &[]);
        let (source, held) = (Source::new(&class, &[1; 64], &[2; 64]), seeds(&class, i));
        let (table, jobs, mut n) = (Table::new(&source, i, &held).unwrap(), rests::jobs(&class, i, 2), 0);
        let Job::From(first) = jobs[jobs.len() - 3] else { panic!("a set") };
        let mut see = |idle: u32, rest: &glaze::key::Rest| {
            assert!(n > 2 || rest.x == table.rest(sets::all(class.n()) ^ idle).unwrap().x);
            n += 1;
        };
        assert_eq!(table.visit(first, &mut see), Ok(class.m() as u64 - 2));
    }
}

#[test]
fn members_of_a_window_draw_one_copy_and_each_name_counts() {
    let class = common::class(&[142], &[]);
    let source = Source::new(&class, &[1; 64], &[2; 64]);
    let copy = |s: &Source, i: usize, held: &Seeds, z: u32, window: u32| {
        let mut x = vec![[0; 256]; 15];
        assert!(s.copy(i, held, z, window, &mut x));
        x
    };
    let (a, b) = (seeds(&class, 1), seeds(&class, 5));
    for (z, window) in [(0b10_0010, 0b10_0010), (0b10_0110, 0b10_0110), (0b111_1110, 0b110_0110)] {
        assert!(copy(&source, 1, &a, z, window) == copy(&source, 5, &b, z, window));
    }
    let base = copy(&source, 1, &a, 0b111_1110, 0b110_0110);
    assert!(
        base != copy(&source, 1, &a, 0b1_1110_0110, 0b110_0110)
            && base != copy(&source, 1, &a, 0b111_1110, 0b1_1110)
    );
    assert!(base != copy(&Source::new(&class, &[3; 64], &[2; 64]), 1, &a, 0b111_1110, 0b110_0110));
    assert!(base != copy(&Source::new(&class, &[1; 64], &[3; 64]), 1, &a, 0b111_1110, 0b110_0110));
    // The root of a pair reads each seed that both hold and no other, and that of one party its own seed alone.
    let root = |held: &Seeds, group: u32| {
        let mut out = [0; 64];
        source.root(1, held, group, &mut out);
        out
    };
    for (x, group) in sets::holders(25, 4, 1).into_iter().enumerate().step_by(41) {
        let mut other = seeds(&class, 1);
        other.shared[x][0] ^= 1;
        assert!((root(&other, 0b10_0010) != root(&a, 0b10_0010)) == (group >> 5 & 1 == 1));
        assert!(root(&other, 0b10) == root(&a, 0b10));
    }
    let sum = |i: usize, held: &Seeds, j: usize| {
        let mut x = vec![[0; 256]; 15];
        assert!(source.sum(i, held, j, &mut x));
        x
    };
    assert!(
        sum(1, &a, 5) == sum(5, &b, 1)
            && sum(1, &a, 5) != sum(1, &a, 6)
            && sum(1, &a, 1) == copy(&source, 1, &a, 2, 2)
    );
}

#[test]
fn a_part_is_the_rounded_copy_under_a_noise_of_variance_eight() {
    let class = common::class(&[141], &[]);
    let (source, held, mut x) =
        (Source::new(&class, &[1; 64], &[2; 64]), seeds(&class, 2), vec![[0; 256]; 15]);
    let part = source.part(2, &held, &[7; 64]).unwrap();
    assert!(source.copy(2, &held, 4, 4, &mut x) && *part != *source.part(2, &held, &[8; 64]).unwrap());
    let off: Vec<f64> =
        part.iter().flatten().zip(x.iter().flatten()).map(|(&a, &n)| a as f64 - n as f64 / 288.0).collect();
    let (mean, square) = (off.iter().sum::<f64>() / 3840.0, off.iter().map(|d| d * d).sum::<f64>() / 3840.0);
    assert!(mean.abs() < 0.2 && (square - 8.08).abs() < 0.8, "{mean} {square}");
}
