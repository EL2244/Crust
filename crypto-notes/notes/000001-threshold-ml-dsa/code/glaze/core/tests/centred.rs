//! The public programs of a centred row at their edges, and the whole test of a file. The other vectors of
//! specs/glaze-centred.md run in tests/vectors.rs.
#[allow(dead_code)]
mod lines;
use glaze::centred::{self, FILE_BYTES, File};
use glaze::check::{self, Steps};
use glaze::draw::Draw;
use glaze::key::{self, KeyCheck, Rest};
use glaze::list::{self, List};
use glaze::params::{self, Format, Row};
use glaze::steer::{self, Table};
use lines::*;

/// An entry of 2^21 in size fails at once, the largest entry below it fails with no overflow, and so does any word.
#[test]
fn long_rests_fail_the_upper_check() {
    let row = list::row(12).unwrap();
    let d = params::derive(&row);
    for v in [(1 << 21) - 1, 1 << 21, i64::MAX, 1 - (1 << 21), -(1 << 21), i64::MIN] {
        for scale in [1, 2520] {
            let rest = Rest { x: vec![[v; 256]; 11], scale };
            let mut steps = Steps { upper: [0; 3], target: [0; 128] };
            assert_eq!(check::run(&d, &rest, &mut steps).map(|_| ()), Err(KeyCheck::Upper), "{v}");
            assert_eq!(steps.upper[0] == 0, v.unsigned_abs() >= 1 << 21, "{v}");
        }
    }
    for (polys, scale) in [(11, 2521), (11, 0), (10, 1), (12, 1)] {
        let (rest, mut steps) =
            (Rest { x: vec![[0; 256]; polys], scale }, Steps { upper: [0; 3], target: [0; 128] });
        assert_eq!(check::run(&d, &rest, &mut steps).map(|_| ()), Err(KeyCheck::Length));
    }
}

/// With v0 = 0 all 512 offsets of one b tie, and the first one is kept.
#[test]
fn the_first_offset_wins_a_tie() {
    let row = list::row(17).unwrap();
    let (zero, cell) = (File::read(&vec![0; FILE_BYTES]).unwrap(), params::derive(&row).cell);
    let (mu, x) = attempt(&mut Draw::new("glaze/test-x", &[&[65]]), &row);
    let pick = steer::steer(&Table::centred(&public(row.format), row.dev2, cell, zero), &mu, &x, 8);
    assert_eq!(pick.unwrap().offset.0, 0);
}

/// The rest 100 (1 - X) mirrors the spike of the vectors, and meets the cut from below.
#[test]
fn kappa_is_cut_on_both_sides() {
    let (row, mut x) = (list::row(20).unwrap(), vec![[0; 256]; 11]);
    (x[0][0], x[0][1]) = (100, -100);
    let (kappa, _) = key::design(&row, &params::derive(&row), &Rest { x, scale: 1 }).unwrap();
    assert_eq!(kappa[..4], [3377, -364, -140, -46]);
}

/// With a very wide row 0, some trials have few hints and one that leads to another interval. The reference in Python
/// gives these verdicts. A trial with no pick fails.
#[test]
fn a_trial_fails_on_a_false_hint_and_on_no_pick() {
    let row = Row { dev2: 10_000, dev0: 170_000, ..list::row(17).unwrap() };
    let (mut t, bd) = (table(&row, "reduced"), centred::digest(&RHO, REDUCED));
    let trials: u32 = (0..16).map(|r| (centred::trial(&mut t, &row, &bd, r).0 as u32) << r).sum();
    assert_eq!(trials, 0x0001);
    let mut other = table(&list::row(26).unwrap(), "reduced");
    assert_eq!(centred::trial(&mut other, &row, &bd, 0), (false, [0; 64]));
}

/// No row reaches (K1) before (K3), so the test takes a wider scale of kappa.
#[test]
fn a_long_kappa_fails_its_range() {
    let row = list::row(20).unwrap();
    let verdict = |times: i128| {
        let mut d = params::derive(&row);
        d.scale = d.scale / 100 * times;
        key::design(&row, &d, &Rest { x: test_rest(row.format, [12, 2]), scale: 1 }).map(|_| ())
    };
    assert_eq!(
        [verdict(100), verdict(300), verdict(450)],
        [Ok(()), Err(KeyCheck::Pad), Err(KeyCheck::Range)]
    );
}

#[test]
fn a_list_is_refused_beside_one_that_passes() {
    let class = list::row(26).unwrap();
    let passes = |rows: &[u8], sets: &[u32]| List::new(&class, rows, sets).is_some();
    assert!(passes(&[26, 120], &[0x1ffff, 0x3fffe]));
    assert!(!passes(&[120, 26], &[]) && !passes(&[26, 26], &[]), "the numbers rise");
    assert!(!passes(&[26, 100], &[]) && !passes(&[0, 26], &[]), "each stands in a table");
    assert!(!passes(&[120], &[]) && !passes(&[], &[]), "one is centred");
    for other in [12, 23, 25, 28] {
        assert!(!passes(&[other.min(26), other.max(26)], &[]), "row {other} has another class");
    }
    for other in [Row { format: Format::MlDsa65, ..class }, Row { t: 16, ..class }] {
        assert!(List::new(&other, &[26], &[]).is_none());
    }
    assert!(!passes(&[26], &[0x3fffe, 0x1ffff]) && !passes(&[26], &[0x1ffff, 0x1ffff]), "the sets rise");
    assert!(!passes(&[26], &[0x1ffff << 9]) && passes(&[26], &[0x1ffff << 8]), "below 2^N");
    assert!(!passes(&[26], &[0x3ffff]) && !passes(&[26], &[0x1ffffff]), "the size of a listed row");
}

/// The counts of all 28 rows, as the last block of specs/glaze-centred.md gives them. It takes some minutes.
#[test]
#[ignore]
fn the_counts_of_all_rows_on_the_reduced_file() {
    let text = include_str!("../../../../specs/glaze-centred.md");
    let lines = text.lines().filter(|line| line.starts_with("counts, rows"));
    let counts: Vec<i64> =
        lines.flat_map(|line| line.split_whitespace().skip(5).map(|word| word.parse().unwrap())).collect();
    assert_eq!(counts.len(), 28);
    std::thread::scope(|s| {
        for (number, &count) in (1..).zip(&counts) {
            s.spawn(move || {
                let row = Row { bar: 0, ..list::row(number).unwrap() };
                let bd = centred::digest(&RHO, REDUCED);
                assert_eq!(
                    centred::rate(&mut table(&row, "reduced"), &row, &bd).unwrap().0,
                    count,
                    "row {number}"
                );
            });
        }
    });
}

/// All 4,096 trials on two rows, with the names that follow from them.
#[test]
fn the_whole_test_of_the_reduced_file() {
    std::thread::scope(|s| {
        for (number, count) in [(12, 3338), (26, 3917)] {
            s.spawn(move || {
                let row = list::row(number).unwrap();
                let bd = centred::digest(&RHO, REDUCED);
                // The trials do not read the bar, and a count equal to the bar passes.
                let exact = Row { bar: count, ..row };
                let (passed, pd) = centred::rate(&mut table(&row, "reduced"), &exact, &bd).unwrap();
                assert_eq!(passed, count);
                let above = Row { bar: count + 1, ..row };
                assert!(number != 12 || centred::rate(&mut table(&row, "reduced"), &above, &bd).is_none());
                expect(format!("pd row {number} {}", hex(&pd)));
                // tests/messages.rs holds the signers to this form of the toss seed.
                let name = centred::name(&row, &bd, &pd);
                let member = |i: u8| [vec![i, 0], vec![16 + i; 64], vec![32 + i; 64], vec![48 + i; 32]];
                let parts =
                    [vec![vec![2; 64], name.to_vec(), vec![3; 32]], member(0).into(), member(1).into()]
                        .concat();
                let toss = hash("glaze/toss", &parts.iter().map(|p| &p[..]).collect::<Vec<_>>(), 16);
                expect(format!("{number} {} {toss}", hex(&name[..17])));
            });
        }
    });
}
