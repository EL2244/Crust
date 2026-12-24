//! Runs the tests of inner functions, which lie in src/*/units.rs.
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime_earned::units::*;
use rime_earned::{Group, Kind, Row};

/// Each test on each of these rows.
fn on(all: &[(&str, OnRow)], rows: Vec<Row>) {
    std::thread::scope(|s| {
        let run = |&(name, f): &(&'static str, OnRow)| {
            rows.iter().for_each(|row| {
                let done = std::panic::catch_unwind(|| f(row.clone()));
                assert!(done.is_ok(), "{name} on row {}", row.number());
            })
        };
        let all: Vec<(&'static str, OnRow)> = all.iter().map(|x| (&*x.0.to_string().leak(), x.1)).collect();
        let jobs: Vec<_> = all
            .into_iter()
            .map(|x| {
                std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(s, move || run(&x)).unwrap()
            })
            .collect();
        jobs.into_iter().for_each(|job| job.join().unwrap());
    });
}
fn each_row(all: &[(&str, OnRow)]) {
    on(all, rows().collect());
}
/// One row of each format.
fn each_format(all: &[(&str, OnRow)]) {
    on(all, [1, 10].map(|r| Row::find(r).unwrap()).to_vec());
}
fn group(row: u8) -> Box<Group> {
    common::Keys::make(&mut Meter::new(3), row, Seeds::Fixed("units"), 1).unwrap().group()
}
fn keyed(all: &[(&str, Keyed)]) {
    for row in [201, 202] {
        for (name, f) in all {
            println!("{name} on row {row}");
            f(&mut group(row), &common::files::stored());
        }
    }
}

#[test]
fn only_listed_numbers_name_rows() {
    let real: Vec<u8> = (0..64).filter(|&r| Row::find(r).is_some()).collect();
    assert_eq!(real, [1, 2, 5, 9, 10, 12, 13, 14, 17]);
    assert!((0..=255).filter_map(|r| Some((r, Row::find(r)?))).all(|(r, row)| row.number() == r));
}
#[test]
fn arithmetic() {
    [cholesky::ALL, fixed::ALL, spectrum::ALL, wipe::ALL].concat().iter().for_each(|x| x.1());
    each_row(round::ALL);
}
#[test]
fn admission() {
    each_row(admit::ALL);
}
#[test]
fn the_key_check() {
    on(check::ALL, rows().filter(|r| r.kind() == Kind::Fixed).collect());
    each_format(samples::ALL);
}
#[test]
fn key_generation_of_a_fixed_set() {
    on(keygen::ALL, [201, 202].map(|r| Row::find(r).unwrap()).to_vec());
}
#[test]
fn nonces() {
    keyed(nonce::KEYED);
}
#[test]
fn encodings_and_views() {
    each_row(pack::ALL);
    each_row(view::ALL);
    keyed(view::KEYED);
}
#[test]
fn files_and_steering() {
    file::ALL.iter().for_each(|x| x.1());
    keyed(file::KEYED);
    keyed(steer::KEYED);
}
#[test]
fn the_test() {
    each_row(test::ALL);
    keyed(test::KEYED);
}
#[test]
fn masks_and_responses() {
    prime::reduction_is_the_remainder_and_inverses_invert();
    each_row(respond::ALL);
    keyed(respond::KEYED);
}
#[test]
fn picks() {
    each_row(pick::ALL);
    keyed(pick::KEYED);
}

#[test]
fn centre_is_that_of_glaze() {
    for g in [group(201), group(202)] {
        for (_, b) in file::named(&common::files::stored()) {
            let theirs = glaze::centred::File::read(&b).unwrap();
            for n in 1..3u64 {
                let w = core::array::from_fn(|p| ((p as u64 + n).pow(4) % 8_380_417) as u32);
                assert_eq!(file::centre(&g, &b, &w), theirs.centre(&w));
            }
        }
    }
}
