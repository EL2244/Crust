//! Glaze on keys from rime-wider's big deal: whole signatures at five of seven, six of nine and eight of twelve, and
//! the key check at other rows (on every signer set up to 7 of 10, on the set in use above). The ignored tests sign on
//! the plain rows on which no other test and no benchmark signs (17 of 17 on the crate's own deal).
//! Run: cargo test -p glaze --test wider -- --ignored
#[allow(dead_code)]
mod common;
use glaze::params::{self, Format, Row};
use glaze::session::Signer;
use harness::meter::Meter;
use harness::seed::Seeds;

fn key(row: Row, threads: usize) -> (std::sync::Arc<glaze::session::Group>, Vec<glaze::session::Key>) {
    let mut last = String::new();
    for s in 0..8u8 {
        let every = if row.n <= 10 { common::check_every_set(&[row], 40 + s, threads) } else { Ok(()) };
        match every.and_then(|()| common::big_key(row, 40 + s, threads)) {
            Ok(k) => return k,
            Err(e) => last = e,
        }
    }
    panic!("no key passed its check at {} of {}: {last}", row.t, row.n);
}

/// One signature by the row's signers, on dealt coins and blocks of the row's own size.
fn signs(row: Row, blocks: usize, threads: usize) {
    let (group, keys) = key(row, threads);
    assert_eq!((keys.len(), group.per_block()), (row.signers, row.per_block));
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let set: Vec<usize> = (0..row.signers).collect();
    let mut meter = Meter::new(row.signers);
    let seeds = Seeds::Fixed("glaze/wider");
    let pre = common::prepare(&mut meter, &group, &mut signers, &set, blocks, seeds, 0).expect("pool");
    let (mut next, msg) = (0, b"a message");
    let sig =
        common::sign(&mut meter, &group, &mut signers, &set, &pre, &mut next, msg, seeds, 0).expect("signed");
    harness::stock::assert_verifies(&group.public().pk, &[], msg, &sig);
    harness::stock::assert_refused(&group.public().pk, &[], b"another message", &sig);
    println!("{} at {} of {}, {:?}: signed in block {next}", row.signers, row.t, row.n, row.format);
}

fn table_1(t: usize, n: usize) -> Row {
    params::row(t, n).expect("a row")
}

fn widths_one(t: usize, n: usize) -> Row {
    params::find(Format::MlDsa87, t, n, t, params::WIDTHS_ONE_87, 11).expect("a row")
}

#[test]
fn five_of_seven_signs() {
    signs(table_1(5, 7), 6, 4);
}

#[test]
fn six_of_nine_signs() {
    signs(table_1(6, 9), 6, 4);
}

#[test]
fn eight_of_twelve_signs() {
    signs(table_1(8, 12), 6, 4);
}

#[test]
fn larger_rows_pass_the_key_check() {
    for (t, n) in [(7, 10), (9, 13), (11, 15)] {
        let (group, keys) = key(table_1(t, n), 4);
        assert_eq!(keys.len(), t);
        assert_eq!(group.row().t, t);
    }
}

#[test]
#[ignore = "minutes"]
fn thirteen_of_nineteen_signs() {
    signs(table_1(13, 19), 6, 8);
}

#[test]
#[ignore = "minutes"]
fn fourteen_of_twenty_signs() {
    signs(table_1(14, 20), 6, 8);
}

#[test]
#[ignore = "minutes"]
fn thirteen_of_nineteen_signs_at_widths_one() {
    signs(widths_one(13, 19), 6, 8);
}

#[test]
#[ignore = "minutes"]
fn seventeen_of_twenty_five_signs_at_widths_one() {
    signs(widths_one(17, 25), 6, 8);
}

#[test]
#[ignore = "a minute"]
fn the_other_small_rows_of_table_3_sign() {
    let (on_87, on_65) = (params::ROWS_87, params::ROWS_65_GROUPS);
    for row in [on_87[3], on_87[4], on_65[0], on_65[2]] {
        signs(row, 8, 4);
    }
    let seeds = Seeds::Fixed("glaze/wider");
    common::whole_row(&mut Meter::new(17), on_87[2], 6, seeds, &|_| {}, &|_| {}).expect("17 of 17 signs");
}
