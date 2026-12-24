//! The dealer leaves no short polynomial on the stack, and what stays below its wipe is public. A holder's test of a
//! string wipes its frames.
#![cfg(target_os = "linux")]
#[path = "../../common/ct/tests/support/left.rs"]
#[allow(dead_code)]
mod left;

mod common;

use common::keys::{self, Record};
use harness::seed::Seeds;
use seed_engine::keys::Long;
use serac::{dealer, profile::Profile};

#[test]
fn a_deal_wipes_the_key() {
    let p = Profile::row(3, 5, 2, 2).unwrap();
    let record = Record::dealt(5);
    let t = record.terms(&p, Long::Aes);
    let deal = |run: u8| dealer::deal(&p, &t, &record.kems, (&[1; 64], &[9; 64]), &[run; 64]);
    let run = (1..).find(|&run| deal(run).is_ok()).unwrap();
    assert_eq!(left::left(|| drop(deal(run))).short, 0);
}

#[test]
fn the_test_of_a_string_wipes_its_frames() {
    let p = Profile::row(2, 3, 1, 2).unwrap();
    let (k, known) = (keys::set_up(&p, Long::Aes, Seeds::Fixed("stack")).remove(0), keys::known(&p));
    let deal = |run| dealer::deal(&p, &k.terms, &known.kems, (&k.name, &[9; 64]), &[run; 64]).ok();
    let b = (1..).find_map(deal).unwrap().remove(0);
    let share = dealer::take(&known, &[], &k, &b, &[2; 32]).unwrap();
    let left = left::left(|| assert!(dealer::holds(&[9; 64], &share, &k, &b)));
    assert!(left.wiped(), "{left:?}");
    // On a torn string only keccak_p wipes inside, 8 KiB at most, so only the wipe of holds reaches this depth.
    let left = left::left(|| assert!(!dealer::holds(&[9; 64], &share, &k, &b[1..])));
    assert!(left.wiped() && left.depth > 1 << 17, "{left:?}");
}
