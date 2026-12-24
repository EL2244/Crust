//! Attacks on Freshet, Varve, Varve keys, the own-key timelock and the quorum lock, played against their crates.
//!
//! A play under an event outside the model runs on the public calls, beside a control without the event. A play on a
//! dropped rule runs here under all rules, and tools/variants.py runs it again on a copy of the crate without the rule.
#![forbid(unsafe_code)]

pub mod key;

use std::env::var_os;
use std::path::Path;

/// Prints what a play gave, line by line, and compares it with outcomes/NAME.txt in the package of the test, or writes
/// this file if PLAY_WRITE is set. Under tools/variants.py, which sets PLAY_REPORT in both of its runs, the .out file of
/// the variant takes the place of this test.
#[track_caller]
pub fn outcome(name: &str, got: &[String]) {
    got.iter().for_each(|line| println!("play: {line}"));
    let file = Path::new("outcomes").join(format!("{name}.txt"));
    let text = got.join("\n") + "\n";
    if var_os("PLAY_WRITE").is_some() {
        std::fs::write(&file, &text).unwrap();
    }
    if var_os("PLAY_REPORT").is_none() {
        assert_eq!(text, std::fs::read_to_string(file).unwrap());
    }
}
