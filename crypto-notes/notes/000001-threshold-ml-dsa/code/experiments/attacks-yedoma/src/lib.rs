//! The report of a play. The plays are the tests.
#![forbid(unsafe_code)]
use std::fmt::Debug;

/// Prints the outcome of a play. It must be the expected one, unless PLAY_REPORT is set.
pub fn report<T: Debug + PartialEq>(play: &str, outcome: T, expected: T) {
    println!("play: {play}: {outcome:?}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(outcome, expected, "{play}");
    }
}
