//! Attacks on Rime on a ramp, on earned responses and on the all-live signer, played against the crates of this workspace.
//!
//! A crate takes its randomness as an argument and draws nothing else. So a second run on the same bytes and the same
//! requests is a copy of a process, and a second run on the same bytes and other requests is a source that repeats.
#![forbid(unsafe_code)]

pub mod algebra;

use mldsa::Xof;

/// The message that no party approves.
pub const NEVER: &[u8] = b"never approved";

/// The bytes that a party's source gives at a numbered draw.
pub fn source<const N: usize>(purpose: &str, party: usize, draw: u64) -> [u8; N] {
    let mut out = [0; N];
    let input = format!("attacks-earned/{purpose}/{party}/{draw}");
    Xof::shake256().with(input.as_bytes()).finish().squeeze(&mut out);
    out
}

/// Prints the outcomes of a play under its name, and panics unless they are the stored lines that begin with this name.
#[track_caller]
pub fn compare(name: &str, outcomes: &[String], stored: &str) {
    let mut expected = stored.lines().filter(|line| line.split(": ").next() == Some(name));
    for outcome in outcomes {
        report(format!("{name}: {outcome}"), expected.next().unwrap_or("no stored line"));
    }
    assert!(expected.next().is_none() || std::env::var_os("PLAY_REPORT").is_some(), "a stored line is left");
}

/// Prints the outcome of a play, and panics unless it is the expected one. tools/variants.py sets PLAY_REPORT in both
/// of its runs, as built and with a rule dropped, and compares the printed lines with the stored ones.
#[track_caller]
pub fn report(outcome: impl std::fmt::Display, expected: &str) {
    let outcome = outcome.to_string();
    println!("play: {outcome}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(outcome, expected);
    }
}
