//! Faults that code adds, played against the crates of this workspace and against models of their hosts. The plays are the files in `tests` and `plays`.

/// Prints the outcome of a play. On the crates as they are built it must be `expected`.
/// Under `PLAY_REPORT`, which tools/variants.py sets for the run on a changed crate and for the run on the true one, it only prints.
pub fn report(play: &str, gained: bool, expected: bool, figures: &str) {
    let word = if gained { "gain" } else { "no gain" };
    println!("play: {play}: {word}; {figures}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(gained, expected, "{play}");
    }
}

#[cfg(test)]
mod tests {
    #[test]
    #[should_panic(expected = "a play")]
    fn another_outcome_fails() {
        super::report("a play", true, false, "");
    }
}
