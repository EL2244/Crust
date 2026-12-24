//! Attacks on the designs of this workspace, played against its crates. The plays are the files in tests/.

/// Prints what a play gave, on a line that begins with "play: ". A test expects `wanted` of the crates as they are
/// built. Under PLAY_REPORT, which code/tools/variants.py sets with and without a change, it expects nothing.
pub fn played(name: &str, gave: &str, wanted: &str) {
    println!("play: {name}: {gave}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(gave, wanted, "{name}");
    }
}

#[cfg(test)]
mod tests {
    use super::played;

    #[test]
    fn an_outcome_is_compared() {
        played("equal", "nothing", "nothing");
        let other = std::panic::catch_unwind(|| played("other", "a forgery", "nothing"));
        assert_eq!(other.is_err(), std::env::var_os("PLAY_REPORT").is_none());
    }
}
