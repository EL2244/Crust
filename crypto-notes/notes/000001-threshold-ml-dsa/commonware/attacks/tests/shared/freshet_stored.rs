//! The outcomes of the plays on Freshet, as the crates are built.

/// Prints what a play gave, and compares it with its line in outcomes/freshet.txt.
pub fn stored(name: &str, gave: &str) {
    let mut lines = include_str!("../../outcomes/freshet.txt").lines();
    let due = lines.find_map(|line| line.strip_prefix(name)?.strip_prefix(": "));
    chain_attacks::played(name, gave, due.unwrap_or("no line"));
}
