//! The second build meets the vectors of rime-earned, and a short run repeats the stored one.
use std::process::Command;

fn run(words: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_earned-check-share")).args(words).output().expect("a run");
    assert!(out.status.success());
    String::from_utf8(out.stdout).expect("text")
}

#[test]
fn norms_and_hits_are_those_of_the_vectors() {
    let (stored, got) = (include_str!("../../../rime-earned/vectors/parts.txt"), run(&["lines"]));
    assert_eq!(got.lines().count(), 8);
    for line in got.lines() {
        let fits = |x: &str| match line.split_once(" norms ") {
            Some((row, verdict)) => {
                x.starts_with(&format!("{row} piece = ")) && x.ends_with(&format!(" {verdict}"))
            }
            None => x == line,
        };
        assert!(stored.lines().any(fits), "{line}");
    }
}

#[test]
fn a_short_run_repeats() {
    for row in ["1", "10"] {
        assert!(include_str!("../runs.txt").contains(&run(&[row, "32", "14"])));
    }
}
