//! Child processes of the test binary, for a test that needs its own environment.

use std::process::{Command, ExitStatus};
use std::string::String;

use crate::cpu::DISABLE_ENV_VAR;

/// What a child's environment holds, so that its test runs and not only returns.
const CHILD_ENV_VAR: &str = "FASTFRODO_TEST_CHILD";
/// The line a child prints at its end: a child that never reached it did not pass.
const DONE: &str = "fastfrodo-test-child-done";

/// A child's exit status and its output.
pub(crate) struct ChildRun {
    status: ExitStatus,
    transcript: String,
}

pub(crate) fn is_child() -> bool {
    std::env::var_os(CHILD_ENV_VAR).is_some()
}

pub(crate) fn child_done() {
    std::println!("{DONE}");
}

/// Runs the ignored test at `test_path`, which names the crate first, in a new process of
/// this test binary with `env` set.
pub(crate) fn run_child(test_path: &str, env: &[(&str, &str)]) -> ChildRun {
    let (_, name) = test_path
        .split_once("::")
        .expect("a path that names the crate");
    let binary = std::env::current_exe().expect("the test binary's path");
    // An emulator does not follow a new process, so this variable names it, with its options.
    let runner = std::env::var("FASTFRODO_TEST_RUNNER").unwrap_or_default();
    let mut words = runner.split_whitespace().map(Into::into).chain([binary.into_os_string()]);
    let output = Command::new(words.next().expect("a program"))
        .args(words)
        .args([
            "--exact",
            name,
            "--ignored",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(CHILD_ENV_VAR, "1")
        .envs(env.iter().copied())
        .output()
        .expect("the test binary starts");
    let mut transcript = String::from_utf8_lossy(&output.stdout).into_owned();
    transcript.push_str(&String::from_utf8_lossy(&output.stderr));
    ChildRun {
        status: output.status,
        transcript,
    }
}

/// The mask this process itself runs under, which a masked child's adds to.
pub(crate) fn outer_cpu_disable() -> Option<String> {
    std::env::var(DISABLE_ENV_VAR)
        .ok()
        .filter(|mask| !mask.is_empty())
}

/// As [`run_child`], with `mask` added to the CPU features this process runs without.
pub(crate) fn run_masked_child(test_path: &str, mask: &str, env: &[(&str, &str)]) -> ChildRun {
    let mask = match outer_cpu_disable() {
        Some(outer) => std::format!("{outer},{mask}"),
        None => String::from(mask),
    };
    let mut all = std::vec![(DISABLE_ENV_VAR, mask.as_str())];
    all.extend_from_slice(env);
    run_child(test_path, &all)
}

#[track_caller]
pub(crate) fn assert_child_passed(run: &ChildRun) {
    assert!(
        run.status.success() && run.transcript.contains(DONE),
        "the child did not pass:\n{}",
        run.transcript
    );
}

#[track_caller]
pub(crate) fn assert_child_panicked(run: &ChildRun, message: &str) {
    assert!(
        !run.status.success(),
        "the child passed:\n{}",
        run.transcript
    );
    assert!(
        run.transcript.contains(message),
        "the child's output lacks {message:?}:\n{}",
        run.transcript
    );
}

/// Says what a test could not reach on this host.
pub(crate) fn note_unexercised(lacking: &str, what: &str) {
    std::eprintln!("without {lacking} on this host: {what}");
}

mod tests {
    use super::{assert_child_passed, run_child};

    /// Fails if [`assert_child_passed`] accepts a child that returns ahead of its last line.
    #[test]
    #[should_panic(expected = "the child did not pass")]
    fn child_without_last_line_does_not_pass() {
        let child = concat!(module_path!(), "::silent_child");
        assert_child_passed(&run_child(child, &[]));
    }

    #[test]
    #[ignore = "run by child_without_last_line_does_not_pass in a child process"]
    fn silent_child() {}
}
