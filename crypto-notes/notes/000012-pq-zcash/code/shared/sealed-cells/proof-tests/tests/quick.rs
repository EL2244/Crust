//! The quick form of each run, which panics if a test fails.
#[test]
fn quick_runs() {
    for run in ["verifier", "arithmetization", "hiding", "startup"] {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_proof_tests")).args([run, "quick"]).output().unwrap();
        assert!(out.status.success(), "{run}: {}", String::from_utf8_lossy(&out.stderr));
    }
}
