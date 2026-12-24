//! Which build of the verifier a program gets, and a build that the provers refuse. The theorems cover the verifier with
//! no feature.
use std::process::Command;

/// The features of aggregate-verify, or of the named build of it, in a program that takes this package.
fn features(package: &str, build: &str, more: &[&str]) -> String {
    let words =
        ["tree", "--locked", "--edges", "normal", "--prefix", "none", "--format", "{p}|{f}", "-p", package];
    let out = Command::new(env!("CARGO")).args(words).args(more).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    let line = text.lines().find(|l| l.split(' ').next() == Some(build)).unwrap();
    line.split('|').nth(1).unwrap().trim_end_matches(" (*)").to_string()
}

#[test]
fn the_kernels_come_on_request_alone() {
    assert_eq!(features("aggregate", "aggregate-verify", &[]), "");
    assert_eq!(features("aggregate", "aggregate-verify", &["--features", "vector"]), "clmul,vector")
}

#[test]
fn each_build_tells_its_kernels() {
    let told = [
        (aggregate_verify::VECTOR_BUILD, aggregate_verify::CLMUL_BUILD),
        (clmul::VECTOR_BUILD, clmul::CLMUL_BUILD),
        (portable::VECTOR_BUILD, portable::CLMUL_BUILD),
    ];
    assert_eq!(told, [(true, true), (false, true), (false, false)])
}

#[test]
fn no_feature_moves_the_named_builds() {
    let most = |build| features(build, build, &["--all-features"]);
    assert_eq!(most("aggregate-verify-portable"), "");
    assert_eq!(most("aggregate-verify-clmul"), "clmul,default")
}

#[test]
fn the_provers_refuse_a_profile_that_aborts() {
    let folder = concat!(env!("CARGO_TARGET_TMPDIR"), "/abort");
    let words = ["check", "--locked", "-p", "aggregate-prove-gf128", "--target-dir", folder];
    let mut cargo = Command::new(env!("CARGO"));
    cargo.args(words).env("CARGO_BUILD_BUILD_DIR", folder).env("CARGO_PROFILE_DEV_PANIC", "abort");
    let out = cargo.output().unwrap();
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("panics must unwind"))
}
