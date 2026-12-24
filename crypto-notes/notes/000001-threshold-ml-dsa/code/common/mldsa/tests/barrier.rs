//! The rule by which build.rs turns on the barrier on masks.
#[path = "../build.rs"]
mod build;

use build::barrier;

const KEPT: &str = "-Cllvm-args=-x86-cmov-converter=false";

#[test]
fn the_level_of_the_profile_decides_with_no_flag() {
    for level in ["1", "s", "z"] {
        assert!(barrier(level, ""), "{level}");
        assert!(barrier(level, KEPT), "{level}");
    }
    for level in ["0", "2", "3"] {
        assert!(!barrier(level, ""), "{level}");
    }
}

#[test]
fn a_level_in_the_flags_counts_in_each_spelling() {
    let spellings = [
        "-Copt-level=",
        "-C\x1fopt-level=",
        "--codegen=opt-level=",
        "--codegen\x1fopt-level=",
        "-Copt_level=",
    ];
    for spelling in spellings {
        for (level, wanted) in
            [("0", false), ("1", true), ("2", false), ("3", false), ("s", true), ("z", true)]
        {
            let flag = format!("{spelling}{level}");
            for flags in [flag.clone(), format!("{flag}\x1f{KEPT}"), format!("--cfg\x1fvalgrind\x1f{flag}")] {
                assert_eq!(barrier("3", &flags), wanted, "{flags:?}");
            }
        }
    }
}

#[test]
fn flags_that_can_stop_the_vectorizers_count() {
    let flags = [
        "-Cno-vectorize-loops",
        "-C\x1fno-vectorize-slp",
        "@flags.txt",
        "-Cllvm-args=@flags.txt",
        "-Cno-prepopulate-passes",
        "-Cpasses=default<O1>",
        "-Cinstrument-coverage",
        "-Cprofile-generate",
        "-Cprofile-use=run.profdata",
        "-Zsanitizer=address",
        "-Ctarget-feature=+soft-float",
        "-C\x1ftarget_feature=+adx,+soft_float",
        "-Cllvm-args=-slp-threshold=1000",
        "-C\x1fllvm_args=-x86-cmov-converter=false -opt-bisect-limit=9",
        "-Zcodegen-backend=cranelift",
        "-Z\x1finline-mir=no",
        "-gZinline-mir=no",
        "-Ctarget-feature=+aes,-fp-armv8",
        "-Clinker-plugin-lto",
        "-Clink-arg=-Wl,-mllvm,-slp-threshold=1000",
    ];
    for flag in flags {
        assert!(barrier("3", flag), "{flag:?}");
        assert!(barrier("3", &format!("{KEPT}\x1f{flag}")), "{flag:?}");
    }
}

#[test]
fn the_flags_of_checks_benchmarks_and_translation_do_not() {
    let bench = format!("-Ctarget-cpu=x86-64-v3\x1f-Ctarget-feature=+adx\x1f{KEPT}");
    let arm = "-Cllvm-args=-disable-cgp\x1f-Cllvm-args=-aarch64-select-opt=false";
    let joined = "-C\x1fllvm-args=-disable-cgp -aarch64-select-opt=false";
    let lean = "-Zmir-opt-level=0\x1f--cfg=lean";
    for flags in [KEPT, &bench, arm, joined, lean, "-Ctarget-cpu=native", "-O", "--cfg\x1fvalgrind"] {
        assert!(!barrier("3", flags), "{flags:?}");
    }
}

/// Runs main of build.rs in a child process, under the two variables that Cargo sets.
#[test]
fn main_reads_the_level_and_the_flags() {
    if std::env::var_os("BARRIER_CHILD").is_some() {
        return build::main();
    }
    let turned_on = |level: &str, flags: &str| {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        child.args(["--exact", "main_reads_the_level_and_the_flags", "--nocapture"]);
        child.env("BARRIER_CHILD", "1").env("OPT_LEVEL", level).env("CARGO_ENCODED_RUSTFLAGS", flags);
        let output = String::from_utf8(child.output().unwrap().stdout).unwrap();
        assert!(output.contains("cargo::rustc-check-cfg=cfg(barrier)"));
        output.lines().any(|line| line.ends_with("cargo::rustc-cfg=barrier"))
    };
    assert!(turned_on("s", ""));
    assert!(turned_on("3", "--cfg\x1fvalgrind\x1f-Copt-level=s"));
    assert!(!turned_on("3", "--cfg\x1fvalgrind"));
}
