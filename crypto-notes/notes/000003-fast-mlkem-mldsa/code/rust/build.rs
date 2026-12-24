//! Compiles c/ and asm/ like the Makefile. CC, AR and CFLAGS are read from the environment, also in the form CC_<target>.
use std::{env, fs, path::PathBuf, process::Command};

fn setting(name: &str, default: &str) -> String {
    let names = [format!("{name}_{}", env::var("TARGET").unwrap().replace('-', "_")), name.into()];
    names.iter().for_each(|n| println!("cargo:rerun-if-env-changed={n}"));
    names.iter().find_map(|n| env::var(n).ok()).unwrap_or(default.into())
}

fn main() {
    let (out, arch) = (PathBuf::from(env::var("OUT_DIR").unwrap()), env::var("CARGO_CFG_TARGET_ARCH").unwrap());
    let asm = env::var_os("CARGO_FEATURE_ASM").is_some()
        && ["x86_64", "aarch64"].contains(&&*arch)
        && env::var("CARGO_CFG_TARGET_FAMILY").is_ok_and(|f| f == "unix");
    let mut sources = vec![];
    for (folder, kind) in [("c".into(), "c"), (format!("asm/{arch}"), "S")].into_iter().take(1 + asm as usize) {
        let files = fs::read_dir(folder).unwrap().map(|f| f.unwrap().path());
        sources.extend(files.filter(|f| f.extension().is_some_and(|e| e == kind)));
    }
    let (cc, flags) = (setting("CC", "cc"), setting("CFLAGS", "-O2"));
    // Stack frames span many pages, so each page is probed. gcc for AArch64 assumes a 64 KiB guard region by default.
    let takes = |flag: &&str| {
        let mut words = cc.split_whitespace();
        let mut c = Command::new(words.next().unwrap());
        c.args(words).args(["-Werror", flag, "-Iinclude", "-S", "rust/sizes.c", "-o"]).arg(out.join("probe.s"));
        c.output().is_ok_and(|o| o.status.success())
    };
    let probes = ["-fstack-clash-protection", "--param=stack-clash-protection-guard-size=12"];
    let probes: Vec<_> = probes.into_iter().filter(takes).collect();
    // Keeps gcc from sharing addresses between calls, spilling them and reloading them (README, Loads on Zen 3 and 4).
    let unshared: Vec<_> = ["-fno-gcse", "--param=max-cse-insns=1"].into_iter().filter(takes).collect();
    // tools/loads.awk rewrites these files so that words reach general registers through a vector register (README, Loads in compiled code).
    let fixed: Vec<_> = ["-ffixed-r11", "-ffixed-xmm15"].into_iter().filter(takes).collect();
    let rewritten = |s: &PathBuf| asm && arch == "x86_64" && !flags.contains("sanitize") && s.to_str().is_some_and(|s| s.contains("target_avx") || s.contains("target_zen"));
    let compile = |source: &PathBuf, how: &str| {
        let name = source.file_stem().unwrap().to_str().unwrap();
        let object = out.join(name).with_extension(if how == "-S" { "s" } else { "o" });
        let mut words = cc.split_whitespace();
        let mut c = Command::new(words.next().unwrap());
        let assembling = source.extension().unwrap() == "s"; // the text has its debug directives already
        let kept = flags.split_whitespace().filter(|f| !(assembling && matches!(*f, "-g" | "-g1" | "-g2" | "-g3")));
        c.args(words).args(kept).args(&probes);
        c.args(["-std=c11", "-fwrapv", "-D_DEFAULT_SOURCE", "-fPIC", "-Iinclude", "-Ic", "-Iasm/include", "-Wa,-Iasm/include"]);
        if name.starts_with("target_avx") || name == "target_zen" {
            c.args(&unshared).args(&fixed);
        }
        if assembling {
            c.arg("-w");
        }
        if !asm {
            c.arg("-DFASTPQ_NO_ASM");
        }
        if arch == "aarch64" {
            c.arg("-ffixed-x18");
        }
        (c.args([how, "-fno-lto", "-o"]).arg(&object).arg(source).spawn().expect("a C compiler"), object)
    };
    let running: Vec<_> = sources.iter().map(|s| compile(s, if rewritten(s) { "-S" } else { "-c" })).collect();
    let (mut child, text) = compile(&"rust/sizes.c".into(), "-S");
    assert!(child.wait().unwrap().success());
    let size = |s: &str| s.split_once(' ').map(|(name, n)| format!("pub const {}: usize = {n};\n", name.to_uppercase()));
    let text = fs::read_to_string(text).unwrap();
    let sizes = text.lines().filter(|l| l.contains(".ascii")).filter_map(|l| size(l.split('@').nth(1)?));
    fs::write(out.join("sizes.rs"), sizes.collect::<String>()).unwrap();
    let library = out.join("libfastpq.a");
    let _ = fs::remove_file(&library);
    let mut ar = Command::new(setting("AR", "ar"));
    ar.arg("rcs").arg(library);
    for (mut child, mut object) in running {
        assert!(child.wait().unwrap().success());
        if object.extension().unwrap() == "s" {
            let mut awk = Command::new("awk");
            let text = awk.args(["-v", &format!("fixed={}", fixed.len() / 2), "-f", "tools/loads.awk"]).arg(&object).output().expect("awk");
            assert!(text.status.success());
            fs::write(&object, text.stdout).unwrap();
            let (mut child, assembled) = compile(&object, "-c");
            assert!(child.wait().unwrap().success());
            object = assembled;
        }
        ar.arg(object);
    }
    assert!(ar.status().unwrap().success());
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=fastpq");
    ["rust/sizes.c", "include", "c", "asm", "tools/loads.awk"].iter().for_each(|p| println!("cargo:rerun-if-changed={p}"));
}
