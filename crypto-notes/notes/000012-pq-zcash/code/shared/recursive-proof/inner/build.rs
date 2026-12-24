//! Compiles the C++ prover of code/sets/pruned-epoch-nonspend three times: for history, service and list proofs.
use std::{env, process::Command, thread};

fn main() {
    let out = env::var("OUT_DIR").unwrap();
    let dir = "../../../sets/pruned-epoch-nonspend/child";
    println!("cargo:rerun-if-changed={dir}/common\ncargo:rerun-if-changed={dir}/fast\ncargo:rerun-if-changed=../../neon");
    let features = env::var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default();
    let has = |f: &str| features.split(',').any(|x| x == f);
    let arch = if has("neon") && env::var("CARGO_FEATURE_NO_CLMUL").is_ok() {
        "-DPORT -DW16 -mcpu=cortex-a55 -DNEON_CLEAN_INDEX -DNEON_NO_CLMUL -I../../neon"
    } else if has("neon") {
        "-DPORT -DW16 -mcpu=cortex-a55+crypto -DNEON_CLEAN_INDEX -I../../neon"
    } else if has("avx512vbmi") && has("gfni") && has("vpclmulqdq") {
        "-march=icelake-server -mprefer-vector-width=512"
    } else {
        "-DPORT -march=x86-64-v3 -mpclmul"
    };
    let tools = if has("neon") { "aarch64-linux-gnu-" } else { "" };
    let keep = if has("neon") { "" } else { "-DKEEP" }; // on AArch64 the memory is given back between proofs
    let flags = "-std=gnu++17 -O3 -fPIC -fno-strict-aliasing -fno-aggressive-loop-optimizations -w -Wno-narrowing -Wno-psabi";
    let threads = env::var("CARGO_FEATURE_THREADS").is_ok();
    let openmp = if threads { "-fopenmp" } else { "" };
    thread::scope(|s| {
        for (name, extra) in [("history", ""), ("service", "-DSERVICE"), ("list", "-DSERVICE -DLIST")] {
            let line = format!(
                "{tools}g++ {flags} {arch} {openmp} -DLIBRARY {keep} -DENTRY={name} {extra} -I{dir}/common -I{dir}/fast \
                 -c {dir}/common/library.cpp -o {out}/{name}.o"
            );
            s.spawn(move || assert!(Command::new("sh").args(["-c", &line]).status().unwrap().success()));
        }
    });
    let mut line = format!("rm -f {out}/libchild.a; {tools}ar rcs {out}/libchild.a {out}/history.o {out}/service.o {out}/list.o");
    if has("neon") && env::var("CARGO_FEATURE_NO_CLMUL").is_err() {
        line += &format!(
            " && {tools}gcc -mcpu=cortex-a55+crypto -c ../../neon/additive_fft.s -o {out}/fft.o && {tools}ar rcs {out}/libchild.a {out}/fft.o"
        );
    }
    if threads {
        println!("cargo:rustc-link-arg=-lgomp\ncargo:rustc-link-lib=gomp");
    }
    assert!(Command::new("sh").args(["-c", &line]).status().unwrap().success());
    println!("cargo:rustc-link-search={out}\ncargo:rustc-link-lib=static=child\ncargo:rustc-link-lib=stdc++");
}
