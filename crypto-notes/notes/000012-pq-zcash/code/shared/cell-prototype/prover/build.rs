use std::{env::var, process::Command as C};
// wide.c is entered only in builds with GFNI (wide::have). Other builds still link it, so they compile it for a processor that has its instructions.
fn main() { let o = var("OUT_DIR").unwrap(); println!("cargo:rerun-if-changed=c/wide.c\ncargo:rustc-link-search={o}\ncargo:rustc-link-lib=static=wide");
    let (features, flags) = (var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default(), var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default());
    let has = |f: &str| features.split(',').any(|x| x == f); let cpu = flags.rsplit_once("target-cpu=").map(|x| x.1.split('\x1f').next().unwrap());
    let cpu = cpu.filter(|_| has("gfni") && has("vpclmulqdq") && has("avx512vbmi2")).unwrap_or("icelake-server");
    assert!(C::new("sh").arg("-c").arg(format!("clang -fno-integrated-as -O2 -march={cpu} -mprefer-vector-width=512 -fno-strict-aliasing -w -fPIE -c c/wide.c -o {o}/w.o && ar rcs {o}/libwide.a {o}/w.o")).status().unwrap().success()); }
