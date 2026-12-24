//! Compiles the C code of D87 for the instruction set that the Rust code is built for, and, with the feature note3,
//! the library of note 000003 (FASTPQ overrides its path).
use std::{env::var, process::Command};
fn main() {
    let (dir, out) = ("../../../delivery/lwe-diversified-addresses", var("OUT_DIR").unwrap());
    for f in ["d87.h", "d87.txt", "cshake.h"] { println!("cargo:rerun-if-changed={dir}/{f}") }
    println!("cargo:rerun-if-changed=src/d87.c\ncargo:rustc-link-search={out}\ncargo:rustc-link-lib=static=d87");
    let has = |f: &str| var("CARGO_CFG_TARGET_FEATURE").unwrap().split(',').any(|x| x == f);
    let arch = if has("avx512vl") { "x86-64-v4 -mprefer-vector-width=512" } else if has("avx2") { "x86-64-v3" } else { "x86-64" };
    let text: String = std::fs::read(format!("{dir}/d87.txt")).unwrap().iter().map(|b| format!("{b},")).collect();
    let script = format!("python3 ../../cell-prototype/delivery/c/table.py 14 230 32256 discrete 170 > {out}/d87_tables.h 2> /dev/null \
        && echo 'static const unsigned char TEXT[] = {{{text}}};' >> {out}/d87_tables.h \
        && gcc -O3 -fno-strict-aliasing -Wno-psabi -fPIE -march={arch} -I{dir} -I{out} -c src/d87.c -o {out}/d87.o \
        && ar rcs {out}/libd87.a {out}/d87.o");
    assert!(Command::new("sh").arg("-c").arg(script).status().unwrap().success());
    if var("CARGO_FEATURE_NOTE3").is_ok() {
        let library = var("FASTPQ").unwrap_or("../../../../../000003-fast-mlkem-mldsa/code".into());
        let made = Command::new("make").args(["-s", "-C", &library, &format!("OUT={out}/note3"), "CC=gcc", &format!("{out}/note3/libfastpq.a")]).status();
        assert!(made.unwrap().success());
        println!("cargo:rustc-link-search={out}/note3\ncargo:rustc-link-lib=static=fastpq");
    }
}
