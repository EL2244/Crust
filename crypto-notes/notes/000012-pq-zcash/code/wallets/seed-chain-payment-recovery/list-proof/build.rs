//! Links the reader's C code: the generator of blocks, unfoldings, lists and the product.
use std::{env, process::Command};
fn main() {
    let out = env::var("OUT_DIR").unwrap();
    let run = |c: &mut Command| assert!(c.status().unwrap().success());
    run(Command::new("clang").args([
        "-O3",
        "-w",
        "-march=native",
        "-fPIC",
        "-DLIB",
        "-c",
        "../reader/opening.c",
        "-o",
        &format!("{out}/r.o"),
    ]));
    run(Command::new("ar").args(["rcs", &format!("{out}/libreader.a"), &format!("{out}/r.o")]));
    println!("cargo:rustc-link-search={out}\ncargo:rustc-link-lib=static=reader\ncargo:rerun-if-changed=../reader");
}
