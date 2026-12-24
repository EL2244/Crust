use std::process::Command as C;
fn main() {
    let o = std::env::var("OUT_DIR").unwrap();
    println!("cargo:rerun-if-changed=c/wide.c\ncargo:rustc-link-search={o}\ncargo:rustc-link-lib=static=wide");
    assert!(C::new("sh").arg("-c").arg(format!("clang -fno-integrated-as -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -fPIE -c c/wide.c -o {o}/w.o && ar rcs {o}/libwide.a {o}/w.o")).status().unwrap().success());
}
