use std::process::Command as C;
fn main() { let o = std::env::var("OUT_DIR").unwrap(); println!("cargo:rerun-if-changed=c/wide.c\ncargo:rustc-link-search={o}\ncargo:rustc-link-lib=static=wide");
    let (w, a) = (format!("{o}/w.o"), format!("{o}/libwide.a"));
    assert!(C::new("clang").args("-fno-integrated-as -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -fPIE -c c/wide.c -o".split(' ')).arg(&w).status().unwrap().success());
    assert!(C::new("ar").args(["rcs", &a, &w]).status().unwrap().success()); }
