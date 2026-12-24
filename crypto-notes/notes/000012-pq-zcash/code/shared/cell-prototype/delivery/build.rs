fn main() { println!("cargo:rerun-if-changed=c"); if std::env::var("CARGO_FEATURE_CROSS").is_err() { return }
    let o = std::env::var("OUT_DIR").unwrap(); println!("cargo:rustc-link-search={o}\ncargo:rustc-link-lib=static=cross");
    for (n, [kr, eta, bk, bu, bv]) in [("l34", [4, 2, 11, 14, 4]), ("l35", [5, 3, 11, 14, 4])] {
        assert!(std::process::Command::new("sh").arg("-c").arg(format!("gcc -O2 -march=native -fno-strict-aliasing -w -fPIE -DLN=4 -DTAB='\"table23.h\"' -DKS=3 -DKR={kr} -DETA={eta} -DBK={bk} -DBU={bu} -DBV={bv} -Dxc_init={n}_init -Dxc_enc={n}_enc -Dxc_dec={n}_dec -Dxc_chi={n}_chi -c c/cross.c -o {o}/{n}.o && ar rcs {o}/libcross.a {o}/{n}.o")).status().unwrap().success()); } }
