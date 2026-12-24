fn main() {
    println!("cargo::rerun-if-env-changed=LIBOQS_BUILD");
    if std::env::var_os("CARGO_FEATURE_LIBOQS").is_some() {
        let build = std::env::var("LIBOQS_BUILD").expect("LIBOQS_BUILD names the build folder of liboqs");
        println!("cargo::rustc-link-search={build}/lib");
        println!("cargo::rustc-link-lib=static=oqs");
    }
}
