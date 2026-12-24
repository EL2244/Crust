//! AVX-512 only at the optimisation levels whose code tools/ct/wide.py accepts. It reads the level of this
//! package: a profile that gives sylvanite-core another one needs --cfg sylvanite_no_avx512.
fn main() {
    let var = |name| std::env::var(name).unwrap_or_default();
    println!("cargo:rerun-if-changed=build.rs");
    if matches!(&*var("OPT_LEVEL"), "2" | "3") && !var("CARGO_ENCODED_RUSTFLAGS").contains("opt-level") {
        println!("cargo:rustc-cfg=sylvanite_wide");
    }
}
