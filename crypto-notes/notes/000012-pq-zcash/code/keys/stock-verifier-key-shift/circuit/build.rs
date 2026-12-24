//! Both circuits extend shared modules through their private helpers, so those two files are included as text.
use std::{env, fs};
fn main() {
    let out = env::var("OUT_DIR").unwrap();
    for (from, to) in [
        ("../../../shared/signature-rows/mldsa/src/butterfly.rs", "butterfly.rs"),
        ("../../../shared/blake3-proof/prover/src/product_rows.rs", "product_rows.rs"),
    ] {
        println!("cargo:rerun-if-changed={from}");
        let text = fs::read_to_string(from).unwrap().replace("//!", "//").replace("use crate::", "use prover::");
        fs::write(format!("{out}/{to}"), text).unwrap();
    }
}
