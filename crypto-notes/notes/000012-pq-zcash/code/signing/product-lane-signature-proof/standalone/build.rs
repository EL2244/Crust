//! The build digest of Section G: a hash of the sources that fix the order of nonces and the layout of the random values.
use tiny_keccak::{Hasher, Shake};
fn main() {
    let mut h = Shake::v256();
    for dir in ["src", "../../../shared/blake3-proof/prover/src", "../../../shared/signature-rows/mldsa/src"] {
        println!("cargo:rerun-if-changed={dir}");
        let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_file()).collect();
        files.sort();
        for f in files { let b = std::fs::read(f).unwrap(); h.update(&(b.len() as u64).to_le_bytes()); h.update(&b); }
    }
    let mut o = [0; 32]; h.finalize(&mut o);
    std::fs::write(std::env::var("OUT_DIR").unwrap() + "/build_digest", o).unwrap();
}
