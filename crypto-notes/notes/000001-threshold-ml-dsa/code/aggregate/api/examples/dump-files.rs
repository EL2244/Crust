//! Writes the prefix and the packed term list of each pin of the module form, as the accessors of the verifier give them, under the names that
//! lean/ties/test/aggregate-unpack-run.sh reads. The argument names the folder.
use aggregate_verify::prover;

fn main() {
    let folder = std::path::PathBuf::from(std::env::args().nth(1).expect("a folder"));
    std::fs::create_dir_all(&folder).unwrap();
    for p in prover::pins_module() {
        std::fs::write(folder.join(format!("{}.prefix", p.class)), p.pin.prefix()).unwrap();
        std::fs::write(folder.join(format!("{}.packed", p.class)), p.pin.terms()).unwrap();
    }
}
