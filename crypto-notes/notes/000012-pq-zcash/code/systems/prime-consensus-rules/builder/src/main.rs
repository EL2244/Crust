//! usage: prime-builder sizes | epoch | chain, aged or refused [matrices | proofs]

use prime_builder::*;
use prover::Mode;

fn main() {
    std::thread::Builder::new().stack_size(256 << 20).spawn(run).unwrap().join().unwrap()
}

fn run() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mode = match args.get(1).map(|s| s.as_str()) {
        Some("matrices") => Mode::Matrices,
        Some("proofs") => Mode::Proofs,
        _ => Mode::Relations,
    };
    match args.first().map(|s| s.as_str()) {
        Some("sizes") => sizes::main(),
        Some("epoch") => epoch::main(),
        Some("refused") => refused::main(mode),
        Some("aged") => aged::main(mode),
        Some("chain") => honest::main(mode),
        _ => eprintln!("sizes | epoch | chain, aged or refused [matrices | proofs]"),
    }
}
