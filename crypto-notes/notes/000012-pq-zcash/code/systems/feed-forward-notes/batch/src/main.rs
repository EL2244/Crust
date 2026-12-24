//! A prototype of the batch ledger of feed-forward notes.

mod aggregator;
mod bench;
#[allow(dead_code)]
#[path = "../../../../shared/blake3-lanes/compress.rs"]
mod compress;
mod field;
mod note;
mod oracle;
mod params;
mod relation;
mod seed_tree;
mod sigma;
mod signature;
mod table;
mod tests;
mod transcript;
mod validator;
mod wallet;
mod wire;
mod world;

/// With no arguments, runs the tests and exits with 1 if one fails. Otherwise see bench::run.
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() { std::process::exit(!tests::all() as i32) } else { bench::run(&args) }
}
