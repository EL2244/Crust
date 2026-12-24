//! Runs the cells that the arguments name. README.md lists them.

fn main() {
    let words: Vec<String> = std::env::args().skip(1).collect();
    chain_sim::report::command(&words).iter().for_each(harness::Row::print);
}
