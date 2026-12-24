//! prime-rows chain | files DIR [NAME..] | edge | places
use prime_rows::*;
fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("chain") => chain::main(),
        Some("files") => files::main(),
        Some("places") => checks::main(),
        Some("edge") => edge::main(),
        _ => eprintln!("chain | files DIR [NAME..] | edge | places"),
    }
}
