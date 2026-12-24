//! The memory and the time of Derive at category 3.
include!("../../flat-verify/tests/kit/name.rs");
#[path = "../../flat-verify/examples/support/derive.rs"]
mod derive;

fn main() {
    derive::main()
}
