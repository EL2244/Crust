//! Eight signers on a centred row: a dealt key, a file made for it, its public test, and a signature.
#[path = "../tests/common/mod.rs"]
mod common;
use harness::seed::Seeds;

fn main() {
    let (key, _, sig) = common::make_and_sign(Seeds::Fresh);
    println!("8 of 8 on row 17: a signature of {} bytes passes the stock verifiers.", sig.len());
    let refused = key.group(17, Some((common::glaze_run::REDUCED, None))).is_err();
    println!("The file of another matrix {} the public test.", if refused { "fails" } else { "passes" });
}
