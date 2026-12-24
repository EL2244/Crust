//! The code of potluck/rust as operations for tools/ct. The argument of `ct_open` selects a group.

#[path = "../../../../../tools/ct/ct.rs"]
mod ct;
#[path = "../../../potluck/rust/crates/tf-tcp/src/gcm.rs"]
mod gcm;
mod mpc;
mod ops;
mod primitives;
mod replay;
mod signing;
mod system;

#[unsafe(no_mangle)]
unsafe extern "C" fn ct_open(argument: *const std::ffi::c_char) -> Option<&'static ct::Lib> {
    let (group, mut ops) = (unsafe { ops::group(argument) }, ops::Ops::default());
    match group {
        "primitives" => primitives::add(&mut ops),
        "rounds" => signing::rounds(&mut ops),
        "prover" => signing::prover(&mut ops),
        "fast" => signing::signer(&mut ops, 'f', 8),
        "short" => signing::signer(&mut ops, 's', 32),
        "gates" => mpc::gates(&mut ops),
        "parties" => mpc::parties(&mut ops),
        _ => return None,
    }
    Some(ops.library(c"faest"))
}
