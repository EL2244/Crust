//! What the backends leave on the stack when they make a key and when they sign.
#![cfg(target_os = "linux")]
#[path = "../../../code/common/ct/tests/support/left.rs"]
mod left;

use chain_scheme::{Backend, Plain, RustCrypto};
use left::left;
use std::hint::black_box;

fn calls<B: Backend>() {
    let (seed, mut key) = ([7; 32], None);
    let made = left(|| key = Some(B::generate(&seed).0));
    let signed = left(|| _ = black_box(B::sign(key.as_ref().unwrap(), b"m")[0]));
    // A part of the signature, which comes by value, lies below the first frames.
    let little = |left: &left::Left| left.short == 0 && left.bytes < 4096;
    assert!(made.wiped() && little(&made) && little(&signed), "{made:?} {signed:?}");
}

#[test]
fn calls_on_secrets_leave_only_their_results() {
    calls::<Plain>();
    calls::<RustCrypto>();
}
