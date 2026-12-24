//! Checks a published object, then the same object under another message.
include!("../tests/kit/name.rs");
#[path = "../tests/kit/mod.rs"]
mod kit;

use flat_verify::Serial;
use kit::*;

fn main() {
    let name = SETS[0].1;
    let v = published(SETS[0]);
    let signers = v.verifier.check(&v.message, &v.object, &Serial).unwrap();
    println!("{name}: {} bytes show that {} of {} keys signed", v.object.len(), signers.len(), v.keys.len());
    let refusal = v.verifier.check(&message(b"another"), &v.object, &Serial).unwrap_err();
    println!("under another message, whose transcript differs: {refusal:?}");
}
