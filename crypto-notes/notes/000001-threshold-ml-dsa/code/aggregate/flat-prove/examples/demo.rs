//! Makes 64 keys with a public ML-DSA crate, lets 43 of them sign, and aggregates the signatures in each form.
include!("../tests/kit/name.rs");
#[path = "../tests/kit/mod.rs"]
mod kit;

use flat_verify::Serial;
use harness::seed::Seeds;
use kit::*;

fn main() {
    let run = u64::from_le_bytes(harness::seed::fresh());
    let v = Signed::new(Seeds::Run(run), 43, 64, b"a block");
    for (i, signature) in v.indices.iter().zip(&v.signatures) {
        harness::stock::assert_verifies(&v.keys[*i], CONTEXT, b"a block", signature)
    }
    println!("43 signatures: {} bytes", v.signatures.as_flattened().len());
    for (form, name, _) in FORMS {
        // Keys of the half form serve no other form.
        let v = if name == "half" { Signed::new(Seeds::Run(!run), 43, 64, b"a block") } else { v.clone() };
        let setup = Setup::new(form, &v.keys);
        let object = setup.aggregate(&v).unwrap();
        assert_eq!(setup.check(&v.message, &object, &Serial), Ok(v.indices.clone()));
        let refusal = setup.check(&message(b"another block"), &object, &Serial).unwrap_err();
        println!("{name}: {} bytes, accepted; under another message: {refusal:?}", object.len());
    }
}
