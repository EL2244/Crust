//! The verdicts on signatures made in Lean and Python for rare paths of the verifier.

#[path = "../../tf-core/tests/support/vectors.rs"]
mod vectors;

use faest::{Params, PublicKey, Scheme, Variant};
use vectors::{for_each, unhex};

#[test]
fn verdicts() {
    for_each("lean_faest", |fields| {
        let scheme = Scheme { params: *Params::from_name(fields[1]).unwrap(), variant: Variant::V3 };
        let [key, message, signature] = [3, 4, 5].map(|i| unhex(fields[i]));
        let key = PublicKey::from_bytes(scheme, &key.try_into().unwrap());
        assert_eq!(key.verify(&message, &signature), fields[2] == "1", "{:?}", &fields[..5]);
    });
}
