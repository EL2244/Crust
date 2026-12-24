//! Each yardstick at 2 of 3, from fresh keys to an outside verifier.

#[path = "../tests/common/mod.rs"]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use yardsticks::bls::MinSig;

fn main() {
    let frost = common::frost(&mut Meter::new(3), 2, 3, 1, Seeds::Fresh).unwrap();
    println!("FROST: an Ed25519 verifier accepts {} bytes.", frost.signature.len());
    let threshold = common::bls_threshold::<MinSig>(&mut Meter::new(3), 2, 3, 1, Seeds::Fresh).unwrap();
    println!("Threshold BLS: the signature has {} bytes.", threshold.signature.len());
    let (aggregate, _) = common::bls_aggregate::<MinSig>(&mut Meter::new(3), 2, 3, 1, Seeds::Fresh).unwrap();
    println!("Aggregate BLS: the certificate has {} bytes.", aggregate.signature.len());
    let list = common::list(&mut Meter::new(3), 2, 3, 1, Seeds::Fresh).unwrap();
    println!("A list of ML-DSA-65 signatures: the certificate has {} bytes.", list.signature.len());
}
