//! Three of five parties make a key, vouch for it and sign. A verifier with the member list checks the certificate
//! once, and stock verifiers accept the signature.
#[path = "../tests/common/mod.rs"]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use nilas::certificate::check;
use nilas::list::List;

fn main() {
    let mut world = common::World::new(mldsa::Set::MlDsa65, 3, 5, Seeds::Fresh);
    let mut meter = Meter::new(5);
    let mut live = world.keygen(&mut meter, &[0, 2, 4]).unwrap();
    println!("Parties 1, 3 and 5 made a key, with a certificate of {} bytes.", live.certificate.len());
    let signature = world.sign(&mut meter, &mut live, b"", b"hello").unwrap();
    println!("Three stock ML-DSA-65 verifiers accept their signature of {} bytes.", signature.len());
    let key = check(&List::decode(&world.list).unwrap(), &live.certificate).unwrap();
    assert!(key.verify(150, b"", b"hello", &signature));
    assert!(!key.verify(201, b"", b"hello", &signature));
    println!("A holder of the member list takes it inside the key's window of dates, and not after.");
}
