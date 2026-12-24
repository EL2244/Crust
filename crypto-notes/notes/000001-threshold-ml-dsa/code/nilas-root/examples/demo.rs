//! Two of three parties hold a fixed key with Rime. It certifies a short-lived key of Nilas in an X.509 certificate,
//! and a stock validator that knows the fixed key alone accepts a signature under the short-lived key.
#[path = "../tests/common/mod.rs"]
mod common;

use common::nilas_run::World;
use common::{Format, Rime, Root, validates};
use harness::seed::Seeds;
use harness::{Meter, stock};

fn main() {
    let mut world = World::new(mldsa::Set::MlDsa65, 2, 3, Seeds::Fresh);
    let mut meter = Meter::new(3);
    let mut root = Rime::new(&mut meter, &world.list, 2, 3, Seeds::Fresh).unwrap();
    let mut live = world.keygen(&mut meter, &[0, 2]).unwrap();
    let certificate = root.certify(&mut meter, Format::X509, &live.certificate, &live.certificate).unwrap();
    println!("The root certified a new key in an X.509 certificate of {} bytes.", certificate.len());
    let signature = world.sign(&mut meter, &mut live, b"", b"hello").unwrap();
    stock::assert_verifies(live.key.public_key(), b"", b"hello", &signature);
    assert!(validates(&root.public_key(), &certificate, 150, b"hello", &signature));
    println!("A stock path validator accepts the certificate, and a signature under its key.");
}
