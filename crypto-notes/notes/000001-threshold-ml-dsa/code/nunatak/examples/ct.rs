//! A short run for code/ct.sh: key generation with no trusted party, the import of a stock key, a store, and signing
//! until one signature comes (batches of two attempts as needed). Seeds are secret to Valgrind, and every value
//! that the specification opens goes through ct::open.
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use harness::Meter;
use harness::seed::Seeds;
use nunatak::Roles;
use nunatak::keygen::Share;

fn main() {
    let mut meter = Meter::new(3);
    World::generate(&mut meter, Seeds::Fixed("nunatak/ct-generate")).expect("a key");
    let shares = common::imported(&mut meter, Seeds::Fixed("nunatak/ct-store")).1.expect("shares");
    let stored = ct::watch_stack((0, 110), || shares[1].encode()).expect("a string");
    ct::watch_stack((0, 111), || Share::decode(&stored)).expect("a share");
    let mut world = World::import(Seeds::Fixed("nunatak/ct"));
    let roles = Roles::new(2, 0, 1).expect("roles");
    let signature = world.sign(&mut meter, roles, b"", b"constant time", 1, 2).expect("a signature");
    println!("signed: {} bytes", signature.len());
}
