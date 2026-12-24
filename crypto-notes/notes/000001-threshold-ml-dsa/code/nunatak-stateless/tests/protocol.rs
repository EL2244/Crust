//! End to end: four parties sign, and the signature is the one that the definition fixes.
mod common;

use common::{CALM, World, four_triples};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::link::formatted;
use nunatak_stateless::reference;

#[test]
fn four_parties_sign_and_the_signature_is_the_one_in_the_clear() {
    let mut world = World::generate(Seeds::Run(1));
    let mut meter = Meter::new(4);
    let (sig, counts) = world.sign(&mut meter, b"", b"one", CALM, &four_triples()).expect("a signature");
    harness::stock::assert_verifies(&world.pk, b"", b"one", &sig);
    let keys = [0, 1, 2, 3].map(|i| nunatak_stateless::keys::Keys::decode(&world.stored[i]).unwrap());
    let (clear, _, _) =
        reference::sign_in_clear(&keys, &formatted(b"", b"one").unwrap()).expect("in the clear");
    assert_eq!(sig, clear);
    assert_eq!(counts.failed_triples, 0);
    // Parties that keep their sessions in memory are never sent a whole session again.
    assert_eq!(counts.replays, 0);
}
