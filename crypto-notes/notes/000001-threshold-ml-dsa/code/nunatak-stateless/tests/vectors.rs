//! Test vectors: from fixed seeds, the key, a nonce piece, the digest of every message of one signing, and the
//! signature in full; then digests of one key generation and of a signing under its keys. WRITE_VECTORS=1 writes the
//! file anew.
mod common;

use common::{CALM, World, drive_keygen, first_coordinator, four_triples, keygen_parties};
use harness::seed::Seeds;
use harness::{Meter, Vectors};
use nunatak_stateless::party::Party;
use nunatak_stateless::pieces::Nonce;

#[test]
fn a_run_from_fixed_seeds_gives_the_stored_values() {
    let mut vectors = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/nunatak-stateless.txt"),
        "The stateless signer for four parties, ML-DSA-65: one signing from Seeds::Fixed(\"nunatak-stateless/vectors\")\n\
         (see tests/vectors.rs), with one nonce and two attempts a session on the plan with two exchanges, then one key\n\
         generation and a signing under its keys.",
    );
    let seeds = Seeds::Fixed("nunatak-stateless/vectors");
    let mut world = World::generate(seeds);
    let mut meter = Meter::new(4).with_transcript();
    vectors.bytes("pk", &world.pk);
    vectors.bytes("key digest", &world.kd);
    let seed: [u8; 32] = seeds.get("piece", 0, 0);
    let piece = Nonce::expand(&seed, &[0; 64], &[0; 64], 0);
    let mut ys = Vec::new();
    for i in 0..piece.y.len() {
        ys.extend_from_slice(&piece.y[i].to_le_bytes());
    }
    vectors.digest("nonce 0 of a zero seed digest and message, Y", &ys);
    vectors.bytes("dithers of that nonce, first 16", &piece.dither[..16]);
    let (signature, _) = world.sign(&mut meter, b"context", b"message", CALM, &four_triples()).unwrap();
    vectors.bytes("transcript", &meter.transcript());
    vectors.bytes("signature", &signature);
    harness::stock::assert_verifies(&world.pk, b"context", b"message", &signature);
    let (purpose, mut parties) = keygen_parties(seeds);
    let mut coordinator = first_coordinator(&purpose);
    let mut meter = Meter::new(4).with_transcript();
    let generated = drive_keygen(&mut meter, &mut coordinator, &mut parties, &mut [None, None, None, None]);
    let published = coordinator.published().unwrap();
    vectors.bytes("key generation, pi", &purpose.digest());
    vectors.bytes("key generation, key digest", &published.kd);
    vectors.bytes("key generation, transcript", &meter.transcript());
    vectors.digest("key generation, pk", &published.ready(&purpose).unwrap());
    for i in 0..4 {
        vectors.digest(&format!("key generation, disk of party {i}"), &parties[i].disk().encode());
        vectors.digest(&format!("key generation, keys of party {i}"), generated.stored[i].as_ref().unwrap());
    }
    vectors.digest("key generation, disk of the coordinator", &coordinator.disk());
    (world.pk, world.kd) = (published.ready(&purpose).unwrap(), published.kd);
    world.parties =
        generated.stored.iter().map(|keys| Party::decode(keys.as_ref().unwrap()).unwrap()).collect();
    let mut meter = Meter::new(4).with_transcript();
    let (signature, _) = world.sign(&mut meter, b"context", b"message", CALM, &four_triples()).unwrap();
    harness::stock::assert_verifies(&world.pk, b"context", b"message", &signature);
    vectors.bytes("key generation, transcript of a signing", &meter.transcript());
    vectors.digest("key generation, signature", &signature);
    vectors.finish();
}
