//! Test vectors. A stock key from Seeds::Fixed("nunatak/vectors") is imported, and the parties sign "message" under the
//! context "context" with roles (dealer 2, signers 0 and 1), one attempt at a time over batches of four attempts, with
//! the clocks that tests/common gives. The file holds the public key, the digest of the values xi of nonce 0 of a
//! piece under the seed "pair" 0 and a zero sid (as 4-byte words), the meter's digest of every message of the batches
//! and of signing (harness::Meter::transcript, which frames each message with its phase, direction, step, party and
//! length; the import's messages are not in it), and the signature in full. Then the same parties sign "opened 0",
//! "opened 1" and so on two attempts at a time, until E2 has skipped an opened attempt after a release, and the file
//! holds the count of these messages, the digest of their batches and signing, and the digest of the last signature.
//! WRITE_VECTORS=1 writes the file anew.
mod common;

use common::World;
use common::links::Links;
use harness::seed::Seeds;
use harness::{Meter, Phase, Vectors};
use nunatak::Roles;
use nunatak::keygen::{Share, split};
use nunatak::pieces::NoncePiece;
use std::cell::Cell;
use std::rc::Rc;

/// Whether E2's reply in signing releases one attempt and skips another: two items after the first byte and the
/// count, of the kinds 4 (release, 7004 bytes) and 6 (skip, 32 bytes), each after its kind, position and length.
fn skips(reply: &[u8]) -> bool {
    reply.len() == 5 + 9 + 7004 + 9 + 32 && reply[5] == 4 && reply[5 + 9 + 7004] == 6
}

/// Signs "opened 0", "opened 1" and so on in sets of two attempts until a reply of E2 skips an attempt. It gives the
/// count of messages, the meter's digest and the last signature.
fn in_pairs_until_a_skip(world: &mut World, roles: Roles) -> (u32, Vec<u8>, Vec<u8>) {
    let mut meter = Meter::new(3).with_transcript();
    let skipped = Rc::new(Cell::new(false));
    let seen = skipped.clone();
    meter.tamper(move |hop, m| {
        seen.set(seen.get() | (hop.phase == Phase::Online && hop.from_party && skips(&m)));
        Some(m)
    });
    let mut count = 0;
    loop {
        let message = format!("opened {count}");
        let signature = world.sign(&mut meter, roles, b"context", message.as_bytes(), 2, 4).unwrap();
        count += 1;
        if skipped.get() {
            return (count, meter.transcript().to_vec(), signature);
        }
        assert!(count < 200, "no skip in 200 signatures");
    }
}

#[test]
fn a_run_from_fixed_seeds_gives_the_stored_values() {
    let mut vectors = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/nunatak.txt"),
        "Nunatak, 2 of 3, ML-DSA-65: one run from Seeds::Fixed(\"nunatak/vectors\") (see tests/vectors.rs).",
    );
    let seeds = Seeds::Fixed("nunatak/vectors");
    let mut world = World::import(seeds);
    let mut meter = Meter::new(3).with_transcript();
    let roles = Roles::new(2, 0, 1).unwrap();
    vectors.bytes("pk", &world.pk);
    let signature = world.sign(&mut meter, roles, b"context", b"message", 1, 4).unwrap();
    let key: [u8; 32] = seeds.get("pair", 0, 0);
    vectors.digest(
        "nonce 0 of piece 0 in a zero batch",
        &NoncePiece::expand(&key, &[0; 64], 0).xi().iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>(),
    );
    vectors.bytes("transcript", &meter.transcript());
    vectors.bytes("signature", &signature);
    harness::stock::assert_verifies(&world.pk, b"context", b"message", &signature);
    let (count, transcript, last) = in_pairs_until_a_skip(&mut world, roles);
    vectors.bytes("messages signed two attempts at a time", &count.to_le_bytes());
    vectors.bytes("transcript two attempts at a time", &transcript);
    vectors.digest("last signature two attempts at a time", &last);
    vectors.finish();
}

/// The split of the import in the vectors of key generation: the last 64 bytes for each party, which are the digest of
/// its number and all bytes before them. WRITE_VECTORS=1 writes the file anew.
#[test]
fn a_split_from_fixed_seeds_gives_the_stored_values() {
    let mut vectors = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/split.txt"),
        "Nunatak, 2 of 3, ML-DSA-65: the split of a stock key from Seeds::Fixed(\"nunatak/keygen-vectors\") (see tests/vectors.rs).",
    );
    let (seeds, mut pk, mut sk) = (Seeds::Fixed("nunatak/keygen-vectors"), vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(mldsa::Set::MlDsa65, &seeds.get("key", 0, 0), &mut pk, &mut sk));
    let dealt = split(&sk, &seeds.get("split", 0, 0), &Links::unsigned(seeds).keys).unwrap();
    for (i, bytes) in dealt.iter().enumerate() {
        vectors.bytes(&format!("last 64 of the bytes for party {i}"), &bytes[bytes.len() - 64..]);
    }
    vectors.finish();
}

/// The bytes of a share that its digest covers: the party's number (one byte), the pair keys, the pieces at four bytes
/// a value (s1 then s2 of each), pk, t0 at four bytes a value, the salts and the seal.
fn share_bytes(share: &Share) -> Vec<u8> {
    let mut out = vec![share.party() as u8];
    for key in share.keys() {
        out.extend_from_slice(key);
    }
    for j in 0..3 {
        for x in share.s1()[j].iter().chain(share.s2()[j].iter()) {
            out.extend_from_slice(&x.to_le_bytes());
        }
    }
    out.extend_from_slice(share.pk());
    for x in share.t0() {
        out.extend_from_slice(&x.to_le_bytes());
    }
    for salt in share.salts() {
        out.extend_from_slice(salt);
    }
    out.extend_from_slice(share.seal());
    out
}

/// Key generation in roles (dealer 2, signers 0 and 1) and the import of a stock key, from
/// Seeds::Fixed("nunatak/keygen-vectors") as tests/common gives them, on unsigned links: the meter's digest of each
/// run's messages (the split's bytes are not among them), the generated public key, and a digest of each party's
/// share. WRITE_VECTORS=1 writes the file anew.
#[test]
fn key_generation_and_import_from_fixed_seeds_give_the_stored_values() {
    let mut vectors = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/keygen.txt"),
        "Nunatak, 2 of 3, ML-DSA-65: key generation and import from Seeds::Fixed(\"nunatak/keygen-vectors\") (see tests/vectors.rs).",
    );
    let seeds = Seeds::Fixed("nunatak/keygen-vectors");
    let mut meter = Meter::new(3).with_transcript();
    let shares = common::generated(&mut meter, seeds, &Links::unsigned(seeds)).unwrap();
    vectors.bytes("generation transcript", &meter.transcript());
    vectors.bytes("generation pk", shares[0].pk());
    for (i, share) in shares.iter().enumerate() {
        vectors.digest(&format!("generation share {i}"), &share_bytes(share));
    }
    let mut meter = Meter::new(3).with_transcript();
    let (pk, shares) = common::imported(&mut meter, seeds);
    let shares = shares.unwrap();
    assert_eq!(shares[0].pk(), pk);
    vectors.bytes("import transcript", &meter.transcript());
    for (i, share) in shares.iter().enumerate() {
        vectors.digest(&format!("import share {i}"), &share_bytes(share));
    }
    vectors.finish();
}
