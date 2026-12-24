//! Fixed values, so that another implementation can be compared.
mod common;
use aggregate_digest::*;
use common::*;
use harness::Vectors;
use harness::seed::fixed;
use harness::stock::{Set, Signer};

fn bytes(x: &Digits) -> Vec<u8> {
    x.iter().flatten().flat_map(|d| d.to_le_bytes()).collect()
}

#[test]
fn vectors() {
    let head = "The extractable digest on four signatures. Long values are pinned by the first 32 bytes of their\n\
        SHAKE256 hash. Digits are 16-bit words, low byte first, digit 0 first. A message is M, and the\n\
        context is empty, so M' is two zero bytes and then M. The coins give K and\n\
        each E, and the marked digest covers all four keys, each with G from its own stream.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/digest.txt"), head);
    let all: Vec<_> = (0..4).map(Signed::new).collect();
    let mut sum = Sum::zero();
    for (j, s) in all.iter().enumerate() {
        v.bytes(&format!("pk {j}"), &s.pk);
        v.bytes(&format!("message {j}"), &s.message);
        v.bytes(&format!("signature {j}"), &s.sig);
        v.bytes(&format!("address {j}"), &address(&s.pk));
        v.digest(&format!("stream {j}"), &s.stream());
        v.digest(&format!("digits {j}"), &bytes(&s.digits()));
        sum.add(&matrix_of(&s.stream()).unwrap(), &s.digits());
        v.digest(&format!("digest of 0 to {j}"), &sum.round().to_bytes());
    }
    v.bytes("first 96 words of the digest", &sum.round().to_bytes()[..768]);
    let zero = address(&Signer::from_seed(Set::MlDsa65, &[0; 32]).public_key());
    v.bytes("address of the key from 32 zero bytes", &zero);
    v.bytes("first 12 bytes of its stream", &stream(&zero)[..12]);
    v.bytes("coins of K", &fixed::<2048>("digest/trapdoor", 0));
    for j in 0..4 {
        v.bytes(&format!("coins of E {j}"), &fixed::<1536>("digest/error", j));
    }
    let k = trapdoor(0);
    let (digest, matrices) = planted_digest(&k, &all, 2);
    v.digest("digest with index 2 marked", &digest.to_bytes());
    v.digest("decoded digits", &bytes(&k.decode(&matrices, &digest)));
    v.finish();
}
