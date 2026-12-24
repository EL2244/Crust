//! Digests stock signatures, and reads one of them back out of the digest with the trapdoor of the proof.
use aggregate_digest::*;
use harness::seed::fresh;
use harness::stock::{self, Set, Signer};

const SIGNERS: usize = 32;
const TARGET: usize = 11;

fn main() {
    // Each signer signs its own message with a public ML-DSA-65 crate.
    let signers: Vec<_> = (0..SIGNERS).map(|_| Signer::from_seed(Set::MlDsa65, &fresh())).collect();
    let keys: Vec<_> = signers.iter().map(Signer::public_key).collect();
    let messages: Vec<_> = (0..SIGNERS).map(|j| format!("message {j}").into_bytes()).collect();
    let digits: Vec<_> = (0..SIGNERS).map(|j| pack(&signers[j].sign(b"", &messages[j])).unwrap()).collect();

    // In the real scheme each matrix comes from the hash of the key's address.
    let mut sum = Sum::zero();
    for j in 0..SIGNERS {
        sum.add(&matrix_of(&stream(&address(&keys[j]))).unwrap(), &digits[j]);
    }
    assert_eq!(sum.round().to_bytes().len(), 82176);
    println!("{SIGNERS} signatures of 3,309 bytes have a digest of 82,176 bytes");

    // The proof programs the hash: each stream now gives G' = K G + E, with a mark at the target key.
    let trapdoor = Trapdoor::from_coins(&fresh());
    let programmed = |j: usize| {
        let mut x = stream(&address(&keys[j]));
        let mut m = matrix_of(&x).unwrap();
        trapdoor.encrypt(&mut m, &fresh(), j == TARGET);
        plant(&mut x, &m);
        x
    };
    // The aggregator runs the same code on the programmed streams.
    let matrices: Vec<_> = (0..SIGNERS).map(|j| matrix_of(&programmed(j)).unwrap()).collect();
    let mut sum = Sum::zero();
    for j in 0..SIGNERS {
        sum.add(&matrices[j], &digits[j]);
    }
    let digest = sum.round();
    assert!(is_opening(&matrices, &digits, &digest));

    // The proof sees the digest and the public matrices, and no signature.
    let formatted = [&[0, 0], &messages[TARGET][..]].concat();
    let decoded = trapdoor.extract(&matrices, TARGET, &digest).unwrap();
    let signature = unpack(&keys[TARGET], &formatted, &decoded).unwrap();
    stock::assert_verifies(&keys[TARGET], b"", &messages[TARGET], &signature);
    println!("the trapdoor decodes the signature of key {TARGET}, and three stock verifiers accept it");
    assert!(trapdoor.extract(&matrices, TARGET + 1, &digest).is_none());
    assert!(Trapdoor::from_coins(&fresh()).extract(&matrices, TARGET, &digest).is_none());
    println!("it opens no other key, and another trapdoor opens none");
}
