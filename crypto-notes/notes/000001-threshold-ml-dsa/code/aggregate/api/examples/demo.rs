//! 67 of 100 signers sign with a stock library, and one aggregate stands for their signatures.
#[path = "../tests/common/mod.rs"]
mod common;

use aggregate::two_layer::{
    Aggregator, ParameterSet, Prover, check_signature, load_for, open, register, verify,
};
use aggregate::{Message, Need, Salt};
use common::{Threads, list, threads};
use harness::seed::fresh;
use harness::stock::{Set, Signer};

fn main() {
    let signers: Vec<_> = (0..100).map(|_| Signer::from_seed(Set::MlDsa65, &fresh())).collect();
    let keys = register(&list(&signers), Salt::Drawn(fresh()), &Threads).unwrap();
    let (header, id) = (keys.header().to_bytes(), keys.header().id());
    println!("registered 100 keys: a header of {} bytes", header.len());

    let message = Message::new(b"demo", b"block 7").unwrap();
    let check =
        |i: usize| check_signature(&keys, &message, i as u32, &signers[i].sign(b"demo", b"block 7")).unwrap();
    let signatures: Vec<_> = (0..67).map(check).collect();
    let inner = Prover::new(&keys, threads()).unwrap().prove_inner(&signatures).unwrap();
    println!("67 signatures of 3,309 bytes give an inner proof of {} bytes", inner.len());

    let aggregator = Aggregator::new(keys.header(), threads()).unwrap();
    let checked = aggregator.check_inner(&message, &inner).unwrap();
    let aggregate = aggregator.aggregate(&[(&checked, 0)], ParameterSet::Small).unwrap();

    // The verifier holds the identifier, and no key.
    let header = open(&header, &id).unwrap();
    let systems = load_for(&header);
    let signed = verify(&systems, &header, &message, &aggregate, Need::MoreThan(2, 3)).unwrap();
    println!("an aggregate of {} bytes shows {} signers", aggregate.len(), signed.indices().count());
    let other = Message::new(b"demo", b"block 8").unwrap();
    println!(
        "on another message: {:?}",
        verify(&systems, &header, &other, &aggregate, Need::MoreThan(2, 3)).unwrap_err()
    );
}
