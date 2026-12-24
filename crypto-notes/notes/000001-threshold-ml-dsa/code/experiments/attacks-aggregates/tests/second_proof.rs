//! A holder of the signatures proves again at category 3, under another value of the prover's counter.
use flat_prove_203::{Prover, Signature, Votes};
use flat_verify_203::statement::formatted;
use flat_verify_203::{Held, Kind, Messages, Serial};
use harness::seed::Seeds;
use harness::stock::{Set, Signer};

#[test]
fn one_set_of_signatures_has_two_objects() {
    let prover = Prover::default();
    for (kind, name) in [(Kind::Whole, "whole"), (Kind::Half, "half")] {
        let signer = |i| Signer::from_seed(Set::MlDsa65, &Seeds::Fixed(name).get("key", i, 0));
        let keys: Vec<[u8; 1952]> = (0..12).map(|i| signer(i).public_key().try_into().unwrap()).collect();
        let (held, indices) = (Held::hold(&keys, &Serial).unwrap(), [0, 1, 2, 4, 5, 6, 8, 9, 10]);
        let signed: Vec<Signature> =
            indices.iter().map(|i| signer(*i).sign(b"flat", b"a block").try_into().unwrap()).collect();
        let (message, signatures) =
            (formatted(b"flat", b"a block").unwrap(), signed.iter().collect::<Vec<_>>());
        let messages = Messages::One(&message);
        let votes = Votes { keys: &keys, held: &held, indices: &indices, messages, signatures: &signatures };
        let pin = flat_verify_203::pins::pin(kind, indices.len()).unwrap();
        let [first, again, second] =
            [0, 0, 1].map(|c| prover.attempt(&pin, votes, votes, c, &|_| ()).unwrap());
        let check = |x: &[u8]| flat_verify_203::verify(kind, &held, messages, x, &Serial);
        let apart = first.iter().zip(&second).filter(|(a, b)| a != b).count();
        println!(
            "flat, {name}, 9 signers: two accepted objects of {} and {} bytes, apart in {apart}",
            first.len(),
            second.len()
        );
        assert_eq!([check(&first), check(&second)], [Ok(indices.to_vec()), Ok(indices.to_vec())]);
        assert_ne!(first, second);
        assert_eq!(first, again, "the control: the same counter gives the same bytes");
    }
}
