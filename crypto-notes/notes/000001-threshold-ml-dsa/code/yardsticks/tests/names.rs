//! A registration that does not decode names its own place.
use yardsticks::Error;
use yardsticks::bls::{MinPk, MinSig, Registry, Signer, Sums};

fn undecodable<V: Sums>() {
    let registrations: Vec<_> = (0..3).map(|i| Signer::<V>::new(&[i; 32]).registration()).collect();
    for place in 0..3 {
        let (mut key, mut proof) = (registrations.clone(), registrations.clone());
        key[place].0.pop();
        proof[place].1.pop();
        for changed in [key, proof] {
            let named = Err(Error::Cheater(place as u16 + 1));
            assert_eq!(Registry::<V>::new(&changed, &[0; 32]).map(|_| ()), named);
        }
    }
}

#[test]
fn a_key_or_proof_that_does_not_decode_names_its_party() {
    undecodable::<MinSig>();
    undecodable::<MinPk>();
}
