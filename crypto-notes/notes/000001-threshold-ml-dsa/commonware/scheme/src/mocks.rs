//! Fixtures for tests and benchmarks.

use crate::{Backend, Party, VoteKey, VoteSecret, Voters, aggregation, simplex};
use chain_core::hash;
use commonware_cryptography::{
    certificate::mocks::Fixture,
    ed25519::{PublicKey, certificate::mocks::participants},
};
use commonware_utils::ordered::Map;
use rand_core::CryptoRng;

/// Parties for `n` validators with Ed25519 identities and fresh vote keys, under a domain made from
/// `namespace`. The secrets are in the order of the participants.
pub fn parties<B: Backend, R: CryptoRng>(
    rng: &mut R,
    namespace: &[u8],
    n: u32,
) -> (Fixture<Party<PublicKey, B>>, Vec<VoteSecret<B>>) {
    let identities = participants(rng, n);
    let secrets: Vec<VoteSecret<B>> = (0..n)
        .map(|_| {
            let mut seed = [0u8; 32];
            rng.fill_bytes(&mut seed);
            VoteSecret::from_seed(&seed)
        })
        .collect();
    let keys: Vec<VoteKey> = secrets.iter().map(|s| s.public().clone()).collect();
    let members = Map::from_parts(identities.keys().clone(), keys).expect("one key for each identity");
    let voters = Voters::new(hash::data(namespace), &members).expect("identities differ");
    let schemes = identities
        .iter()
        .zip(&secrets)
        .map(|(who, secret)| Party::signer(voters.clone(), who, secret.clone()).expect("the key is listed"))
        .collect();
    let fixture = Fixture {
        participants: identities.iter().cloned().collect(),
        private_keys: identities.values().to_vec(),
        schemes,
        verifier: Party::verifier(voters),
    };
    (fixture, secrets)
}

/// The same fixture with each party wrapped.
pub fn wrap<S, T>(fixture: Fixture<S>, f: impl Fn(S) -> T) -> Fixture<T> {
    Fixture {
        participants: fixture.participants,
        private_keys: fixture.private_keys,
        schemes: fixture.schemes.into_iter().map(&f).collect(),
        verifier: f(fixture.verifier),
    }
}

/// A fixture for Simplex, in the form of Commonware's own.
pub fn simplex<B: Backend, R: CryptoRng>(
    rng: &mut R,
    namespace: &[u8],
    n: u32,
) -> Fixture<simplex::Scheme<PublicKey, B>> {
    wrap(parties(rng, namespace, n).0, simplex::Scheme::new)
}

/// A fixture for the aggregation engine.
pub fn aggregation<B: Backend, R: CryptoRng>(
    rng: &mut R,
    namespace: &[u8],
    n: u32,
    purpose: aggregation::Purpose,
) -> Fixture<aggregation::Scheme<PublicKey, B>> {
    wrap(parties(rng, namespace, n).0, |party| aggregation::Scheme::new(party, purpose))
}
