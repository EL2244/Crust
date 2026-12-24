//! Vectors of the pair's formats, with a second list as the side half.

use chain_scheme::{Digest48, Party, Plain, VoteSecret, Voters, simplex::Scheme as Lists};
use chain_seeded::Pair;
use commonware_codec::Encode;
use commonware_consensus::{
    simplex::types::{Proposal, Subject},
    types::{Epoch, Round, View},
};
use commonware_cryptography::{Signer, certificate::Scheme, ed25519};
use commonware_parallel::Sequential;
use commonware_utils::{
    non_empty,
    ordered::{Map, Set},
};
use harness::vectors::Vectors;

#[test]
fn formats() {
    let head = "Four validators in the order of their identities. Both halves are lists. Key i is ML-DSA-65 from 32\n\
                bytes i + 1 in the main half and from 32 bytes i + 5 in the side half, and the domains are 48 bytes 7\n\
                and 48 bytes 8. The first three validators finalize view 9 of epoch 2 on view 8, with a payload of\n\
                48 bytes 5. Identities are inputs. Votes and certificates are given by 32 bytes of SHAKE256.";
    let mut vectors = Vectors::open("vectors/formats.txt", head);
    let ids = Set::from_iter_dedup((0..4).map(|i| ed25519::PrivateKey::from_seed(i).public_key()));
    vectors.bytes("identities", &ids.encode());
    let half = |first: u8, domain: u8| {
        let secrets: Vec<_> = (first..first + 4).map(|i| VoteSecret::<Plain>::from_seed(&[i; 32])).collect();
        let listed = ids.iter().cloned().zip(secrets.iter().map(|s| s.public().clone()));
        let voters = Voters::new([domain; 48], &Map::from_iter_dedup(listed)).unwrap();
        let signers = ids.iter().zip(secrets).map(|(id, s)| Party::signer(voters.clone(), id, s).unwrap());
        signers.map(Lists::new).collect::<Vec<_>>()
    };
    let pairs = half(1, 7).into_iter().zip(half(5, 8)).take(3);
    let signers: Vec<_> = pairs.map(|(main, side)| Pair::new(main, side).unwrap()).collect();

    let proposal = Proposal::new(Round::new(Epoch::new(2), View::new(9)), View::new(8), Digest48([5; 48]));
    let subject = Subject::Finalize { proposal: &proposal };
    let votes: Vec<_> = signers.iter().map(|s| s.sign::<Digest48>(subject).unwrap()).collect();
    vectors.digest("vote 0", &votes[0].signature.encode());
    let certificate = signers[0].assemble(non_empty![@votes], &Sequential).unwrap();
    vectors.digest("certificate", &certificate.encode());
    vectors.digest("side half of the certificate", &certificate.side.encode());
    vectors.digest("main half of the certificate", &certificate.main.encode());
    vectors.finish();
}
