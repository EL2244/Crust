//! Key generation of majority Moulin in one process with fixed seeds, for tests and benchmarks alone.

use crate::moulin::MoulinRoot;
use chain_core::Digest;
use moulin_majority::Step;
use moulin_majority::committee::Share;
use moulin_majority::coordinator::{Keying, Turn};
use moulin_majority::ext::kem_key;
use moulin_majority::keygen::KeyGen;

fn seed(party: usize, run: u8, k: u8) -> [u8; 64] {
    let mut seed = [k; 64];
    (seed[0], seed[1]) = (party as u8, run);
    seed
}

/// Parts for all machines. The first `first` hold shares of a fresh key.
pub fn launch(ids: &[Digest], first: usize, packs: bool) -> Vec<MoulinRoot> {
    let (key, shares) = ceremony(ids, first);
    let part = |i| MoulinRoot::new(key.clone(), packs, &seed(i, 0, 8), Box::new(|_| ()));
    let mut parts: Vec<_> = (0..ids.len()).map(part).collect();
    for (part, (share, kem)) in parts.iter_mut().zip(shares) {
        part.launch(&ids[..first], &ids[usize::from(share.index) - 1], share, &kem)
            .expect("the share is one of the key");
    }
    parts
}

/// The key, and the share and the seed of the encapsulation key of each of the first `first` machines.
pub fn ceremony(ids: &[Digest], first: usize) -> (Vec<u8>, Vec<(Share, [u8; 64])>) {
    let kems: Vec<[u8; 64]> = (0..first).map(|i| seed(i, 0, 9)).collect();
    let keys: Vec<Vec<u8>> = kems.iter().map(kem_key).collect();
    let committee = MoulinRoot::first_committee(&ids[..first], &keys).unwrap();
    'run: for run in 0.. {
        let (mut desk, task) = Keying::keygen(&committee);
        let start = |i| KeyGen::start(&committee, &kems[i], &task, &[0, 1].map(|k| seed(i, run, k))).unwrap();
        let (mut parties, first_messages): (Vec<_>, Vec<_>) = (0..first).map(start).unzip();
        let mut messages: Vec<_> = first_messages.into_iter().map(Some).collect();
        let mut shares = Vec::new();
        for round in 0.. {
            match desk.round(&messages) {
                Ok(Turn::Reply(reply)) => {
                    for (i, party) in parties.iter_mut().enumerate() {
                        messages[i] = match party.round(&reply.to(i), &seed(i, run, 10 + round)) {
                            Ok(Step::Send(message)) => Some(message),
                            Ok(Step::Done(share, message)) => {
                                shares.push(share);
                                Some(message)
                            }
                            Err(_) => continue 'run,
                        };
                    }
                }
                Ok(Turn::Done(shared, _)) => {
                    return (shared.key.bytes().to_vec(), shares.into_iter().zip(kems).collect());
                }
                Err(_) => continue 'run,
            }
        }
    }
    unreachable!("the loop returns")
}
