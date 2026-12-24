//! A small run for the check on secrets (ct.sh): roots, releases, message and fresh bytes are secret.
#[path = "../tests/common/mod.rs"]
mod common;
use common::View;
use harness::seed::Seeds;
use harness::stock::{Set, Signer};
use own_key_timelock::*;

fn main() {
    let seeds = Seeds::Fixed("ct");
    let v = View::new(seeds, Rule::Late, 4, 5, &[]);
    let table = v.table().unwrap();
    let message = seeds.get("message", 0, 0);
    let bytes = seal(&table, b"label", &message, &seeds.get("seal", 0, 0));
    assert!(table.field(0, &v.releases[1]).is_none());
    let verdict = open(&table, b"label", &v.votes(&table, &[0, 1, 3]), &bytes, Reading::Deciding);
    assert_eq!(verdict, Verdict::Accept(ct::open(message)));

    let vote = |j| Signer::from_seed(Set::MlDsa65, &ct::open(seeds.get("vote", j, 0)));
    let (signers, roots): (Vec<_>, Vec<[u8; 32]>) =
        (0..4).map(|j| (vote(j), seeds.get("root", j, 1))).unzip();
    let keys: Vec<_> = signers.iter().map(|s| s.public_key()).collect();
    let mut first = Digests::new(
        &[1; 32],
        2,
        Rule::Late,
        mldsa::Set::MlDsa65,
        &keys,
        &[5],
        Cutoffs { plan: 0, digests: 1, salt: 2, keys: 3 },
        &[8; 48],
    )
    .unwrap();
    for j in 0..3 {
        let b = first.batch(j, &roots[j]).unwrap();
        assert!(first.take(
            j,
            Place { height: 1, index: j as u64 },
            &b.items,
            &signers[j].sign(BATCH_CONTEXT, &b.message)
        ));
    }
    let mut second = first.close(&common::SALT);
    for j in 0..3 {
        let b = second.batch(j, &roots[j]).unwrap();
        assert!(second.take(
            j,
            Place { height: 3, index: j as u64 },
            &b.items,
            &signers[j].sign(BATCH_CONTEXT, &b.message)
        ));
    }
    assert_eq!(second.batch(0, &roots[1]).err(), Some(NoKeys::Root));
    let board = second.close();
    let planned = board.table(2, 5).unwrap();
    let (lasting, mut root, mut fresh) = (seeds.get("lasting", 0, 0), [0; 32], [0; 64]);
    assert!(hashed_root(&lasting, &keys[0], &mut seeds.get("root", 0, 2), &mut root));
    assert!(hedged(b"name", &lasting, &mut seeds.get("seal", 1, 0), &mut fresh));
    planned.seal(b"label", &seeds.get("message", 1, 0), &fresh, 2).unwrap();
    assert!(board.field(0, &roots[1], Vote::Finalize, 2, 5).is_none());
    assert!(board.field(0, &roots[0], Vote::Finalize, 2, 5).is_some());
}
