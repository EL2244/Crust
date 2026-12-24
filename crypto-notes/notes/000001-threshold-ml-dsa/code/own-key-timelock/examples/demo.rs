//! Seven parties under late release. Six announce digests and then, once a salt is known, keys. A sender seals a
//! message over five slots, and the fields of any five votes open it.
use harness::seed::Seeds;
use harness::stock::{self, Set, Signer};
use ml_kem::{Decapsulate, KeyExport};
use mldsa::Xof;
use own_key_timelock::*;

/// A party signs a batch, and stock verifiers accept the signature.
fn signed(signer: &Signer, batch: &Batch) -> Vec<u8> {
    let sig = signer.sign(BATCH_CONTEXT, &batch.message);
    stock::assert_verifies(&signer.public_key(), BATCH_CONTEXT, &batch.message, &sig);
    sig
}

fn hashed(label: &[u8], fields: &[&[u8]]) -> [u8; 64] {
    let mut x = Xof::labelled(label);
    fields.iter().for_each(|f| x.absorb_string(f));
    x.digest64()
}

fn main() {
    let (n, view, seeds) = (7, 42, Seeds::Fresh);
    let signers: Vec<_> = (0..n).map(|j| Signer::from_seed(Set::MlDsa65, &seeds.get("vote", j, 0))).collect();
    let keys: Vec<_> = signers.iter().map(|s| s.public_key()).collect();
    let mut roots = vec![[0; 32]; n];
    for j in 0..n {
        assert!(hashed_root(
            &seeds.get("lasting", j, 0),
            &keys[j],
            &mut seeds.get("root", j, 0),
            &mut roots[j]
        ));
    }
    // The name of the seed: its source, epoch and view.
    let name = [&[4; 32][..], &5u64.to_le_bytes(), &1u64.to_le_bytes()].concat();
    let mut announced = vec![Vec::new(); n];
    let mut first = Digests::new(
        &[1; 32],
        3,
        Rule::Late,
        mldsa::Set::MlDsa65,
        &keys,
        &[view],
        Cutoffs { plan: 0, digests: 1, salt: 2, keys: 3 },
        &name,
    )
    .expect("a plan");
    for j in [0, 2, 3, 4, 5, 6] {
        let batch = first.batch(j, &roots[j]).expect("a root");
        assert!(first.take(
            j,
            Place { height: 1, index: j as u64 },
            &batch.items,
            &signed(&signers[j], &batch)
        ));
        announced[j] = batch.items;
    }
    let sigma: [u8; 32] = ct::open(seeds.get("seed", 0, 0));
    let mut second = first.close(&sigma);
    for j in [0, 2, 3, 4, 5, 6] {
        let batch = second.batch(j, &roots[j]).expect("the same root");
        assert!(second.take(
            j,
            Place { height: 3, index: j as u64 },
            &batch.items,
            &signed(&signers[j], &batch)
        ));
        announced[j] = [&batch.items[..], &announced[j]].concat();
    }
    let board = second.close();
    let table = board.table(3, view).expect("six keys are enough");
    // The label gives the sender's name a fixed width of eight bytes.
    let (label, message) = (b"alice   bid", *b"thirty-two bytes sealed to 42...");
    let mut fresh = [0; 64];
    assert!(hedged(b"alice", &seeds.get("lasting", n, 0), &mut seeds.get("seal", 0, 0), &mut fresh));
    let bytes = table.seal(label, &message, &fresh, 0).expect("fresh bytes, under a rule with one threshold");

    // Five notarize votes of view 43 carry the releases of view 42, and miss two of the five slots.
    assert_eq!(board.carried(Vote::Notarize, view + 1), Some(view));
    let mut given = vec![None; n];
    for j in [0, 1, 4, 5, 6] {
        let field =
            board.field(j, &roots[j], Vote::Notarize, 3, view + 1).expect("the signer's own check passes");
        assert!(board.check(j, Vote::Notarize, 3, view + 1, &field));
        given[j] = Some(field);
    }
    let read = |given| board.open(3, view, label, given, &bytes, Reading::Deciding);
    assert_eq!(read(&given), Some(Verdict::Accept(message)));
    assert_eq!(read(&given[..5]), Some(Verdict::Wait));

    // The crate ml-kem, which this library calls through kem, makes party 0's key from its release and opens its slot.
    let zero = 0u64.to_le_bytes();
    let numbers = [1952u64, 0, 1, 2, 3].map(u64::to_le_bytes);
    let named: Vec<&[u8]> =
        numbers.iter().map(|n| &n[..]).chain([&name[..]]).chain(keys.iter().map(|k| &k[..])).collect();
    let committee = hashed(b"own-key-timelock/committee", &named);
    let ep = [&[1; 32][..], &3u64.to_le_bytes(), &committee, &7u64.to_le_bytes(), &[1]].concat();
    let mut x = Xof::labelled(b"own-key-timelock/salt");
    [&ep[..], &sigma].iter().for_each(|f| x.absorb_string(f));
    let salt = x.digest32();
    let cx = hashed(b"own-key-timelock/context", &[&ep, &view.to_le_bytes()]);
    let seed = hashed(b"own-key-timelock/seed", &[&cx, &salt, &zero, &given[0].unwrap()]);
    let dk = ml_kem::ml_kem_1024::DecapsulationKey::from_seed(seed.into());
    assert_eq!(dk.encapsulation_key().to_bytes()[..], announced[0][..KEM_BYTES]);
    let mut listed = [&cx[..], &salt, &[3]].concat();
    for (j, e) in announced.iter().enumerate() {
        let slot = j < 6 && !e.is_empty();
        listed.push(slot as u8);
        listed.extend(if slot { &e[..] } else { &[] });
    }
    let d = hashed(b"own-key-timelock/table", &[&listed]);
    let (c, (w, v)) = (&bytes[..KEM_BYTES], bytes[5 * SLOT_BYTES..].split_at(32));
    let shared = dk.decapsulate(c.try_into().unwrap());
    let tag = hashed(b"own-key-timelock/wrap", &[&d, label, w, v, &zero, c, &shared]);
    assert_eq!(tag[..32], bytes[SLOT_BYTES - 32..SLOT_BYTES]);
    println!("{} bytes sealed to view {view}: five votes open them, and two releases do not.", bytes.len());
}
