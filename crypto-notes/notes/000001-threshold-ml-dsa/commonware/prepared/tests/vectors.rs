//! Pins the bytes of listings, entries, fields and certificates.

mod single;

use bytes::Bytes;
use chain_prepared::{
    board::{Entry, Post, Record, Roots},
    elector::leader,
    posts::{bundle, bundle_digest, cover, decode_keys, digest, store},
    service::{identity, setup},
    streams::{HEAD, Message, PART, SHARD, fragment},
};
use commonware_codec::Encode;
use commonware_consensus::simplex::types::Subject;
use commonware_cryptography::certificate::Scheme;
use commonware_parallel::Sequential;
use commonware_utils::{non_empty, test_rng};
use harness::{Vectors, seed::fixed};
use single::*;
use varve::{Plan, tree};
use varve_keys::hash::{key_leaf, keys_root};

#[test]
fn vectors() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/prepared.txt"),
        "Party j takes its secret for sessions from harness::seed::fixed(\"vote\", j).\n\
         The domain is 48 bytes of 1, the epoch is 2, and the plan has 8 views.\n\
         Fields come from mocks::table(4, plan, [2], 0), with room for nine helpers.\n\
         Listing 1, record and root entry stand as the first 32 bytes of their SHAKE256, all other values in full.",
    );
    let (identities, listings): (Vec<_>, Vec<_>) = (1..=4).map(|j| identity(&fixed("vote", j))).unzip();
    let setup = setup(Plan::plain(8), &[1; 48], 2, &listings).unwrap();
    v.digest("listing 1", &listings[0]);
    v.bytes("sid", &setup.sid);
    let post = Post { step: 2, size: 5000, digest: [7; 48] };
    let entries = [
        Entry::Post { round: 2, sender: 3, post, signature: Bytes::new() },
        Entry::Heads { round: 2, reader: 1, heads: 0b1110, parts: 0b110, signature: Bytes::new() },
        Entry::Show { round: 2, sender: 4, size: 300, digest: [8; 48], signature: Bytes::new() },
        Entry::Bundles { round: 2, reader: 2, bundles: 0b1000, signature: Bytes::new() },
    ];
    let entries = entries.map(|entry| {
        let (j, message) = entry.signed(&setup).unwrap();
        v.bytes(&format!("signed by {j}"), &message);
        entry.sign(&setup, &identities[usize::from(j) - 1], &[0; 32]).unwrap()
    });
    let entries = entries.into();
    v.digest(
        "record",
        &Record { view: 9, parent: 8, seeds: vec![[9; 32]], next: Roots::default(), entries }.to_bytes(),
    );
    let next = Roots { table: Some([4; 48]), size: 7, keys: None };
    v.bytes("record of a last block", &Record { next, ..Record::default() }.to_bytes());
    v.bytes("want", &Message::Want((PART | SHARD, [2; 48]), 5, 4, 1).encode());
    v.bytes("chunk", &Message::Chunk((HEAD, [2; 48]), 9, 5, vec![1; 4].into()).encode());
    v.bytes("announcement of a block", &Message::Have(7, 9, [2; 48], 300).encode());
    v.bytes("stored table", &store(b"joins", b"table"));
    v.bytes("digest of a head", &digest(b"head"));
    let parts = bundle(&[&b"one"[..], b"", b"three"].map(Bytes::from_static));
    v.bytes("bundle", &parts);
    v.bytes("digest of the bundle", &bundle_digest(&parts));
    v.bytes("fragment 3 of the bundle", &fragment(setup.n, 3, &parts));
    // Two keyed views, of which neither has a key.
    let plan = Plan { first: 2, every: 3, count: 2, ..Plan::plain(8) };
    let keyed = chain_prepared::service::setup(plan, &[1; 48], 2, &listings).unwrap();
    let leaves = [2, 5].map(|view| key_leaf(&[5; 48], view, &[]));
    let root = keys_root(&keyed.sid, &[5; 48], &tree::build(&leaves)[1]);
    let encoded = [&[0, 1][..], &leaves[1], &[0, 1], &leaves[0]].concat();
    v.bytes("keys", &encoded);
    v.bytes("root of the keys", &root);
    assert!(decode_keys(&keyed, &root, &[5; 48], &encoded).is_some());
    for at in [0, 1, 2, 52] {
        let mut other = encoded.clone();
        other[at] ^= 1;
        assert!(decode_keys(&keyed, &root, &[5; 48], &other).is_none());
    }
    assert!(decode_keys(&keyed, &root, &[5; 48], &[&encoded[..], &[0]].concat()).is_none());

    let keys = Keys::new(&mut test_rng(), 4, Plan::plain(8), &[2], 0);
    let (root, cover) =
        (keys.prepared.table.root(), cover(&keys.prepared.setup, &keys.prepared.table).into());
    v.digest("root entry", &Entry::Root { root, cover, proof: vec![1; 3].into() }.encode());

    let subject = || Subject::Nullify::<Digest> { round: round(5) };
    let votes: Vec<_> = (0..3).map(|i| keys.side(i).sign(subject()).unwrap()).collect();
    v.bytes("field of a dealer", &votes[0].signature.get().unwrap().encode());
    v.bytes("field of a missing party", &votes[1].signature.get().unwrap().encode());
    let certificate = keys.side(0).assemble(non_empty![@votes.into_iter()], &Sequential).unwrap();
    v.bytes("certificate", &certificate.encode());
    v.text("leader", &leader(&certificate.seed.unwrap(), 4).get().to_string());
    v.finish();
}
