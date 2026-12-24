//! Pins the bytes of items, blocks and messages.

mod forge;
mod testnet;

use chain_core::vote;
use chain_epochs::{
    Block,
    rules::{Item, Params, Recorded},
    wire::{Attestation, Message},
};
use chain_scheme::{Backend, Party, RustCrypto, Signature, VoteSecret, Voters};
use commonware_codec::Encode;
use forge::small_chain;
use harness::{Vectors, seed::fixed};
use testnet::Id;

#[test]
fn vectors() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/terms.txt"),
        "A chain with L = 4, R = 0, one quiet height, 64 members, 8 items and 1,024 bytes of payload at most, no extra bytes.\n\
         Four members vote, a fifth joins at height 3. Identities are Ed25519 keys in ascending order.\n\
         Party i draws its keys from harness::seed::fixed(\"first\", i) and fixed(\"next\", i).\n\
         Items, blocks and messages with a signature stand as the first 32 bytes of their SHAKE256, all other values in full.",
    );
    let (params, chain) = small_chain();
    for (i, id) in chain[3].named().unwrap().iter().enumerate() {
        v.bytes(&format!("identity {i}"), id.as_ref());
    }
    let domain = chain[0].header().digest();
    let (change, ready, post) = (&chain[1].items()[0], &chain[2].items()[0], &chain[2].items()[1]);
    let Item::Change { change: listed, .. } = change else { unreachable!() };
    v.bytes("digest of the change", &listed.digest());
    for (name, item) in [("post of member 0", post), ("ready mark", ready), ("change", change)] {
        v.digest(name, &item.encode());
    }
    for block in &chain {
        let height = block.header().height;
        v.bytes(&format!("header {height}"), &block.header().encode());
        v.digest(&format!("block {height}"), &block.encode());
    }
    let digest = chain[3].header().digest();
    let voters = Voters::<Id, RustCrypto>::new(domain, chain[0].named().unwrap()).unwrap();
    let secret = VoteSecret::from_seed(&fixed("first", 1));
    let signer = Party::signer(voters, chain[0].named().unwrap().get(1).unwrap(), secret).unwrap();
    let signature = signer.sign(&vote::attestation(3, &digest)).unwrap().1;
    let attest = Message::<Id>::Attest(Attestation { height: 3, digest, index: 1, signature });
    v.digest("message: attestation of the turn by member 1", &attest.encode());
    v.digest("message: post of member 0", &Message::Item(domain, post.clone()).encode());
    let recorded =
        Recorded { change: listed.clone().into(), digest: listed.digest(), ready: vec![], extras: vec![] };
    v.bytes("scope of the ready mark", &recorded.scope(&domain));
    v.bytes("message: want", &Message::<Id>::Want(2, true).encode());
    v.bytes("message: nothing", &Message::<Id>::Nothing(3).encode());
    let addressed = Params { addressed: true, ..params };
    let first = Block::genesis(&addressed, chain[0].named().unwrap().clone(), &[7; 32]).unwrap();
    v.bytes("payload of genesis under the option on addresses", first.payload());
    let Item::Post { index, key, extra, signature, .. } = post.clone() else { unreachable!() };
    let signed = vote::message(&domain, 0, &vote::post(key.bytes()));
    let own = RustCrypto::sign(&RustCrypto::generate(&fixed("next", 0)).0, &signed);
    let own = Signature::new(own.to_vec().into());
    v.digest(
        "post of member 0 with a second signature",
        &Item::<Id>::Post { index, key, extra, signature, own }.encode(),
    );
    v.finish();
}
