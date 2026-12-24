//! Pins the bytes of each format.

mod common;

use chain_core::{
    hash, label,
    vote::{self, Subject},
};
use common::{Group, chain, proposal};
use harness::{Vectors, seed, stock};

#[test]
fn vectors() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/lists.txt"),
        "Committees of four members with epochs of ten heights and a turn at height 9.\n\
         Terms a and b have the members 0 to 3 and 2 to 5. The name of member i is i in eight bytes.\n\
         Votes on header 9 are cast in view 12 on the parent view 11.\n\
         The key, the encoded committee, signatures, whole lists and the value named digest stand as the first 32 bytes of their SHAKE256, all other values in full.",
    );
    let (a, b) = (Group::new(0, 4, "a"), Group::new(2, 4, "b"));
    let headers = chain(&a, &[(9, &b)], 11);
    for (term, first) in [("a", 0), ("b", 2)] {
        for i in first..first + 4 {
            v.bytes(&format!("seed of member {i} in term {term}"), &seed::fixed::<32>(term, i));
        }
    }
    v.bytes("hash of the empty data", &hash::data(b""));
    v.bytes("identity 0", &a.committee.members()[0].id);
    v.digest("public half of member 0 of term a", &a.committee.members()[0].key);
    v.digest("committee a, encoded", &a.committee.encode());
    v.bytes("committee a", &a.digest());
    v.bytes("committee b", &b.digest());
    for height in [0, 1, 9, 10] {
        v.bytes(&format!("header {height}, encoded"), &headers[height].encode());
        v.bytes(&format!("header {height}"), &headers[height].digest());
    }
    let (header, domain) = (&headers[9], &headers[9].domain);
    let bodies = [
        ("notarize", vote::body(&Subject::Notarize(proposal(header, 12)))),
        ("nullify", vote::body(&Subject::Nullify { epoch: 0, view: 11 })),
        ("finalize", vote::body(&Subject::Finalize(proposal(header, 12)))),
        ("attest", vote::attestation(9, &header.digest())),
        ("item", vote::item(9, &header.body)),
        ("change", vote::change(&header.body)),
        ("ready", vote::ready(&header.body)),
        ("post", vote::post(&b.committee.members()[0].key)),
    ];
    for (name, body) in bodies {
        let message = vote::message(domain, 2, &body);
        let signature = a.sign(2, domain, &body);
        stock::assert_verifies(&a.committee.members()[2].key, b"", &message, &signature);
        if message.len() < 200 {
            v.bytes(&format!("{name}, message of member 2"), &message);
        } else {
            v.digest(&format!("{name}, message of member 2, digest"), &message);
        }
        v.digest(&format!("{name}, signature"), &signature);
    }
    let list = a.finalize(&[0, 2, 3], header, 12);
    v.bytes("finalization of header 9 by members 0, 2 and 3, head", &list[..3]);
    v.digest("finalization of header 9 by members 0, 2 and 3", &list);
    v.digest("attestations of header 9 by members 0, 1 and 2", &a.attest(&[0, 1, 2], header));
    v.bytes("reserved kinds", &[vote::VOUCH, vote::ENDORSE, vote::ENROL]);
    v.bytes("body with a label of ones and a rest of twos", &label::body(&[1; 64], &[2; 48]));
    v.finish();
}
