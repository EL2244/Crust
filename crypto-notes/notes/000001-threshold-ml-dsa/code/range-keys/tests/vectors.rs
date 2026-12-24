//! Runs on fixed seeds, pinned by digests of all messages.
mod common;
use harness::seed::Seeds;
use harness::{Meter, Vectors};
use range_keys::shape::{LOT, SEED};
use range_keys::wire::seed_bytes;
use range_keys::{Shape, label, lot};

#[test]
fn transcripts_match_the_vectors() {
    let head = "Range keys: one run for each size. Seeds follow harness::seed::Seeds::Fixed(\"vectors\"), and the domain is 32 bytes of value 7.";
    let mut vectors = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"), head);
    for n in [4, 7, 13] {
        let c = common::committee(n, Seeds::Fixed("vectors"));
        let mut meter = Meter::new(n).with_transcript();
        let shape = Shape { nonces: 6, spare_nonces: 3, spare_keys: 2 };
        let mut made = common::keygen(&mut meter, &c, shape, 0).unwrap();
        let sid = common::evil::sid(&c, shape, &common::evil::lives(&c));
        vectors.digest(&format!("n{n}.list"), &c.list);
        vectors.bytes(&format!("n{n}.list-hash"), &c.group.list().hash);
        vectors.bytes(&format!("n{n}.rho"), &c.group.rho()[..]);
        vectors.bytes(&format!("n{n}.rule"), &c.group.rule());
        vectors.bytes(&format!("n{n}.sid"), &sid);
        for a in [0, 3] {
            // Lot a of dealer 2 on the seed with values 1 to 17.
            let (mut values, mut body): (Vec<u32>, _) = ((1..=LOT as u32).collect(), Vec::new());
            let digest = lot::form(&c.group, &shape, &sid, 2, a, &mut values, 0, &mut body);
            vectors.bytes(&format!("n{n}.lot{a}.opening"), &seed_bytes(&values, SEED));
            vectors.bytes(&format!("n{n}.lot{a}.digest"), &digest);
            vectors.digest(&format!("n{n}.lot{a}.body"), &body);
        }
        let sorted = lot::sort(&c.group, &shape, &sid, 2);
        vectors.text(
            &format!("n{n}.sorted-on-sid"),
            &format!("{} {:?} {:?}", sorted.key, sorted.spare, sorted.kept),
        );
        vectors.bytes(&format!("n{n}.plan"), made.key.plan());
        vectors.bytes(&format!("n{n}.keygen"), &meter.transcript());
        vectors.bytes(&format!("n{n}.pk"), made.key.public_key());
        vectors.digest(&format!("n{n}.card"), &made.card);
        for block in 0..3u8 {
            let (signature, _) = common::sign(&mut meter, &c, &mut made, &[block]).unwrap();
            vectors.bytes(&format!("n{n}.signature{block}"), &signature);
        }
        vectors.bytes(&format!("n{n}.transcript"), &meter.transcript());
    }
    vectors.finish();
}

/// Most uses of the hash, on inputs whose bytes are 1, 2, 3 and so on by field. The runs reach the others.
#[test]
fn labels_match_the_vectors() {
    let head =
        "Range keys: each use of G. Field k of an input is filled with the byte k, and lists have 5 bytes.";
    let mut vectors = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/labels.txt"), head);
    let values = |v: Vec<u32>| format!("{v:?}");
    vectors.bytes("once", &label::once_seed(&[1; 64], &[2; 32], &[3; 64], 4));
    vectors.bytes("kem", &label::kem_seed(&[1; 64], &[2; 32], &[3; 64], 4, 5));
    vectors.bytes("ek", &label::key(&[1; 5]));
    vectors.bytes("session", &label::session(&[1; 96], &[2; 121], &[3; 8], &[4; 5], &[5; 5]));
    vectors.bytes("join", &label::join(&[1; 64], 2, &[3; 5]));
    let (coins, fresh) = label::dealer(&[1; 64], &[2; 32], &[3; 64], 4, &[5; 5], 1, 3);
    vectors.bytes("dealer.coin", &coins);
    vectors.text("dealer.values", &values(fresh));
    vectors.text("stream", &values(label::stream(&[1; 64], 2, 3, &[4; 32], 3)));
    vectors.bytes("tagkey", &label::tag_key(&[1; 64], 2, 3, &[4; 32]));
    vectors.bytes("tag", &label::tag(&[1; 32], 2, 3, &[4; 64]));
    vectors.bytes("digests", &label::digests(&[1; 5]));
    vectors.bytes("bodies", &label::bodies(&[1; 5]));
    vectors.bytes("leaf", &label::leaf(&[1; 64], &[2; 5]));
    vectors.bytes("core", &label::core(&[1; 64], 2, &[3; 5]));
    vectors.bytes("header", &label::header(&[1; 64], 2, &[3; 5]));
    vectors.text("weights", &values(label::weights(&[1; 64], 3)));
    vectors.text("spares", &values(label::spares(&[1; 64], 2, 3)));
    vectors.text("spot", &values(label::spot(&[1; 64], 2, 3)));
    vectors.bytes("deal", &label::deal(&[1; 64], &[2; 32], &[3; 5], &[4; 5]));
    vectors.bytes("plan", &label::plan(&[1; 64], &[2; 5]));
    vectors.bytes("request", &label::request(&[1; 64], &[2; 64], &[3; 5]));
    vectors.bytes("group", &label::group(&[1; 5]));
    vectors.bytes("mark", &label::mark(&[1; 5]));
    vectors.finish();
}
