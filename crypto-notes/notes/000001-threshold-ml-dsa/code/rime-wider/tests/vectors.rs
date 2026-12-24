//! Fixed seeds give fixed keys, messages and signatures.
#[allow(dead_code)]
#[path = "../examples/bound.rs"]
mod bound;

use bound::demo;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use harness::{Meter, stock};
use rime_wider::Row;

#[test]
fn runs_repeat() {
    let head = "Runs of examples/demo.rs on the fixed seeds of the harness under the label vectors: key generation with no\n\
                dealer, then sessions of the signer set of parties 1 to T until one signs. A transcript is the digest of\n\
                all messages. Long values are given by their digests.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"), head);
    let rows = [
        ("ramp 7 of 10", Row::find(7, 10, 0).unwrap()),
        ("groups 3 of 10", Row::find_form(2, 3, 10, 0, false).unwrap()),
    ];
    for (name, row) in rows {
        let (mut meter, seeds) = (Meter::new(row.parties()).with_transcript(), Seeds::Fixed("vectors"));
        let (g, parties, runs) = demo::keygen_until(&mut meter, &row, seeds).unwrap();
        v.text(&format!("{name}, runs of key generation"), &runs.to_string());
        v.digest(&format!("{name}, public key"), g.public_key());
        v.bytes(&format!("{name}, transcript of key generation"), &meter.transcript());
        let s = demo::signer_set(&row, 0);
        let mut sessions = (1..)
            .map(|k| demo::session(&mut meter, &g, &parties, s, b"vectors", |i| seeds.get("fresh", i, k)));
        let sig = sessions.find_map(Result::unwrap).unwrap();
        stock::assert_verifies(g.public_key(), b"", b"vectors", &sig);
        v.bytes(&format!("{name}, transcript"), &meter.transcript());
        v.digest(&format!("{name}, signature"), &sig);
    }
    v.finish();
}

#[test]
fn deals_repeat() {
    let head = "Deals on the same seeds, in the plain form and for bound sessions: the record, and the parcels with their\n\
                seals one after the other, by their digests.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/dealt.txt"), head);
    let seeds = Seeds::Fixed("vectors");
    let keys: Vec<Vec<u8>> = (0..10).map(|i| rime_wider::enrol(&seeds.get("party", i, 0))).collect();
    let rows = [
        ("ramp 7 of 10", Row::find(7, 10, 0).unwrap()),
        ("groups 3 of 10", Row::find_form(2, 3, 10, 0, false).unwrap()),
    ];
    for (name, row) in rows {
        let plain = rime_wider::deal(&row, &keys, &seeds.get("dealer", 0, 0)).unwrap();
        let bound = rime_wider::bound::deal(&row, &keys, &seeds.get("dealer", 0, 0)).unwrap();
        for (form, (record, parcels)) in [("plain", plain), ("bound", bound)] {
            v.digest(&format!("{name}, {form}, record"), &record);
            v.digest(&format!("{name}, {form}, parcels"), &parcels.concat());
            v.bytes(&format!("{name}, {form}, seal of party 10"), &parcels[9][parcels[9].len() - 32..]);
        }
    }
    v.finish();
}

#[test]
fn bound_runs_repeat() {
    let head = "Runs of examples/bound.rs on the same seeds: key generation on a description with the option of bound\n\
                sessions, an Offer, then sessions of parties 1 to T until one signs, each with the next Offer beside Commit.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/bound.txt"), head);
    let rows = [
        ("ramp 7 of 10", Row::find(7, 10, 0).unwrap()),
        ("groups 3 of 10", Row::find_form(2, 3, 10, 0, false).unwrap()),
    ];
    for (name, row) in rows {
        let (mut meter, seeds) = (Meter::new(row.parties()).with_transcript(), Seeds::Fixed("vectors"));
        let (g, parties) = bound::until(|r| bound::keygen(&mut meter, &row, seeds, r)).unwrap();
        v.bytes(&format!("{name}, gid"), g.id());
        v.digest(&format!("{name}, public key"), g.public_key());
        v.bytes(&format!("{name}, transcript of key generation"), &meter.transcript());
        let ask = rime_wider::bound::Session::ask(&g, &[0; 16]);
        v.bytes(
            &format!("{name}, offer of party 1 on zeros"),
            &parties[0].on_offer(&ask, &[0; 48]).unwrap().1,
        );
        let sig = bound::sign(&mut meter, &g, &parties, demo::signer_set(&row, 0), 1, seeds).unwrap();
        v.bytes(&format!("{name}, transcript"), &meter.transcript());
        v.digest(&format!("{name}, signature"), &sig);
    }
    v.finish();
}
