//! Whole runs on fixed seeds, one in each setting: the digest of all messages of key generation, batches, hand-offs
//! and signing, the public key and the signature. Any change of a message, a hash label or an encoding shows here.
#[path = "support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Phase, Vectors};

const HEAD: &str = "A run at 3 of 5 in setting A, one lane, four groups a batch, on the fixed seeds of the label vectors.
Digests are SHAKE256 of all messages in order, with their places and lengths, as the harness's meter forms them.";

const HEAD_B: &str = "A run at 2 of 3 in setting B, with five helpers (one corrupt at most), two lanes and two groups a batch, on the
fixed seeds of the label vectors b. Digests are formed as in run.txt.";

/// Holds one run against its file.
fn hold(path: &str, head: &str, cell: run::Cell, parties: usize, label: &'static str) {
    let mut file = Vectors::open(path, head);
    let mut meter = Meter::new(parties).with_transcript();
    let out = run::run(&mut meter, &cell, 1, Seeds::Fixed(label)).unwrap();
    file.digest("public key", &out.pk);
    file.text("batches and attempts", &format!("{} {}", out.batches, out.attempts));
    file.text("online rounds", &format!("{}", meter.of(Phase::Online).rounds));
    file.bytes("transcript", &meter.transcript());
    file.digest("signature", &out.signed[0].1);
    file.finish();
}

#[test]
fn vectors_of_a_whole_run() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/run.txt");
    hold(path, HEAD, run::Cell::a(3, 5, 1, 4), 5, "vectors");
}

#[test]
fn vectors_of_a_run_with_keyless_helpers() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/run-b.txt");
    hold(path, HEAD_B, run::Cell::b(2, 3, 5, 1, 2, 2), 8, "vectors b");
}

#[test]
fn vectors_of_stored_keys() {
    let head = "The stored strings of helper 1 and holder 2 after the key generation of run-b.txt, under a guard of 32 bytes 7.";
    let mut file = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/stored.txt"), head);
    let committee = run::Cell::b(2, 3, 5, 1, 2, 2).committee().unwrap();
    let mut parties = run::keygen(&mut Meter::new(8), &committee, Seeds::Fixed("vectors b")).unwrap();
    let (helper, holder) = (parties[1].helper_key().unwrap(), parties[7].holder_key().unwrap());
    let helper = helper.store(parties[1].public().unwrap(), &[7; 32]).unwrap();
    let holder = holder.store(parties[7].public().unwrap(), &[7; 32]).unwrap();
    file.text("lengths", &format!("{} {}", helper.len(), holder.len()));
    file.digest("helper", &helper);
    file.digest("holder", &holder);
    file.finish();
}
