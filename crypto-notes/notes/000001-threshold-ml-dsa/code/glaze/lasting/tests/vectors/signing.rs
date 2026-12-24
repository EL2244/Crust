//! Vectors of the strings of pool and signing, and of whole runs.
#[allow(dead_code)]
#[path = "../common/mod.rs"]
mod common;
use common::keys::{Signing, Source};
use common::run::{Counts, Desk};
use glaze_joined::form::Form as Kind;
use glaze_lasting::{coordinator, strings};
use glaze_proof::Fp;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use harness::vectors::Vectors;

#[test]
fn signing() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/signing.txt");
    let head = "glaze-lasting: strings on digests of 64 equal bytes, named by this byte, and whole runs of five signers \
                on row 207 with blocks of four, on dealt stores of rank 2 with digits of 3 bits. The lines on row \
                211 are seven of ten with blocks of two, level 0 and a window of P. The next lines take the runs on row \
                207 on to a second signature on their pool, and then to one on the pools after it. The lines on row 148 \
                are as those on row 211, with a key on groups.";
    let mut v = Vectors::open(path, head);
    let lambda = strings::lambda(&[1; 64], 7).map(|x| x.to_u64().to_string());
    v.text("lambda', toss 1, attempt 7", &lambda.join(" "));
    v.bytes(
        "content, sid 1, toss 2, block 3, set 0 2 5, mu 4, bound 5",
        &strings::content(&[1; 64], &[2; 64], 3, &[0, 2, 5], &[4; 64], &[5; 64]),
    );
    let scores = [Fp::new(5), Fp::new(6), Fp::new(7)];
    v.bytes(
        "V1, content 1, dg 2, k 3, group 4, scores 5 6 7",
        &strings::first_view(&[1; 64], &[2; 64], 3, 4, &scores),
    );
    v.bytes("V, V1 1, parts a, b, c", &strings::second_view(&[1; 64], b"a", b"b", b"c"));
    v.bytes("vw, sid 1, block 2, V 3, secrets a", &strings::tossed_lanes(&[1; 64], 2, &[3; 64], b"a"));
    v.bytes("label, V 1", &strings::label(&[1; 64]));
    for (kind, name) in [(Kind::PLAIN, "plain"), (Kind::TOSSED, "tossed")] {
        let (group, mut hosts) = common::five(kind, 5, 4, common::SMALL, 0);
        let (request, mut meter) = (common::request(&group, &hosts, 3, 2), Meter::new(5).with_transcript());
        v.bytes(&format!("task, {name}"), &coordinator::Pool::new(&request).1);
        meter.begin(Phase::Online);
        let (seeds, mut counts) = (Seeds::Fixed("glaze-lasting/vectors"), Counts::default());
        let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
        let signature = desk.first(&request, b"m", 0, 0, &mut counts).expect("a signature");
        let t = meter.of(Phase::Online);
        v.text(&format!("run, {name}"), &format!("{counts:?} rounds {} sent {:?}", t.rounds, t.sent));
        v.bytes(&format!("transcript, {name}"), &meter.transcript());
        v.digest(&format!("signature, {name}"), &signature);
    }
    for (kind, name) in [(Kind::PLAIN, "plain"), (Kind::TOSSED, "tossed")] {
        let seeds = Seeds::Fixed("glaze-lasting/vectors");
        // Seven of ten on ML-DSA-65, where a challenge hash has 48 bytes.
        let mut key = Signing::new(211, kind, Source::Quick, seeds);
        let wide = std::sync::Arc::get_mut(&mut key.group).expect("one owner");
        (wide.row.core.per_block, wide.follows.score.level) = (2, 0);
        wide.follows.score.window = glaze::params::P as i64;
        let disks = common::dealt(common::SMALL, &key.members(), &[1; 32]).into_iter().take(7).collect();
        let (mut hosts, mut meter) =
            (common::hosts(&key.group, disks, key.keys(0)), Meter::new(10).with_transcript());
        let request = common::request(&key.group, &hosts, 2, 2);
        meter.begin(Phase::Online);
        let mut desk = Desk { meter: &mut meter, group: &key.group, hosts: &mut hosts, seeds };
        let signature = desk.first(&request, b"m", 0, 0, &mut Counts::default()).expect("a signature");
        v.bytes(&format!("transcript on row 211, {name}"), &meter.transcript());
        v.digest(&format!("signature on row 211, {name}"), &signature);
    }
    for (kind, name) in [(Kind::PLAIN, "plain"), (Kind::TOSSED, "tossed")] {
        let name = |what| format!("{what} with later blocks and pools, {name}");
        let (group, mut hosts) = common::five(kind, 5, 4, common::SMALL, 0);
        let (request, mut meter) = (common::request(&group, &hosts, 3, 2), Meter::new(5).with_transcript());
        meter.begin(Phase::Online);
        let (seeds, mut counts) = (Seeds::Fixed("glaze-lasting/vectors"), Counts::default());
        let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
        desk.first(&request, b"m", 0, 1, &mut counts).expect("a signature");
        assert!(counts.pools == 1 && counts.calls == 2);
        let signature = desk.first(&request, b"m", 1, 0, &mut counts).expect("a signature");
        let t = meter.of(Phase::Online);
        v.text(&name("run"), &format!("{counts:?} rounds {} sent {:?}", t.rounds, t.sent));
        v.bytes(&name("transcript"), &meter.transcript());
        v.digest(&name("signature"), &signature);
    }
    // Seven of ten on groups, where places and numbers differ.
    for (kind, name) in [(Kind::PLAIN, "plain"), (Kind::TOSSED, "tossed")] {
        let seeds = Seeds::Fixed("glaze-lasting/vectors");
        let mut key = Signing::new(148, kind, Source::Quick, seeds);
        let wide = std::sync::Arc::get_mut(&mut key.group).expect("one owner");
        (wide.row.core.per_block, wide.follows.score.level) = (2, 0);
        wide.follows.score.window = glaze::params::P as i64;
        let disks = common::dealt(common::SMALL, &key.members(), &[1; 32]).into_iter().enumerate();
        let disks = disks.filter(|x| key.sets[1].contains(&x.0)).map(|x| x.1).collect();
        let (mut hosts, mut meter) =
            (common::hosts(&key.group, disks, key.keys(1)), Meter::new(10).with_transcript());
        let request = common::request(&key.group, &hosts, 2, 2);
        meter.begin(Phase::Online);
        let mut desk = Desk { meter: &mut meter, group: &key.group, hosts: &mut hosts, seeds };
        let signature = desk.first(&request, b"m", 0, 0, &mut Counts::default()).expect("a signature");
        assert_eq!(key.sets[1], [0, 4, 5, 6, 7, 8, 9]);
        v.bytes(&format!("transcript on row 148, set 0 4 5 6 7 8 9, {name}"), &meter.transcript());
        v.digest(&format!("signature on row 148, set 0 4 5 6 7 8 9, {name}"), &signature);
    }
    v.finish();
}
