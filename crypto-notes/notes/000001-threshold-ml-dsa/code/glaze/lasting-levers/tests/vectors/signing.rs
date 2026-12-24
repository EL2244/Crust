//! Vectors of whole runs.
#[allow(dead_code)]
#[path = "../common/mod.rs"]
mod common;
use common::keys::{Signing, Source};
use common::run::{Counts, Desk};
use glaze_joined::form::Form as Kind;
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::coordinator;
use glaze_lasting_levers::pool::{Levers, Request};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use harness::vectors::Vectors;

#[test]
fn signing() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/signing.txt");
    let head = "glaze-lasting-levers: whole runs in class A with the tree and one block ahead, of five signers on row 207 with blocks of four, on dealt stores of \
                rank 2 with own secrets of rank 1 and digits of 3 bits. The next lines are seven of ten with blocks of two, level 0 and a \
                window of P, on row 148 with hashed projections and on row 211. Then come five signers on row 207 in class A \
                with no tree and no block ahead, on pools of two blocks of one attempt and one group. The last run is the first \
                one at the threshold 3, up to its first signature.";
    let mut v = Vectors::open(path, head);
    let (group, mut hosts) = common::five(Kind::PLAIN, 5, 4, common::SMALL, 0);
    let (request, mut meter) = (common::request(&group, &hosts, 3, 2), Meter::new(5).with_transcript());
    v.bytes("task", &coordinator::Pool::new(&request).1);
    meter.begin(Phase::Online);
    let (seeds, mut counts) = (Seeds::Fixed("glaze-levers/vectors"), Counts::default());
    let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
    let signature = desk.first(&request, b"m", 0, 2, &mut counts).expect("a signature");
    let t = meter.of(Phase::Online);
    v.text("run", &format!("{counts:?} rounds {} sent {:?}", t.rounds, t.sent));
    v.bytes("transcript", &meter.transcript());
    v.digest("signature", &signature);
    // Seven of ten in class A', where places and numbers differ, with blocks of two in a window that takes all residues.
    let mut key = Signing::new(148, Kind::PLAIN, Source::Quick, seeds);
    let wide = std::sync::Arc::get_mut(&mut key.group).expect("one owner");
    (wide.row.core.per_block, wide.follows.score.level) = (2, 0);
    wide.follows.score.window = glaze::params::P as i64;
    let disks = common::dealt(common::SMALL, &key.members(), &[1; 32]).into_iter().enumerate();
    let disks = disks.filter(|x| key.sets[1].contains(&x.0)).map(|x| x.1).collect();
    let (mut hosts, mut meter) =
        (common::hosts(&key.group, disks, key.keys(1)), Meter::new(10).with_transcript());
    let (loaded, levers) = (&hosts[0].loaded, Levers { class: Class::HashedA, ..common::LEVERS });
    let request = Request::new(&key.group, loaded.name(), loaded.form(), &key.sets[1], 3, 3, levers);
    let request = request.expect("a request");
    meter.begin(Phase::Online);
    let mut desk = Desk { meter: &mut meter, group: &key.group, hosts: &mut hosts, seeds };
    desk.first(&request, b"m", 0, 2, &mut Counts::default()).expect("a signature");
    v.text("set on row 148", &format!("{:?}", key.sets[1]));
    v.bytes("transcript on row 148", &meter.transcript());
    // Seven of ten on ML-DSA-65, where a challenge hash has 48 bytes.
    let mut key = Signing::new(211, Kind::PLAIN, Source::Quick, seeds);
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
    v.bytes("transcript on row 211", &meter.transcript());
    v.digest("signature on row 211", &signature);
    // No attempt of the first three blocks lies in the window.
    let (group, mut hosts) = common::five(Kind::PLAIN, 5, 1, common::SMALL, 0);
    let (loaded, levers) = (&hosts[0].loaded, Levers { class: Class::A, tree: false, ahead: false });
    let request = Request::new(&group, loaded.name(), loaded.form(), &[0, 1, 2, 3, 4], 2, 1, levers);
    let (request, mut meter) = (request.expect("a request"), Meter::new(5).with_transcript());
    meter.begin(Phase::Online);
    let mut counts = Counts::default();
    let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
    let signature = desk.first(&request, b"m", 0, 0, &mut counts).expect("a signature");
    let t = meter.of(Phase::Online);
    v.text("run with no tree", &format!("{counts:?} rounds {} sent {:?}", t.rounds, t.sent));
    v.bytes("transcript with no tree", &meter.transcript());
    v.digest("signature with no tree", &signature);
    // More signers than the threshold, so that each proof goes to a part of the set.
    let (group, mut hosts) = common::five(Kind::PLAIN, 3, 4, common::SMALL, 0);
    let (request, mut meter) = (common::request(&group, &hosts, 3, 2), Meter::new(5).with_transcript());
    meter.begin(Phase::Online);
    let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
    let signature = desk.first(&request, b"m", 0, 0, &mut Counts::default()).expect("a signature");
    v.bytes("transcript at the threshold 3", &meter.transcript());
    v.digest("signature at the threshold 3", &signature);
    v.finish();
}
