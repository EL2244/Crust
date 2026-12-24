//! The first signature of a key, in a bounded count of runs and before any key file stands.
mod support;

use harness::Meter;
use moulin_majority_full::signer::*;
use support::{Group, Honest};

#[test]
fn a_new_key_signs_its_report_within_32_attempts() {
    let (mut group, mut meter) = (Group::replayable(3, 3, "first"), Meter::new(3));
    let reports =
        (0..4).find_map(|_| group.generate(&mut meter, &mut Honest).ok()).expect("a key in four runs");
    let title = group.committee.title();
    let reported = Reported::agreed(&group.committee, &reports).unwrap();
    let kept = Kept::new(group.committee.hash(), reported.claimed_hash(), title);
    for (node, (_, report)) in group.nodes.iter_mut().zip(&reports) {
        node.signer.vouch(report, &kept).unwrap();
    }
    let mut batch = group.preprocess(&mut meter, &reported, &[1, 2, 3], 32, None, &mut Honest).unwrap();
    let left = batch.attempts_left();
    let signatures = group.sign(&mut meter, &mut batch, left, reported.holding(), &mut Honest).unwrap();
    let first = signatures.first().expect("a signature");
    assert!(GroupKey::trust(&group.committee, &reports, first, &title).is_ok());
}
