//! A short run for the check on secrets: key generation, a plain batch, signing and resharing at 3 of 5, with a
//! packed batch.
#[path = "../tests/support/mod.rs"]
mod support;

use harness::Meter;
use moulin_majority_full::signer::*;
use support::{Group, Honest, assert_verifies};

fn sign(group: &mut Group, meter: &mut Meter, key: &GroupKey, parties: &[u8], packing: Option<[u8; 2]>) {
    let message = Message::new(b"", b"text").expect("a short context");
    group.approve(key, &message);
    let mut batch = group.preprocess(meter, key, parties, 4, packing, &mut Honest).expect("an honest batch");
    for signature in group.sign(meter, &mut batch, 4, &message, &mut Honest).expect("honest parties") {
        assert_verifies(key, b"", b"text", &signature);
    }
}

fn main() {
    let mut first = Group::replayable(3, 5, "first");
    let mut second = first.replayable_later(3, 3, "second");
    let mut meter = Meter::new(8);
    let key = first.key(&mut meter);
    sign(&mut first, &mut meter, &key, &[1, 2, 4], None);
    first.drop_batch();
    sign(&mut first, &mut meter, &key, &[1, 2, 3, 4, 5], Some([2, 3]));
    let reports = first.reshare(&mut meter, &key, &[1, 2, 3], &mut second, &mut Honest).unwrap();
    second.certify(&reports, Some(&key));
}
