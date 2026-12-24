//! Ten parties generate a key with no dealer. Seven of them sign on a packed batch and move the key to a new
//! committee, which signs again. Stock ML-DSA-65 verifiers check both signatures under the one public key.
#[path = "../tests/support/mod.rs"]
mod support;

use harness::{Meter, Phase};
use moulin_majority_full::signer::*;
use support::{Group, Honest, assert_verifies};

fn sign(group: &mut Group, meter: &mut Meter, key: &GroupKey, text: &[u8]) -> Signature {
    let message = Message::new(b"demo", text).expect("a short context");
    group.approve(key, &message);
    let (n, t) = (group.committee.parties(), group.committee.threshold());
    let mut plan = Plan::new(n as usize, t as usize, 4).expect("3 <= t <= n <= 128");
    loop {
        let pick = plan.pick(&Vec::from_iter(1..=n)).expect("no party is left out");
        let (parties, k, w) = plan.widen(&pick);
        let packing = (k > 1).then_some([k as u8, w as u8]);
        let mut batch =
            group.preprocess(meter, key, &parties, 4, packing, &mut Honest).expect("an honest batch");
        let signatures = group.sign(meter, &mut batch, 4, &message, &mut Honest).expect("honest parties");
        group.drop_batch();
        if let Some(signature) = signatures.into_iter().next() {
            assert_verifies(key, b"demo", text, &signature);
            return signature;
        }
    }
}

fn main() {
    let (mut first, mut meter) = (Group::random(7, 10), Meter::new(15));
    let mut second = first.random_later(3, 5);
    let key = first.key(&mut meter);
    println!("public key {}..", harness::hex(&key.public_key().as_bytes()[..16]));
    let signature = sign(&mut first, &mut meter, &key, b"signed by 7 of 10");
    println!("7 of 10 signed, and stock verifiers accept the {} bytes", signature.as_bytes().len());
    let reports = first.reshare(&mut meter, &key, &[1, 2, 3, 5, 6, 8, 10], &mut second, &mut Honest).unwrap();
    let moved = second.certify(&reports, Some(&key));
    assert_eq!(moved.public_key(), key.public_key());
    sign(&mut second, &mut Meter::new(5), &moved, b"signed by 3 of 5");
    println!("3 of 5 signed under the same key after resharing, which the counts below leave out");
    for phase in [Phase::Keygen, Phase::Offline, Phase::Online, Phase::Reshare] {
        let tally = meter.of(phase);
        let sent = tally.sent.iter().max().unwrap();
        println!(
            "{phase:?}: {} runs, {} rounds, {sent} bytes from the busiest party",
            tally.begun, tally.rounds
        );
    }
}
