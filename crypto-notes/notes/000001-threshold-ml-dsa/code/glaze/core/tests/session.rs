//! End to end through the coordinator, with real proofs: signatures that the stock verifiers accept.
#[allow(dead_code)]
mod common;
use glaze::dealer;
use glaze::session::Signer;
use harness::meter::Meter;
use harness::seed::Seeds;

#[test]
fn eight_of_eight_through_the_coordinator() {
    let (group, keys) =
        dealer::deal(8, 8, glaze_proof::Params::level192(), &harness::seed::fixed("glaze/test-deal", 1))
            .expect("dealt");
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let set: Vec<usize> = (0..8).collect();
    let mut meter = Meter::new(8);
    let seeds = Seeds::Fixed("glaze/test-session");
    let pre = common::prepare(&mut meter, &group, &mut signers, &set, 4, seeds, 0).expect("pool");
    let msg = b"one message";
    let mut next = 0;
    let sig =
        common::sign(&mut meter, &group, &mut signers, &set, &pre, &mut next, msg, seeds, 0).expect("signed");
    meter.signed_stock(&group.public().pk, &[], msg, &sig);
}
