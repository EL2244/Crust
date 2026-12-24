//! Seven parties make a key with no dealer, for all sets of five, and one set signs on the engine's coins.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::glaze_run;
use glaze_keygen::Alone;
use harness::seed::Seeds;
use harness::{Meter, Phase};

fn main() {
    let (mut meter, seeds, set) = (Meter::new(7), Seeds::Fresh, [0, 2, 3, 5, 6]);
    let made = common::passing(&mut meter, &common::list(&[1, 101], &[]), seeds, &Alone);
    let made_in = meter.of(Phase::Keygen);
    println!("a certified key in {} rounds, {} bytes sent by party 0", made_in.rounds, made_in.sent[0]);
    let group = made.record.group(101, None).expect("a plain row");
    let mut signers = common::signers(&group, made.keys(101, &set, &Alone).expect("a listed set"));
    let pre = common::pool(&mut meter, &group, &mut signers, &set, 12, seeds, 0).expect("a pool");
    let sig = glaze_run::sign(&mut meter, &group, &mut signers, &set, &pre, &mut 0, b"m", seeds, 0);
    harness::stock::assert_verifies(&group.public().pk, &[], b"m", &sig.expect("signed"));
    println!("a signature by parties {set:?}, accepted by the stock verifiers");
    println!("a set of four is refused: {:?}", made.keys(101, &set[..4], &Alone).err());
}
