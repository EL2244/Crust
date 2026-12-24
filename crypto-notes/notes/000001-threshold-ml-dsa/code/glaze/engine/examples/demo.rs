//! Eight signers make a pool's coins on the lattice engine with no dealer, open the links, check their MACs and sign
//! once; then a false share of one opening is refused by the engine's final check.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, glaze_run};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::engine::Lattice;

const BLOCKS: usize = 6;

fn honest() -> Result<(), Fail> {
    let (seeds, mut meter) = (Seeds::Fresh, Meter::new(8));
    let (group, keys) = common::deal(8, seeds)?;
    meter.begin(Phase::Offline);
    let (mut signers, set, pre) = common::pool::<Lattice>(&mut meter, &group, keys, BLOCKS, seeds, &|_| {})?;
    let tally = meter.of(Phase::Offline).clone();
    let sig = glaze_run::sign(&mut meter, &group, &mut signers, &set, &pre, &mut 0, b"a message", seeds, 0)?;
    harness::stock::assert_verifies(&group.public().pk, &[], b"a message", &sig);
    println!(
        "8 of 8 made a pool of {} attempts in {} rounds, the busiest signer sending {} bytes and receiving {}, and signed.",
        BLOCKS * group.per_block(),
        tally.rounds,
        tally.sent.iter().max().unwrap_or(&0),
        tally.received.iter().max().unwrap_or(&0)
    );
    Ok(())
}

fn main() {
    // By chance an honest session of the engine ends early or a pool gives no signature, under 1% of the time.
    honest().or_else(|_| honest()).or_else(|_| honest()).expect("an honest run signs");
    let mut meter = Meter::new(8);
    meter.tamper(|hop, mut message| {
        if hop.phase == Phase::Offline && hop.step == 5 && hop.party == 2 && hop.from_party {
            message[0] ^= 1;
        }
        Some(message)
    });
    let refusal =
        common::whole::<Lattice>(&mut meter, 8, 1, Seeds::Fresh).expect_err("the final check refuses");
    assert!(matches!(&refusal, Fail::Party(_, why) if why.contains("Openings")), "{refusal:?}");
    println!("With one signer's share of one opening changed, the pool ends: {refusal:?}.");
}
