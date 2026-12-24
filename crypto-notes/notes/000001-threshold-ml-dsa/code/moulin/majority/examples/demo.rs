//! Key generation, preprocessing, signing with a cheater, and resharing, ending in stock verifiers.
#![allow(clippy::result_large_err)]
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_majority::select::Selector;

fn main() {
    let (mut world, mut meter) = (run::World::new(12, Seeds::Fresh), Meter::new(12));
    let committee = world.committee(3, 0, 5);
    let shared = world.keygen(&mut meter, &committee, 0).ok().expect("key generation");
    println!("Five parties made a key with no dealer.");
    let (signed, _) = world.serve(&mut meter, &shared, 0, &mut Selector::new(5, 3, 8), false, 1).unwrap();
    println!("Three of them prepared 8 attempts and made {signed} signatures that stock verifiers accept.");

    let (mut cheating, mut selector) = (Meter::new(12), Selector::new(5, 3, 8));
    cheating.tamper(|hop, mut message| {
        if hop.phase == Phase::Offline && hop.step == 5 && hop.party == 1 && hop.from_party {
            // The byte after two view tags and the zero bytes.
            message[144] ^= 1;
        }
        Some(message)
    });
    let (signed, failures) = world.serve(&mut cheating, &shared, 0, &mut selector, false, 1).unwrap();
    println!(
        "Party 2 opened a false product. After {failures} failed batch the coordinator named {:?},",
        selector.named()
    );
    println!("and the next batch, of 4 attempts, made {signed} signatures without it.");

    let next = world.committee(5, 5, 7);
    let refused = world.reshare(&mut meter, &shared, 0, &[1, 2], &next, 5).is_err();
    println!("The coordinator refuses a resharing from two parties: {refused}.");
    let moved = world.reshare(&mut meter, &shared, 0, &[1, 3, 5], &next, 5).ok().expect("resharing");
    let (signed, _) = world.serve(&mut meter, &moved, 5, &mut Selector::new(7, 5, 8), false, 1).unwrap();
    println!(
        "Three moved it to a committee of 5 of 7, which made {signed} signatures under the same public key."
    );
}
