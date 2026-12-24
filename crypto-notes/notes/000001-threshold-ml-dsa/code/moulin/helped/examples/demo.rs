//! Key generation, a batch whose helpers then leave, signing by T parties alone, and resharing. Stock
//! verifiers check the first signature before the resharing, and each signature after it.
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_helped::committee::batch;

fn main() {
    let (mut world, mut meter) = (run::World::new(8, Seeds::Fresh), Meter::new(8));
    let committee = world.committee(3, 2, 0, 5);
    let shared = world.keygen(&mut meter, &committee, 0).ok().expect("key generation");
    println!("Five parties made a key that three can use, and that two corrupt parties cannot.");
    let task = batch(&shared, &[1, 2, 3, 4, 5], &[1, 3, 5], 16, 0, 0).unwrap();
    let mut ready = world.prepare(&mut meter, &shared, 0, &task).ok().expect("batch");
    (world.nodes[1].ready, world.nodes[3].ready) = (None, None);
    let (attempts, message) = (ready.batch().left(), run::framed(b"", b"hello"));
    let signatures = world.sign_short(&mut meter, &mut ready, 0, &task, &attempts, &message).ok().unwrap();
    stock::assert_verifies(shared.key.bytes(), b"", b"hello", &signatures[0]);
    println!(
        "All five prepared 16 attempts, and two left. Three signed in four rounds, and stock verifiers accept."
    );
    let next = world.committee(2, 1, 5, 3);
    let moved = world.reshare(&mut meter, &shared, 0, &[1, 3, 5], &next, 5).ok().expect("resharing");
    let (signed, _) = world.serve(&mut meter, &moved, 5, &mut run::selector(&next, 16), false, 1, 1).unwrap();
    assert!(signed > 0);
    println!(
        "Three parties moved the key to 2 of 3, who made {signed} signatures, in six rounds after each miss."
    );
}
