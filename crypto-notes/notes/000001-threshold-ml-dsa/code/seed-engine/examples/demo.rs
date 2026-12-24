//! Five parties set up their seeds, add dealt numbers on shared bits, and make bits, trits and sums modulo q. Then
//! false replies fail a batch at all of them.
#[path = "../tests/common/mod.rs"]
mod common;

use common::programs::{Adder, Exact};
use common::{Moves, Turn, batch, generated, honest, parties, terms};
use harness::seed::Seeds;
use harness::{Meter, Phase};

fn main() {
    let (terms, parties, seeds, mut m) = (terms(5, 2), parties(2, 5, 5), Seeds::Fresh, Meter::new(5));
    let keys = generated(&mut m, &terms, seeds);
    let terms = keys[0].terms;
    let adder = Adder::new(&terms, parties, 1000).expect("a program");
    adder.check(&honest(&mut m, &keys, &adder, seeds, 0).expect("a pass"));
    let tally = m.of(Phase::Offline);
    println!("the adder passed in {} rounds, with {:?} bytes sent", tally.rounds, tally.sent);
    let exact = Exact::new(&terms, parties, 44).expect("a program");
    exact.check(&honest(&mut m, &keys, &exact, seeds, 1).expect("a pass"));
    println!("squares, cubes and sums passed");
    let mut lie = |turn: Turn| turn.replies.iter_mut().for_each(|r| r[0] ^= (turn.step == 3) as u8);
    let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
    let end = batch(&mut m, &keys, &adder, seeds, 2, moves);
    assert_eq!(end.passed(&[0, 1, 2, 3, 4]), 0);
    println!("false replies were refused: {:?}", end.ends[0].err());
}
