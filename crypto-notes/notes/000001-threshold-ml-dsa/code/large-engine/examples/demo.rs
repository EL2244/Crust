//! Twenty-five holders set up pair keys and run a batch with each kind of place. Then the check finds one false point.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Play, batch, holds, honest, mixed, set_up};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use large_engine::points::Terms;

fn main() {
    let (t, seeds, mut m) = (Terms::most(25, 8), Seeds::Fresh, Meter::new(25));
    let keys = set_up(&mut m, &t, seeds).expect("pair keys");
    let (plan, inputs, wires) = mixed(&t, false, seeds);
    let runs = honest(&mut m, &keys, &plan, inputs.clone(), seeds);
    assert!(holds(&t, &runs, &wires));
    let tally = m.of(Phase::Offline);
    println!("the batch passed in {} rounds, with {} bytes from holder 0", tally.rounds, tally.sent[0]);
    let bend = Box::new(|r: usize, x: &mut Vec<Vec<u8>>| {
        x[24].iter_mut().skip(32).take(1).for_each(|b| *b ^= (r == 2) as u8)
    });
    #[allow(clippy::needless_update)]
    let ends = batch(&mut m, &keys, &plan, inputs, seeds, Play { bend: Some(bend), ..Play::default() });
    println!("one false point was refused: {:?}", ends.err().expect("a refusal"));
}
