//! The parties make a key with no dealer, a pool and a block of commitments, and sign until stock verifiers accept.
//! cargo run --release -p ogive --example demo
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::Run;
use common::keys::keygen;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use ogive::{Form, Plan};

fn main() {
    let cases = [
        (
            "Three signers, of whom two approve",
            Form::Three,
            7,
            2,
            3,
            0,
            Plan { places: 24, first: 8, later: 4, slots: 0 },
        ),
        (
            "Two pairs, of whom three approve",
            Form::Pairs,
            15,
            3,
            4,
            3,
            Plan { places: 16, first: 7, later: 2, slots: 0 },
        ),
        (
            "Two pairs with slots, of whom three approve",
            Form::Slots,
            16,
            3,
            4,
            3,
            Plan { places: 5, first: 1, later: 1, slots: 3 },
        ),
    ];
    for (name, form, row, t, n, team, plan) in cases {
        let mut meter = Meter::new(n);
        let w = keygen(&mut meter, form, row, t, n, team, Seeds::Fresh).unwrap();
        let mut run = Run::new(&mut meter, w, (1 << n) - 1, Seeds::Fresh).unwrap();
        run.pool(&mut meter, 64, 128).unwrap();
        run.stock(&mut meter, 64).unwrap();
        let signed = (0..5u8).filter(|m| run.sign(&mut meter, plan, b"", &[*m]).unwrap().is_some()).count();
        assert_eq!(signed, 5);
        let online = meter.of(Phase::Online);
        println!(
            "{name}: {signed} signatures that stock verifiers accept, in {} rounds and {} bytes from party 1 after \
             the messages, on {} of 64 commitments.",
            online.rounds,
            online.sent[0],
            64 - run.c.free()
        );
    }
}
