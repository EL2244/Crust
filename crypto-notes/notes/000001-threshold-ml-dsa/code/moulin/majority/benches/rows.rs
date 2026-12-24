//! Benchmark rows: key generation, whole batches spent one attempt at a time, and resharing to a committee of equal size.
//! The argument plain leaves out packed batches. Batches of 32 give the cost of a later signature, and batches of 4 the
//! cost of a first one. Above 32 signers a plain batch takes 8 attempts at most, so that all parties fit one machine.
//! The sealed layer is on, unless the argument unsealed is given. The argument group=cheaters gives the rows
//! beside cheaters in place of these, always with the layer on, and reads neither plain nor unsealed.
//! The row void gives the share of prepared attempts that were void.
#![allow(clippy::result_large_err)]
#[path = "../support/cheaters.rs"]
mod cheaters;
#[path = "../support/run.rs"]
mod run;
#[path = "../support/void.rs"]
mod void;

use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench, stock};
use moulin_majority::committee::Shared;
use moulin_majority::select::Selector;

/// Spends batches of this size until one has signed.
fn spend(world: &mut run::World, on: &Shared, packs: bool, attempts: usize, meter: &mut Meter) {
    let (t, n) = (on.committee.t(), on.committee.n());
    while world.serve(meter, on, 0, &mut Selector::new(n, t, attempts), packs, 1).unwrap().0 == 0 {}
    meter.store(world.nodes[0].share.as_ref().unwrap().write().len() + run::batch_bytes(attempts));
}

fn main() {
    if std::env::args().any(|a| a == "group=cheaters") {
        return cheaters::rows();
    }
    let (repeats, sizes) = if bench::quick() { (1, &[8][..]) } else { (3, &[32, 4][..]) };
    let sealed = !std::env::args().any(|a| a == "unsealed");
    for (t, n) in bench::cells(&bench::CELLS[1..]) {
        let packs = Selector::new(n, t, 4)
            .pick(&Vec::from_iter(1..=n as u8))
            .map(|pick| Selector::new(n, t, 4).widen(&pick).1);
        let both = packs.unwrap() > 0 && !std::env::args().any(|a| a == "plain");
        let forms = if both { &[false, true][..] } else { &[false][..] };
        let size =
            |place: usize| sizes[place % sizes.len()].min(if t > 32 && place < sizes.len() { 8 } else { 32 });
        // One list of meters for each form and size. The first also counts key generation and resharing.
        let mut meters: Vec<Vec<Meter>> = (0..forms.len() * sizes.len()).map(|_| Vec::new()).collect();
        for repeat in 0..repeats {
            let mut world = run::World::new(2 * n, Seeds::Run(repeat));
            world.sealed = sealed;
            meters.iter_mut().for_each(|list| list.push(Meter::new(2 * n)));
            let (old, new) = (world.committee(t, 0, n), world.committee(t, n, n));
            world.one_key = true;
            let shared = world.keygen(meters[0].last_mut().unwrap(), &old, 0).ok().unwrap();
            for (place, list) in meters.iter_mut().enumerate() {
                spend(&mut world, &shared, forms[place / sizes.len()], size(place), list.last_mut().unwrap());
            }
            let set = Vec::from_iter(1..=t as u8);
            let moved = world.reshare(meters[0].last_mut().unwrap(), &shared, 0, &set, &new, n).ok().unwrap();
            // The new committee signs once under the same key, off the count.
            assert!(moved.key.bytes() == shared.key.bytes());
            while world
                .serve(&mut Meter::new(2 * n), &moved, n, &mut Selector::new(n, t, 4), both, 1)
                .unwrap()
                .0
                == 0
            {}
        }
        for (place, list) in meters.iter().enumerate() {
            let design = if forms[place / sizes.len()] { "moulin-packed" } else { "moulin-majority" };
            let setting =
                Setting::new(t, n, (t - 1) / 2).with("batch", size(place)).with("sealed", sealed as usize);
            bench::report(design, &setting, list);
            void::row(design, &setting, size(place), list).print();
            Row::exact(design, &setting, "verify-bytes", 3_309, "B").print();
            // Any signature under any key of this parameter set takes the verifier's whole path.
            let signer = stock::Signer::from_seed(stock::Set::MlDsa65, &[1; 32]);
            let (public, signature) = (signer.public_key(), signer.sign(b"", b"message"));
            Row::time(design, &setting, "verify-time", || {
                stock::ml_dsa(&public, b"", b"message", &signature)
            })
            .print();
        }
    }
}
