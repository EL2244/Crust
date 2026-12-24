//! Benchmark rows: key generation, whole batches spent one attempt at a time in four-round phases, and resharing from T
//! parties. Each cell takes the greatest f that it allows. Batches of 32 give the cost of a later signature, and
//! batches of 4 the cost of a first one. The setting pack is the packing factor, and 0 in a plain batch. The sealed
//! layer is on, unless the argument unsealed is given.
//! The row void gives the share of prepared attempts that were void.
#[path = "../support/run.rs"]
mod run;
#[path = "../../majority/support/void.rs"]
mod void;

use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench, stock};
use moulin_majority::select::Selector;

const CELLS: [(usize, usize); 8] = [(2, 3), (3, 5), (5, 9), (7, 10), (9, 25), (17, 25), (34, 100), (67, 100)];

/// The bytes of a ready batch at one signer, were it written out.
fn batch_bytes(attempts: usize, t: usize) -> usize {
    let attempt = 44 * (2_816 + 256 + 121 + 1_284 + 2_788) + 23 * (2_816 + 1_536 + 16 + 16 * t);
    (44 * (2_816 + 516) + 23 * 1_536 + attempts * attempt) / 8
}

fn main() {
    let (repeats, sizes) = if bench::quick() { (1, &[8][..]) } else { (3, &[32, 4][..]) };
    let sealed = !std::env::args().any(|a| a == "unsealed");
    for (t, n) in bench::cells(&CELLS) {
        let f = (t - 1).min((n - 1) / 2);
        let mut choice = Selector::with(n, t.max(2 * f + 1), f, 4);
        let pack = choice.pick(&Vec::from_iter(1..=n as u8)).map(|pick| choice.widen(&pick).1).unwrap();
        let mut meters: Vec<Vec<Meter>> = sizes.iter().map(|_| Vec::new()).collect();
        for repeat in 0..repeats {
            let mut world = run::World::new(2 * n, Seeds::Run(repeat));
            world.sealed = sealed;
            meters.iter_mut().for_each(|list| list.push(Meter::new(2 * n)));
            let (old, new) = (world.committee(t, f, 0, n), world.committee(t, f, n, n));
            world.one_key = true;
            let shared = world.keygen(meters[0].last_mut().unwrap(), &old, 0).ok().unwrap();
            for (list, &attempts) in meters.iter_mut().zip(sizes) {
                let meter = list.last_mut().unwrap();
                let mut spend = || {
                    world.serve(meter, &shared, 0, &mut run::selector(&old, attempts), true, usize::MAX, 1)
                };
                assert!((0..9).any(|_| spend().unwrap().0 > 0));
                meter.store(world.nodes[0].share.as_ref().unwrap().write().len() + batch_bytes(attempts, t));
            }
            let set = Vec::from_iter(1..=t as u8);
            world.reshare(meters[0].last_mut().unwrap(), &shared, 0, &set, &new, n).ok().unwrap();
        }
        for (list, &attempts) in meters.iter().zip(sizes) {
            let setting = Setting::new(t, n, f)
                .with("batch", attempts)
                .with("pack", pack)
                .with("sealed", sealed as usize);
            bench::report("moulin-helped", &setting, list);
            void::row("moulin-helped", &setting, attempts, list).print();
            // Any signature under any key of this parameter set takes the verifier's whole path.
            let signer = stock::Signer::from_seed(stock::Set::MlDsa65, &[1; 32]);
            let (public, signature) = (signer.public_key(), signer.sign(b"", b"message"));
            let verify = || stock::ml_dsa(&public, b"", b"message", &signature);
            Row::exact("moulin-helped", &setting, "verify-bytes", signature.len(), "B").print();
            Row::time("moulin-helped", &setting, "verify-time", verify).print();
        }
    }
}
