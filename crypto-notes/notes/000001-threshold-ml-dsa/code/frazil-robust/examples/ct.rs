//! The run for ct.sh: key generation, stored shares, batches among all and among 2f + 1, audits, lists, (Z1), (Z2),
//! disputes with a sketch, accounts and a dead batch at 3 of 4, and a batch, a list and a dispute at 5 of 7. signed.rs
//! plays the steps that follow a signed lie, and folds.rs those of a dead batch with folds.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{World, both, generate, in_bodies, once, real_set_up};
use frazil_robust::Share;
use frazil_robust::letter::{DISPUTE, NEXT, STEP, SUMS};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::{Keys, Long};

fn main() {
    let (seeds, mut m) = (Seeds::Run(1), Meter::new(4));
    for long in [Long::Aes, Long::Keccak] {
        let set_up = real_set_up(&mut m, 1, long, seeds);
        let shares = generate(&mut m, &set_up, seeds);
        let lies = [
            in_bodies(1, 400),
            once(1, NEXT, 2, 5),
            both(once(1, NEXT, 2, 5), once(1, DISPUTE, 1, 3)),
            once(1, STEP, 9, 9),
            once(1, STEP, 17, 9),
            once(1, SUMS, 1, -1),
        ];
        for (i, lie) in lies.into_iter().enumerate().filter(|x| (x.0 % 2 == 0) == (long == Long::Aes)) {
            let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
            let again = set_up.iter().map(|k| Keys::decode(&k.encode()).unwrap()).collect();
            let mut w = World::of(stored, again, seeds).small(if i == 4 { 2 } else { 3 });
            (w.short, w.lie) = (i > 0, Some(lie));
            w.choose(|c| c.certify = true);
            while w.coordinator.active() == 15 {
                w.last = w.batches + 1;
                w.sign(&mut m, b"", b"m");
            }
            if i == 1 {
                w.batch(&mut m);
            }
            println!("{i}: {:?}", w.coordinator.counts());
        }
    }
    let mut m = Meter::new(7);
    let mut w = World::made(&mut m, 2, Long::Aes, seeds).small(3);
    (w.short, w.last, w.lie) = (true, 1, Some(once(1, NEXT, 2, 5)));
    w.choose(|c| c.preparers >>= 1);
    w.sign(&mut m, b"", b"m");
    println!("5 of 7: {:?}", w.coordinator.counts());
}
