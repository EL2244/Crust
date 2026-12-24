//! A set-up, a key generation, batches and signatures in both forms, at 3 of 5 and then at 3 of 7 on slots, where five
//! holders approve and the signers change with each message.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use harness::meter::Phase::{Keygen, Offline, Online};
use harness::{Meter, seed::Seeds};
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::Long;

fn main() {
    let both = [Form::Exact, Form::Coarse];
    let plain = both.map(|form| Profile::row(form, 2, 5, 3));
    let in_turns = both.map(|form| Profile::packed(form, 2, 3)?.approved_by(2));
    for p in plain.into_iter().chain(in_turns) {
        let p = p.expect("a row");
        let mut m = Meter::new(p.n);
        let mut world = common::World::generated(&mut m, &p, Long::Aes, Seeds::Fresh).expect("a key");
        for (turn, message) in ["one", "two", "three"].iter().enumerate() {
            if p.approvers > 0 {
                world.take_turn(turn);
            }
            world.sign(&mut m, b"", message.as_bytes(), 8).expect("a signature");
        }
        let most = |phase| m.of(phase).sent.iter().max().unwrap() / 1000;
        println!(
            "{:?}, {} of {}: three signatures verify; {} batches; the busiest party sent {} kB for the key, {} kB in \
             batches and {} kB after the messages",
            p.form,
            p.t(),
            p.n,
            world.batches,
            most(Keygen),
            most(Offline),
            most(Online)
        );
    }
}
