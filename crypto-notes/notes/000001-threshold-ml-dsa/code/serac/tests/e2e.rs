//! Signatures on real batches, under the stock verifiers.
mod common;

use common::World;
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::keys::Long;
use serac::coordinator::Want;
use serac::profile::Profile;
use serac::{Abort, Party};

fn signs(t: usize, n: usize, f: usize, stages: usize, long: Long, count: u64) {
    let p = Profile::row(t, n, f, stages).unwrap();
    let (mut w, mut m) = (World::dealt(&p, long, Seeds::Run(stages as u64)), Meter::new(n));
    for i in 0..count {
        w.sign(&mut m, b"context", &i.to_le_bytes(), [6, 2 * p.cores.slots.max(2), 12]).unwrap();
    }
    println!("{t} of {n}: {:?} {:?}", w.coordinator.counts, w.batches);
}

#[test]
fn on_slots() {
    signs(3, 4, 1, 1, Long::Aes, 5);
    signs(5, 7, 2, 2, Long::Keccak, 5);
    signs(7, 10, 3, 3, Long::Aes, 5);
    signs(9, 13, 4, 2, Long::Aes, 5);
}

#[test]
fn all_sign_on_one_slot() {
    signs(3, 3, 1, 2, Long::Aes, 4);
    signs(5, 5, 2, 3, Long::Aes, 4);
}

#[test]
fn with_helpers_that_deposit() {
    signs(2, 3, 1, 1, Long::Aes, 4);
    signs(3, 5, 2, 2, Long::Aes, 4);
}

#[test]
fn at_the_scale_384() {
    signs(5, 9, 4, 2, Long::Aes, 2);
}

#[test]
#[ignore = "hours of processor time"]
fn a_generated_key_signs_at_17_of_25() {
    let (p, mut m) = (Profile::row(17, 25, 8, 2).unwrap(), Meter::new(25).with_long_steps());
    let mut w = World::generated(&mut m, &p, Long::Aes, Seeds::Run(1)).unwrap();
    w.sign(&mut m, b"context", b"m", [9, 9, 4]).unwrap();
    println!("17 of 25: {:?} {:?}", w.coordinator.counts, w.batches);
}

/// Salts and messages of a batch that are played to the coordinator again give no items, and signing goes on.
#[test]
fn a_recorded_batch_does_not_pass_twice() {
    let cells = [(2, 3, 1), (3, 4, 1), (3, 5, 2), (5, 7, 2)];
    for ((t, n, f), want) in cells.into_iter().flat_map(|c| [(c, Want::Kits), (c, Want::Nonces)]) {
        let (seeds, sizes) = (Seeds::Fixed("again"), [6, 4, 12]);
        let mut w = World::dealt(&Profile::row(t, n, f, 2).unwrap(), Long::Aes, seeds);
        if want == Want::Nonces {
            w.batch(&mut Meter::new(n), Want::Kits, sizes[2]).unwrap();
        }
        let (salts, count) = (w.salts(&mut Meter::new(n), want).unwrap(), sizes[want as usize]);
        let request = w.coordinator.request(want, count, &salts).unwrap();
        let join = |(i, p): (usize, &mut Party)| p.join(&seeds.get("noise", i, 99), &request).unwrap();
        let (mut sent, mut rounds): (Vec<_>, _) =
            (w.parties.iter_mut().enumerate().map(join).collect(), vec![]);
        loop {
            let (replies, last) = w.coordinator.batch(&sent).unwrap();
            rounds.push(sent);
            let step = |(p, b): (&mut Party, &Vec<u8>)| if last { p.verdict(b) } else { p.step(b) }.unwrap();
            sent = w.parties.iter_mut().zip(&replies).map(step).collect();
            if last {
                break w.coordinator.passed(&sent).unwrap();
            }
        }
        w.coordinator.ask();
        assert_eq!(w.coordinator.request(want, count, &salts).unwrap(), request);
        let ends: Vec<_> = rounds.iter().map(|sent| w.coordinator.batch(sent).err()).collect();
        assert!(
            ends[..ends.len() - 1].iter().all(Option::is_none) && ends.last() == Some(&Some(Abort::Used))
        );
        for message in 0..2 {
            w.sign(&mut Meter::new(n), b"", &[message], sizes).unwrap();
        }
    }
}

#[cfg(feature = "whitened")]
#[test]
fn whitened_streams_sign() {
    signs(2, 3, 1, 2, Long::Whitened, 3);
    signs(5, 7, 2, 2, Long::Whitened, 3);
    let mut w = World::dealt(&Profile::row(3, 5, 2, 2).unwrap(), Long::Whitened, Seeds::Run(1));
    w.sign(&mut Meter::new(5), b"", b"m", [128, 128, 1024]).unwrap();
}
