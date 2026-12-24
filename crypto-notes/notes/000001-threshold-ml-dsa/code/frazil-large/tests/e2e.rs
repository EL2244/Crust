//! Signing under the stock verifiers, with signer sets that change.
mod common;

use common::World;
use frazil_large::profile::{BOTH, Profile};
use harness::meter::Phase::{Offline, Online};
use harness::{Meter, seed::Seeds};

fn signs(mut w: World, count: usize) -> f64 {
    let mut m = Meter::new(w.p.terms.n);
    for i in 0..count {
        w.sign(&mut m, &w.signers(i), b"ctx", &[i as u8]).unwrap();
    }
    let (c, most) = (w.coordinator.counts, |x: &[u64]| *x.iter().max().unwrap());
    let (on, off) = (m.of(Online), m.of(Offline));
    println!("{} of {}: {c:?}, {} and {} bytes", w.p.t, w.p.terms.n, most(&on.sent), most(&off.sent));
    assert!(on.rounds == 3 * c.lists || w.p.chain);
    println!("{} rounds", on.rounds as f64 / count as f64);
    assert!(w.parties.iter().all(|p| p.used() == w.made * w.sizes[0] as u64));
    c.passed as f64 / c.tested as f64
}

#[test]
fn ideal_batches_sign_at_the_rate_of_the_proof() {
    let rate = signs(World::ideal(&Profile::row(5, 7, 2).unwrap(), Seeds::Run(1), (0, 0)), 150);
    assert!((rate - 0.584).abs() < 0.1);
    for (t, n, f) in [(9, 13, 4), (17, 25, 8), (34, 50, 16), (67, 100, 33)] {
        signs(World::ideal(&Profile::row(t, n, f).unwrap(), Seeds::Run(2), (0, 0)).small(5, 7), 3);
    }
}

#[test]
fn chains_sign_with_one_body_a_round_and_with_all_at_once() {
    for (t, n, f, count) in [(5, 7, 2, 60), (17, 25, 8, 6), (67, 100, 33, 2)] {
        for width in [1, 3] {
            let mut w =
                World::ideal(&Profile::row(t, n, f).unwrap().chained(), Seeds::Run(4), (0, 0)).small(9, 30);
            w.coordinator.reschedule(3, width).unwrap();
            signs(w, count);
        }
    }
}

#[test]
fn real_batches_sign_on_a_generated_key() {
    for (t, n, f) in [(5, 7, 2), (9, 13, 4)] {
        let p = Profile::row(t, n, f).unwrap();
        signs(World::made(&mut Meter::new(n), &p, Seeds::Run(3)).small(p.values(), p.values()), 6);
    }
}

/// The formula of the benchmark against what a holder has after real batches, with one holder away and with none. The
/// sizes of a coin and of the wires of a load are taken from the specification.
#[test]
fn the_bytes_of_a_pool_are_those_of_its_items() {
    for p in [Profile::row(5, 7, 2).unwrap(), Profile::row(5, 7, 2).unwrap().with_absent()] {
        let (mut w, m) =
            (World::dealt(&mut Meter::new(7), &p, Seeds::Run(5)).small(5, 5), &mut Meter::new(7));
        if p.absent {
            w.seat(&[1, 2, 3, 4, 5, 6]);
        }
        [true, false].iter().for_each(|kits| w.batch(m, *kits).unwrap());
        let mut bits = if p.absent { 8 * 17 * BOTH + 23 * w.parties[1].turns().len() / 2 + 512 } else { 0 };
        for _ in 0..5 {
            let (attempt, _, kit) = w.coordinator.draw();
            let (x, y) = (w.parties[1].attempt(&attempt).unwrap(), w.parties[1].kit(&kit).unwrap());
            bits += 17 * x.u.len() + 23 * x.mu.len() + 14 * x.w.len() + 256 * (x.blinds.len() + 1);
            bits += 8 * x.d.len() + if x.load == [0; 64] { 0 } else { 512 };
            bits += 64 * (y.rho.len() + y.cover.len() + y.bits.len());
        }
        assert_eq!([w.pool_bytes(), w.pooled], [bits / 8; 2]);
    }
}

#[test]
fn keys_of_three_send_less_in_batches_of_attempts_and_chains_sign_on_them() {
    let sent = |p: Profile| {
        let (mut w, mut bytes) = (World::dealt(&mut Meter::new(13), &p, Seeds::Run(4)).small(12, 24), [0; 2]);
        for kits in [false, true] {
            let mut m = Meter::new(13);
            w.batch(&mut m, kits).unwrap();
            bytes[kits as usize] = m.of(Offline).sent.iter().sum::<u64>();
        }
        (0..3).for_each(|i| drop(w.sign(&mut Meter::new(13), &w.signers(i), b"", &[i as u8]).unwrap()));
        bytes
    };
    let p = Profile::row(9, 13, 4).unwrap().chained();
    let (pairs, three) = (sent(p), sent(p.on_groups()));
    assert!(10 * three[0] < 9 * pairs[0] && three[1].abs_diff(pairs[1]) < 100, "{pairs:?} {three:?}");
}
