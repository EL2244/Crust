//! A string from ROOM on gives way to its spare, in lock keys and in kits.
#![cfg(feature = "lab")]
#[path = "common/hand.rs"]
#[allow(dead_code)]
mod hand;

use hand::Hand;
use harness::seed::Seeds;
use outside_tables::key::Share;
use outside_tables::pairs::Pairs;
use outside_tables::streams::phi;
use seed_engine::hash;
use seed_engine::keys::{Keys, deal};
use seed_engine::large::{self, ROOM};
use seed_engine::pieces::Pieces;

/// The points in a slot of count strings from a block on, and how many strings were refused.
fn points(keys: &Keys, x: &mut Pieces, block: usize, count: usize, slot: usize) -> (Vec<u64>, usize) {
    let (mut out, mut words, mut refused) = (vec![0; count], vec![0; count.next_multiple_of(2)], 0);
    for at in 0..x.sets().len() {
        x.read(at, &[(block, words.len() / 2)], &mut words);
        for i in 0..count {
            let good = if words[i] < ROOM { words[i] } else { x.spare_under(at, 4 * block + 2 * i, ROOM) };
            refused += (words[i] >= ROOM) as usize;
            out[i] = large::add(out[i], large::mul(good % large::P, phi(x.sets()[at], keys.me, slot)));
        }
    }
    (out, refused)
}

#[test]
fn lock_keys_take_spares() {
    let h = Hand::among_four(0, 1);
    let pairs = Pairs::deal(&h.p, &h.w.seeds.get("pairs", 0, 0));
    let keys = |run| deal(&h.w.terms, &[5; 64], &Seeds::Run(run).get("set-up", 0, 0));
    let share = |on: &Keys| {
        Share::dealt(frazil::lab::deal(&h.p.inner, &keys(0).unwrap(), &[2; 64]).0.remove(0), on, &pairs[0])
    };
    let name = hash::digest("frazil-outside/lock", &[share(&keys(0).unwrap()[0]).record().kid()]);
    let lock = |on: &Keys, slot| points(on, &mut Pieces::new(on, &name), 0, 4, slot);
    let on = (0..).map(|run| keys(run).unwrap().remove(0)).find(|on| lock(on, 0).1 > 0).unwrap();
    assert!((0..2).all(|slot| share(&on).locks()[slot].p == lock(&on, slot).0));
}

#[test]
fn kits_take_spares() {
    let mut h = Hand::among_four(0, 1);
    h.prepare([1, 512, 1]);
    let keys = deal(&h.w.terms, &[5; 64], &h.w.seeds.get("set-up", 0, 0)).unwrap();
    let (b, count, mut refused) = (&h.batches[0], h.p.wires()[0] + 1, 0);
    for (on, made) in keys.iter().zip(&b.made) {
        let mut x = Pieces::new(on, &hash::digest("frazil-outside/pieces", &[&b.rid]));
        for (y, wires) in made.wires.iter().enumerate() {
            let want = points(on, &mut x, (1 << 30) + 128 * y, count, y % 2);
            // The first string is a coin, and the batch adds an opened value to the second.
            assert!(wires.p[1..] == want.0[2..]);
            refused += want.1;
        }
    }
    assert!(refused > 0);
}
