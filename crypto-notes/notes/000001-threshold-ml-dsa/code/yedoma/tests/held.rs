//! The bytes that a party counts for what it holds.
#![cfg(feature = "lab")]
mod common;

use common::World;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use yedoma::items::{Name, Near, Part};
use yedoma::profile::Profile;

fn near(x: &Near) -> usize {
    let (residues, planes) = ([&x.a, &x.b, &x.zeta], [&x.lambda, &x.high, &x.low]);
    residues.iter().map(|v| 10 * v.len()).chain(planes.iter().map(|v| 64 * v.len())).sum()
}

fn part(x: &Part) -> usize {
    let all = [&x.y, &x.own].into_iter().chain(&x.summands);
    all.map(|v| 23 * v.len()).sum::<usize>() + near(&x.near)
}

/// A residue counts 23 bits modulo q and 10 modulo p, and a word of a plane 64.
#[test]
fn held_bytes_count_each_value_at_its_width() {
    for p in [Profile::least(1), Profile::packed(1)] {
        let mut w = World::dealt(&p, Long::Aes, Seeds::Fixed("held"));
        w.batch(&mut Meter::new(p.n), 3).unwrap();
        let batch = w.coordinator.ready().0[0].batch;
        for x in &w.parties {
            let mut bits = 0;
            for name in (0..256).map(|index| Name { batch, index }) {
                bits += x.part(&name).map_or(0, part) + x.gate(&name).map_or(0, |g| 23 * g.m.len());
                if let Some((low, _, fresh)) = x.attempt(&name) {
                    bits +=
                        low.w1.iter().map(|v| 64 * v.len()).sum::<usize>() + near(&low.near) + part(fresh);
                }
            }
            assert!(bits > 0 && x.held_bytes() == bits / 8);
        }
        w.discard();
        assert_eq!(w.parties[0].held_bytes(), 0);
    }
}
