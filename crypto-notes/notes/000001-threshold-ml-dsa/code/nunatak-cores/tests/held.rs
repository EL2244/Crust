//! The bytes that a party counts for what it holds.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod common;

use common::World;
use harness::{Meter, seed::Seeds};
use nunatak_cores::items::Name;
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::Long;

/// An element of F or K counts 256 bits, and a word of a plane 64.
#[test]
fn held_bytes_count_each_value_at_its_width() {
    for (form, width) in [(Form::Exact, 23), (Form::Coarse, 9)] {
        let p = Profile::row(form, 1, 3, 3).unwrap();
        let mut w = World::dealt(&p, Long::Aes, Seeds::Fixed("held"));
        w.batch(&mut Meter::new(3), 4).unwrap();
        w.coordinator.begin(b"", b"m").unwrap();
        let batch = w.coordinator.current().unwrap().0;
        for x in &w.parties {
            let words = |planes: &[Vec<u64>]| planes.iter().map(Vec::len).sum::<usize>();
            let items: Vec<_> = (0..32).filter_map(|index| x.item(&Name { batch, index })).collect();
            let attempts: Vec<_> = (0..8).filter_map(|k| x.attempt(&batch, k)).collect();
            assert_eq!(x.held(), (items.len(), attempts.len()));
            let mut bits = 0;
            for i in items {
                bits += 23 * i.points.len() + 3 * (i.g.len() + i.own.len()) + 64 * words(&i.bits);
            }
            for a in attempts {
                bits += width * a.difference.len() + 23 * a.joint.len() + 9 * a.mask.len();
                bits += 64 * words(&a.w) + 256 * (a.zeta.len() + a.bit_zeta.len() + 2);
            }
            assert_eq!(x.held_bytes(), bits / 8);
        }
        w.discard();
        assert_eq!(w.parties[1].held_bytes(), 0);
    }
}
