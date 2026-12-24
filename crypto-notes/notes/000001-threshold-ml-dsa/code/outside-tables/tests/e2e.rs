//! Keys, batches and signatures under the stock verifiers.
mod common;

use common::{KEYED, World};
use harness::meter::Phase;
use harness::{Meter, seed::Seeds};
use outside_tables::coordinator::Schedule;
use outside_tables::profile::Profile;
use seed_engine::keys::Long;
use std::{cell::Cell, rc::Rc};

#[test]
fn all_schedules_sign_for_changing_signers() {
    for (m, h, n, t, long) in [(3, 1, 3, 2, Long::Keccak), (4, 1, 5, 3, Long::Aes), (7, 2, 5, 5, Long::Aes)] {
        let (p, mut meter) = (Profile::row(m, h, n, t).unwrap(), Meter::new(m + n));
        let mut w = World::made(&mut meter, &p, long, Seeds::Run(1)).small(6);
        for (i, (width, early)) in
            [(1, false), (2, false), (0, false), (0, true), (3, true)].into_iter().enumerate()
        {
            w.coordinator.reschedule(Schedule { width, early, length: 6, least: 1 }).unwrap();
            w.short = i % 2 == 1;
            (0..3).for_each(|k| drop(w.sign(&mut meter, w.signers(i % 2), &[i as u8, k]).unwrap()));
        }
    }
}

/// A signer holds all items of a batch, which are the message of Take without its MAC and a digest for each attempt.
/// After a signature the list that took all attempts is still open beside the next batch, with its digests and seeds,
/// its picks and the kits that have no Answer.
#[test]
fn the_pool_is_what_take_brings() {
    for (m, h, seeds, kit) in [(3, 1, 323, 4611), (7, 2, 355, 4825)] {
        let (p, mut meter) = (Profile::row(m, h, 3, 2).unwrap(), Meter::new(m + 3));
        let mut w = World::made(&mut meter, &p, Long::Aes, Seeds::Run(2)).small(6);
        let (signers, last) = (w.signers(0), Rc::new(Cell::new(0)));
        let mut enrol = Meter::new(m + 3);
        enrol.begin(Phase::Offline);
        w.enrol(&mut enrol, signers).unwrap();
        assert_eq!(enrol.of(Phase::Offline).sent.iter().max(), Some(&(KEYED as u64)));
        let (order, seen) = (w.coordinator.order(signers, 6, true).unwrap(), last.clone());
        meter.tamper(move |hop, b| {
            if hop.phase == Phase::Offline && hop.party == m && !hop.from_party {
                seen.set(b.len());
            }
            Some(b)
        });
        w.batch(&mut meter, &order).unwrap();
        assert_eq!(w.nodes[m].signer().held()[..3], order.counts);
        let first = last.get() - 32 + 64 * 6;
        assert_eq!(w.pool, first);
        w.sign(&mut meter, signers, b"m").unwrap();
        let order = w.coordinator.order(signers, 6, true).unwrap();
        w.batch(&mut meter, &order).unwrap();
        let c = w.coordinator.counts;
        assert!(w.batches == 2 && c.lists == 1 && w.nodes[m].signer().held()[3] == 1);
        let list = KEYED + (seeds + 882 * c.masked + kit * (c.masked - c.tested)) as usize;
        assert_eq!(w.pool, first + last.get() - 32 + 64 * 6 + list);
    }
}
