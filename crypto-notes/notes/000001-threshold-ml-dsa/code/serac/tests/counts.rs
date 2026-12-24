//! What the benchmark counts.
mod common;

use common::{World, keys};
use harness::meter::Phase;
use harness::seed::Seeds;
use harness::{Meter, Setting, bench};
use seed_engine::keys::Long;
use serac::Abort;
use serac::coordinator::Want;
use serac::party::{CLOSE, ENTRY};
use serac::profile::Profile;
use std::cell::RefCell;
use std::rc::Rc;

/// Attempts start in the order of the list of ready ones. The run ends when a top ahead was refused beside a signature.
#[test]
fn accept_counts_the_attempts_up_to_the_one_that_signs() {
    let mut w = World::dealt(&Profile::row(2, 3, 1, 2).unwrap(), Long::Aes, Seeds::Run(11));
    for i in 0u32..300 {
        let (ready, batches, tried) = (w.coordinator.ready(), w.batches, w.coordinator.counts.tried);
        let (last, mut m) = (Rc::new(RefCell::new(Vec::new())), Meter::new(3));
        let seen = last.clone();
        m.tamper(move |hop, b| {
            if !hop.from_party {
                seen.replace(b.clone());
            }
            Some(b)
        });
        w.sign(&mut m, b"", &i.to_le_bytes(), [64, 32, 128]).unwrap();
        if w.batches != batches {
            continue;
        }
        let last = last.take();
        let head = last.chunks(ENTRY).find(|e| e[0] != CLOSE).unwrap();
        let signs = ready.iter().rev().position(|x| x.0.0[..8] == head[1..9] && x.0.1 == head[9] as usize);
        let rows = bench::rows("test", &Setting::new(2, 3, 1), &[m]);
        let made = rows.iter().find(|r| r.what == "accept").unwrap().runs;
        assert_eq!(made, signs.unwrap() as u64 + 1);
        if w.coordinator.counts.tried - tried > made {
            return;
        }
    }
    panic!("no top ahead was refused beside a signature");
}

/// A holder refuses at the start, so the coordinator has only made its plan. Then it expands a key.
#[test]
fn plan_and_expanded_key_count_for_the_coordinator() {
    let (p, seeds, mut m) = (Profile::row(2, 3, 1, 2).unwrap(), Seeds::Fixed("plan"), Meter::new(3));
    let profiles = [p, p, Profile::row(3, 4, 1, 2).unwrap()];
    m.begin(Phase::Keygen);
    let keys = keys::set_up(&p, Long::Aes, seeds);
    let end = keys::generate_with(&mut m, &profiles, &keys, seeds, 0, 0, &mut |_, _, _| {});
    let plan = m.of(Phase::Keygen).coordinator_cpu;
    assert!(end.err() == Some(Abort::Order) && plan > 0.0);
    World::counted(&mut m, keys::dealt(&p, &keys, seeds), keys, seeds);
    assert!(m.of(Phase::Keygen).coordinator_cpu > plan);
}

/// The coordinator keeps two kits for each nonce of the first kind, and books those that are left over late.
#[test]
fn kits_of_the_first_kind_count_by_whole_pools() {
    for (t, n) in [(2, 3), (3, 4)] {
        let (mut w, sizes) =
            (World::dealt(&Profile::row(t, n, 1, 2).unwrap(), Long::Aes, Seeds::Fixed("pools")), [16, 8, 32]);
        w.batch(&mut Meter::new(n), Want::Kits, sizes[2]).unwrap();
        assert_eq!(w.kits_for_a_nonce([0; 3], sizes), None);
        while w.batches[2] < 2 {
            let message = w.coordinator.counts.started.to_le_bytes();
            w.sign(&mut Meter::new(n), b"", &message, sizes).unwrap();
        }
        let c = w.coordinator.counts;
        assert_eq!(w.kits_for_a_nonce([0; 3], sizes), (t == 2).then_some(2.0));
        assert!(t != 2 || c.kits + c.lost.1 < 2 * (c.nonces + c.lost.0));
    }
}

/// In the first kind a pool that no nonce names goes with its kits once a later pool stands.
#[test]
fn the_kits_of_an_idle_pool_count_as_lost() {
    for (t, n, lost) in [(2, 3, 4), (3, 4, 0)] {
        let mut w = World::dealt(&Profile::row(t, n, 1, 2).unwrap(), Long::Aes, Seeds::Fixed("idle"));
        for count in [4, 6] {
            w.batch(&mut Meter::new(n), Want::Kits, count).unwrap();
        }
        assert_eq!(w.coordinator.lacks(1, 3), Want::Nonces);
        assert_eq!(w.coordinator.counts.lost, (0, lost));
        assert_eq!(w.coordinator.free(0).1.len() as u64, 10 - lost);
    }
}

/// On these seeds a signature comes before the last batch, so a run in which no attempt can pass ends too.
#[test]
fn a_signature_takes_few_batches() {
    for (t, n) in [(2, 3), (3, 4)] {
        let mut w = World::dealt(&Profile::row(t, n, 1, 2).unwrap(), Long::Aes, Seeds::Fixed("few"));
        w.last = 4;
        w.sign(&mut Meter::new(n), b"", b"m", [6, 6, 24]).unwrap();
    }
}
