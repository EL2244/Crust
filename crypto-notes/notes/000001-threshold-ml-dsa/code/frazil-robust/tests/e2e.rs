//! Signing in calm and with holders left out.
mod common;

use common::World;
use frazil_robust::coordinator::{Answer, Turn};
use harness::{Meter, seed::Seeds};

fn signs(mut w: World, count: usize) -> World {
    let mut m = Meter::new(w.p.n);
    (0..count).for_each(|i| drop(w.sign(&mut m, b"ctx", &[i as u8]).unwrap()));
    w
}

#[test]
fn dealt_batches_sign_in_calm() {
    for f in 1..4 {
        let c = signs(World::dealt(f, Seeds::Run(1), true), 40).coordinator.counts();
        assert!(
            c.events == 0 && c.disputes == 0 && (0.4..0.75).contains(&(c.passed as f64 / c.tested as f64)),
            "{c:?}"
        );
    }
}

#[test]
fn silent_holders_are_left_out() {
    for (f, silent) in [(1, 0b10), (2, 0b101), (2, 0b100_0000)] {
        let mut w = World::dealt(f, Seeds::Run(2), true).small(6);
        let mut m = Meter::new(w.p.n);
        w.sign(&mut m, b"", b"first").unwrap();
        w.silent = silent;
        let w = signs(w, 12);
        assert!(w.coordinator.named() == 0 && w.coordinator.active() == w.p.all() & !silent);
    }
}

#[test]
fn real_batches_sign_among_all_and_among_fewer() {
    for (f, out) in [(1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 2)] {
        let mut w = World::dealt(f, Seeds::Run(3), false).small(6);
        w.short = f == 3;
        w.choose(|c| c.preparers >>= out);
        let c = signs(w, 6).coordinator.counts();
        assert!(c.events + c.lost + c.disputes == 0, "{c:?}");
    }
}

#[test]
fn a_coordinator_on_old_bytes_draws_other_late_bytes_on_new_salts() {
    let late = |salt: u8| {
        let mut c = World::dealt(1, Seeds::Run(4), false).coordinator;
        let Ok(Turn::Send(first)) = c.prepare(3, true) else { panic!() };
        let one = |from| Answer { from, number: first.number, bytes: vec![salt * (from == 0) as u8; 64] };
        let Ok(Turn::Send(next)) = c.round(&[0, 1, 2, 3].map(one)) else { panic!() };
        seed_engine::name::Request::decode(&next.to[0].1[1..]).unwrap().body
    };
    assert!(late(1) == late(1) && late(1) != late(2));
}
