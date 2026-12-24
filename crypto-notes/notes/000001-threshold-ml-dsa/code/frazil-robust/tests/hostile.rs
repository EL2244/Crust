//! A changed letter or answer causes no panic and no false signature, and it costs only the holder on this link.
mod common;

use common::{World, once};
use frazil_robust::{Share, letter};
use harness::hostile::{Watch, altered, campaign};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::{Keys, Long};

#[global_allocator]
static WATCH: Watch = Watch;

/// One stored key serves all runs of a campaign.
fn stored(f: usize) -> impl Fn(Seeds) -> World + Sync {
    let (seeds, mut m) = (Seeds::Run(1), Meter::new(3 * f + 1));
    let keys = common::real_set_up(&mut Meter::new(3 * f + 1), f, Long::Aes, seeds);
    m.begin(harness::meter::Phase::Keygen);
    let shares = common::generate(&mut m, &keys, seeds);
    let bytes: Vec<_> = shares.iter().zip(&keys).map(|(s, k)| (s.encode(), k.encode())).collect();
    move |coins| {
        let shares = bytes.iter().map(|b| Share::decode(&b.0).unwrap()).collect();
        let mut w =
            World::with(shares, bytes.iter().map(|b| Keys::decode(&b.1).unwrap()).collect(), seeds, coins);
        (w.short, w.last) = (true, 12);
        w.choose(|c| c.certify = true);
        w.small(5)
    }
}

/// Holders that are out lie on the changed link or among the liars, and each event has put one of them out. The change
/// counts as refused if it has cost its holder.
fn end(w: &World, liars: u32) -> Result<(), ()> {
    let out = w.p.all() & !w.coordinator.active();
    assert_eq!(out & !(altered().map_or(0, |hop| 1 << hop.party) | liars), 0);
    assert_eq!(w.coordinator.counts().events, out.count_ones() as u64);
    if out & !liars == 0 { Ok(()) } else { Err(()) }
}

#[test]
fn batches() {
    let world = stored(1);
    let run = |m: &mut Meter, coins| {
        // The bounds on time and memory come from the honest run, so it also plays the disputes that a change can start.
        for count in [9, 17].into_iter().filter(|_| altered().is_none()) {
            let mut w = world(coins);
            w.lie = Some(once(1, letter::STEP, count, 9));
            w.batch(&mut Meter::new(4));
        }
        let mut w = world(coins);
        w.apart = Some(Meter::new(4));
        w.batch(m);
        w.sign(&mut Meter::new(4), b"", b"m").unwrap();
        end(&w, 0)
    };
    campaign(|| Meter::new(4), run).assert_clean();
}

#[test]
fn lists() {
    let world = stored(1);
    let run = |m: &mut Meter, coins| {
        let mut w = world(coins);
        (w.size, w.last) = (10, 1);
        w.batch(&mut Meter::new(4));
        (0..2).for_each(|_| drop(w.sign(m, b"", b"m")));
        end(&w, 0)
    };
    campaign(|| Meter::new(4), run).assert_clean();
}

/// The meter sees the steps that follow a lie of holder 1.
fn after(kind: u8, count: usize, at: isize) {
    let world = stored(2);
    let run = |m: &mut Meter, coins| {
        let mut w = world(coins);
        (w.lie, w.size) = (Some(once(1, kind, count, at)), 3);
        w.apart = Some(std::mem::replace(m, Meter::new(7)));
        w.sign(&mut Meter::new(7), b"", b"m").unwrap();
        *m = w.apart.take().unwrap();
        end(&w, 2)
    };
    campaign(|| Meter::new(7), run).assert_clean();
}

#[test]
fn disputes_on_lists() {
    after(letter::NEXT, 2, 5);
}

#[test]
fn dead_batches() {
    after(letter::STEP, 9, 9);
}

#[test]
fn accounts_in_an_audit() {
    after(letter::SUMS, 1, -1);
}
