//! The greatest batches stay inside the bounds on spots, and the benchmark counts what a holder keeps and does.
mod common;

use common::World;
use frazil::items::MOST;
use frazil::key::GROUP_BYTES;
use frazil_robust::batch::Layout;
use frazil_robust::items::{Order, Source};
use frazil_robust::{Group, Profile};
use harness::meter::{Meter, Phase, Tally};
use harness::seed::Seeds;
use seed_engine::firm::spot::ENDS;
use seed_engine::firm::tally::Birth;
use seed_engine::keys::{Long, Terms};

#[test]
fn the_greatest_batches_have_plans() {
    let mut most = [0; 4];
    for (f, out, short) in (1..9).flat_map(|f| [(f, 0, false), (f, f, false), (f, 0, true), (f, f, true)]) {
        let p = Profile::robust(f).unwrap();
        let group = Group::decode(&[&p.encode()[..], &[0; GROUP_BYTES - 5]].concat()).unwrap();
        let body = Order { attempts: MOST[0], kits: MOST[1], coins: MOST[2], short, late: [0; 32] }.encode();
        let (kid, setup, preparers) = (group.kid, group.setup, p.all() >> out);
        let birth = Birth { kid, setup, preparers, body, held: [0; 64], salts: [0; 64] };
        let terms = Terms { n: p.n, f, holders: [0; 64], long: Long::Aes, slots: p.slots };
        let reach = Layout::new(&p, &terms, &Source::new(&group, birth).unwrap()).unwrap().1.reach();
        (0..4).for_each(|c| most[c] = reach[c].max(most[c]));
    }
    assert!(most[3] > ENDS[3] / 2, "{most:?}");
}

/// The widest value of each kind has the width that the count takes. Kept marks have one bit for each cell.
#[test]
fn the_count_of_packed_items_follows_the_stock() {
    for f in [1, 2, 4] {
        let mut w = World::dealt(f, Seeds::Run(3), false).small(5);
        w.short = true;
        w.batch(&mut Meter::new(w.p.n));
        let (packed, cells, stock) = (w.packed(1), w.p.cells(), w.parties[1].inside().1);
        let mut kinds = [(0, 0u128); 9];
        let mut add = |kind: usize, x: u128| kinds[kind] = (kinds[kind].0 + 1, kinds[kind].1 | x);
        for a in stock.0.iter().flat_map(|b| b.attempts.iter().flatten()) {
            a.data.lanes.iter().for_each(|&x| add(0, x.into()));
            a.data.u.iter().for_each(|&x| add(1, x.into()));
            a.data.shown.iter().for_each(|&x| add(2, x.into()));
            a.w.iter().for_each(|&x| add(3, x.into()));
            a.d.iter().for_each(|&x| add(4, x.into()));
        }
        for k in stock.0.iter().flat_map(|b| b.kits.iter().flatten()) {
            add(5, k.0.mask.into());
            add(6, k.0.told.shown.into());
            add(7, k.0.told.kept | 1 << (cells - 1));
            k.0.bits.iter().for_each(|&x| add(8, x.into()));
        }
        let coins: usize = stock.0.iter().map(|b| b.coins.iter().filter(|&&c| c).count()).sum();
        let widths = kinds.map(|k| 128 - k.1.leading_zeros() as usize);
        let bits: usize = kinds.iter().zip(widths).map(|(k, width)| k.0 * width).sum();
        assert_eq!(widths, [23, 49, 17, 14, 8, 49, 22, cells, w.p.small().m]);
        assert!(kinds[0].0 == 4 * 1280 && packed == (bits + coins).div_ceil(8) && w.pooled == packed);
    }
}

#[test]
fn the_count_takes_the_fullest_holder_after_any_batch() {
    let (mut w, mut m) = (World::dealt(1, Seeds::Run(3), true).small(5), Meter::new(4));
    w.sign(&mut m, b"", b"m").unwrap();
    w.batch(&mut m);
    let most = w.packed(3);
    assert!(w.pooled == most && most > w.packed(0));
    w.discard();
    w.batch(&mut m);
    assert!(w.pooled == most && most > w.packed(3));
}

/// Holder 0 hosts the coordinator, so its timed calls exceed those of holder 1 by the calls of the coordinator.
#[test]
fn each_call_of_a_role_is_on_the_meter() {
    let mut m = Meter::new(4).hosted_by(0);
    let mut w = World::made(&mut m, 1, Long::Aes, Seeds::Run(3)).small(5);
    w.short = true;
    w.batch(&mut m);
    let beside_rounds = |t: &Tally| (t.busy[1] - t.rounds, t.busy[0] - t.busy[1] - t.rounds);
    // Two last deliveries and Party::new at a holder, and Host::new and Coordinator::new at the coordinator.
    assert_eq!(beside_rounds(m.of(Phase::Keygen)), (3, 2));
    assert_eq!(beside_rounds(m.of(Phase::Offline)).1, 1);
}
