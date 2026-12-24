//! Early erasures, seen in the live blocks of the heap.
#[allow(dead_code)]
mod common;
#[path = "cases/erased.rs"]
mod erased;
#[path = "cases/live.rs"]
mod live;
use common::play::Play;
use glaze_joined::form::Form as Kind;
use glaze_lasting::layout::Layout;
use glaze_lasting::program::Program;
use live::holding;
use moulin_core::field::Fp;

/// The masks y go with Project, and the shares of the spare sums with the first openings.
fn masks_and_spare_sums_go(kind: Kind) {
    let mut p = Play::new(kind, 5, 1, 1, 1);
    p.upto(2);
    let y = p.hosts[0].signer.session().masks_of_z()[7].0.map(u64::to_ne_bytes);
    let before = holding(y.as_flattened());
    p.upto(3);
    assert_eq!([before, holding(y.as_flattened())], [1, 0]);
    p.upto(7);
    let (row, [slots, squares]) = (&p.group.row, p.hosts[0].signer.seen().0);
    let l = Layout::new(1, 1, 1, row.core.chain, row.comb, true).expect("a layout");
    let twin = Program::start(&l, 0, &slots, &squares, true, vec![Fp::ONE; l.sources()]);
    let first = twin.expect("bits").next().expect("the first openings");
    let spare = [3, 2, 1].map(|i| first[first.len() - i].value().to_ne_bytes());
    drop(first);
    let before = holding(spare.as_flattened());
    p.upto(8);
    assert_eq!([before, holding(spare.as_flattened())], [1, 0]);
}

// One test, since the list of live blocks is read while no other thread runs.
#[test]
fn secrets_go_in_time() {
    for kind in [Kind::PLAIN, Kind::TOSSED] {
        let p = Play::new(kind, 5, 1, 1, 1);
        erased::in_time(p, "glaze-lasting/pool-coins", 6, |p| p.hosts[0].signer.seen().2[0]);
        masks_and_spare_sums_go(kind);
    }
}
