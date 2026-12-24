//! Whole runs into the stock verifiers: generated keys, pools on the engine, and approvers of each role.
#[allow(dead_code)]
mod common;
use common::{Source, Task, keys};
use glaze_helped::Layout;
use glaze_helped::rows::{Kind, Plan, find};
use harness::Meter;
use harness::seed::Seeds;

/// A key, one pool for each of two turns, and one signature for each listed set of approvers.
fn signs(kind: Kind, stock: bool, n: usize, active: usize, approvers: &[u64]) {
    let row = find(kind, stock, n, active).unwrap();
    let plan = Plan::new(&row, approvers[0].count_ones() as usize, &keys::lists(&row)).unwrap();
    let (mut meter, seeds) = (Meter::new(n), Seeds::Fixed("session"));
    let made = keys::generated(&mut meter, &plan, seeds);
    for turn in 0..2 {
        let (set, named) = keys::sets(&plan, turn);
        let own = keys::keys(&made.stores, &set, &named);
        let layout = Layout { blocks: 4 * approvers.len(), attempts: 8 };
        let mut run =
            common::pool(&mut meter, &own, layout, Source::Engine, seeds, turn as u64, &|_, _| {}).unwrap();
        for &v in approvers {
            run.sign(&mut meter, Task { approvers: v, stores: &made.stores, ctx: b"ctx", msg: b"message" })
                .unwrap();
        }
    }
}

#[test]
fn three_of_five_on_a_ramp() {
    signs(Kind::Ramp, false, 5, 3, &[0b00111, 0b11100, 0b10101]);
}

#[test]
fn three_of_five_on_a_triangle() {
    signs(Kind::Triangle, false, 5, 3, &[0b00111, 0b11010]);
}

#[test]
fn three_of_five_on_stock_pieces() {
    signs(Kind::Triangle, true, 5, 3, &[0b00111, 0b11010]);
}

#[test]
fn all_five_approve() {
    signs(Kind::Ramp, false, 5, 3, &[0b11111]);
}

#[test]
fn five_of_nine_with_seven_active() {
    signs(Kind::Ramp, false, 9, 7, &[0b1_0101_0101]);
}

#[test]
fn five_of_nine_with_two_sizes_of_estimates() {
    signs(Kind::Ramp, false, 9, 5, &[0b1_1111]);
}

#[test]
fn five_of_nine_on_one_piece_each() {
    signs(Kind::Ramp, false, 9, 9, &[0b1_1111_0000]);
}

#[test]
fn five_of_twenty_five_on_teams_with_approvers_outside() {
    signs(Kind::Teams, false, 25, 6, &[0b11111 << 20, 0b1_0000_1000_0100_0010_0001]);
}

/// One large team raises the level above T - f, so that the root of a set seed hashes several seeds.
#[test]
fn seven_of_nineteen_on_a_level_above_the_set_seeds() {
    let ((plan, set, named), mut meter, seeds) = (keys::uneven(), Meter::new(19), Seeds::Fixed("uneven"));
    let made = keys::generated(&mut meter, &plan, seeds);
    assert_eq!((plan.level(), made.stores[0].held().0.len()), (8, 31_824));
    let (own, layout) = (keys::keys(&made.stores, &set, &named), Layout { blocks: 3, attempts: 8 });
    let mut run = common::pool(&mut meter, &own, layout, Source::Engine, seeds, 0, &|_, _| {}).unwrap();
    let task = Task { approvers: 0b111_1111 << 2, stores: &made.stores, ctx: b"ctx", msg: b"message" };
    run.sign(&mut meter, task).unwrap();
}
