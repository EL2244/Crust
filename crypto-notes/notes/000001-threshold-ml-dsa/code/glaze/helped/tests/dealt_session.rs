//! Whole runs on dealt masks into the stock verifiers.
#[allow(dead_code)]
mod common;
use common::{Source, dealt, keys};
use glaze_helped::Layout;
use glaze_helped::rows::{Plan, find_dealt};
use harness::Meter;
use harness::seed::Seeds;

/// A generated key, a pool, and one signature for each listed set of approvers.
fn signs(n: usize, cell: u32, a: usize, source: Source, approvers: &[u64]) {
    let (plan, mut meter, seeds) = (dealt::plan(n, cell, a), Meter::new(n), Seeds::Fixed("dealt"));
    let own = dealt::keys(&keys::generated(&mut meter, &plan, seeds).stores).unwrap();
    let layout = Layout { blocks: 3 * approvers.len(), attempts: 6 };
    let mut run = dealt::pool(&mut meter, &own, layout, source, seeds, 0, &|_, _| {}).unwrap();
    for (m, &v) in approvers.iter().enumerate() {
        run.ahead = m % 2 == 1;
        run.sign(&mut meter, v, b"ctx", b"message").unwrap();
    }
}

#[test]
fn five_on_pair_keys_and_dealt_coins() {
    signs(5, 11, 1, Source::Dealer, &[0b00111, 0b11100]);
}

#[test]
fn five_on_pair_keys() {
    signs(5, 11, 1, Source::Engine, &[0b00111, 0b11100]);
}

#[test]
fn five_with_nothing_listed() {
    signs(5, 11, 2, Source::Engine, &[0b10101]);
}

#[test]
fn seven_on_keys_of_three() {
    signs(7, 10, 2, Source::Engine, &[0b101_0101, 0b111_1000]);
}

#[test]
fn all_25_on_a_generated_key_with_cells_of_ten_bits() {
    signs(25, 10, 4, Source::Engine, &[0x1fff << 6]);
}

/// Four of five approve, and three are too few.
#[test]
fn more_approvers_than_the_least() {
    let plan = Plan::dealt(&find_dealt(5, 11).unwrap(), 4, 1).unwrap();
    let (mut meter, seeds) = (Meter::new(5), Seeds::Fixed("dealt"));
    let (own, layout) = (dealt::dealt(&plan, seeds), Layout { blocks: 3, attempts: 1 });
    let mut run = dealt::pool(&mut meter, &own, layout, Source::Middle(0), seeds, 0, &|_, _| {}).unwrap();
    assert!(run.block(&mut meter, 0b00111, b"ctx", b"message").is_err());
    run.sign(&mut meter, 0b11101, b"ctx", b"message").unwrap();
}
