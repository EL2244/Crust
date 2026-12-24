//! Honest runs, which stock verifiers accept.
mod common;

use common::world::World;
use harness::Meter;
use harness::seed::Seeds;

fn signs(row: u8, set: u64, spare: usize, count: u64) -> World {
    let mut w = World::on(row, Seeds::Fixed("sign"), spare);
    let mut meter = Meter::new(w.hosts.len());
    for a in 0..count {
        w.sign(&mut meter, set, b"ctx", &a.to_le_bytes()).expect("a signature");
    }
    println!("row {row}: begun {} used {} asks {} waits {}", w.begun, w.used, w.asks, w.waits);
    w
}
#[test]
fn a_fixed_set_signs_in_both_formats() {
    signs(201, 0b111, 2, 6);
    signs(202, 0b111, 2, 6);
}
#[test]
fn a_fixed_set_signs_through_waits() {
    assert!(signs(201, 0b111, 0, 6).waits > 0);
}
