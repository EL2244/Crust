//! Runs of the crate frazil, as it ships, with the values of batches and tests opened and compared in the clear.
#![forbid(unsafe_code)]
#![allow(unexpected_cfgs)]

pub mod clear;
#[allow(dead_code)]
#[path = "../../../frazil/tests/common/keys.rs"]
mod keys;
pub mod play;
pub mod report;
pub mod tally;
pub mod twin;

/// Whether frazil or its engine is built with the feature lab, which shortens the spans of sums over seeds. Calls of
/// these names exist under lab alone, and then take the place of those below.
pub fn lab(party: &mut frazil::Party, keys: &seed_engine::keys::Keys) -> bool {
    use std::cell::Cell;
    thread_local!(static MISSING: Cell<u8> = const { Cell::new(0) });
    #[allow(dead_code)]
    trait Probe {
        fn leave_out(&mut self, _: (u64, u64)) {
            MISSING.set(MISSING.get() + 1);
        }
        fn pair_key(&self, _: usize) -> [u8; 32] {
            MISSING.set(MISSING.get() + 1);
            [0; 32]
        }
    }
    impl Probe for frazil::Party {}
    impl Probe for seed_engine::keys::Keys {}
    party.leave_out((0, 0));
    keys.pair_key((keys.me + 1) % keys.terms.n);
    MISSING.take() != 2
}
