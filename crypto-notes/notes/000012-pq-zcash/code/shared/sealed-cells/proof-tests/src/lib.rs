//! Tests of the proof system: its verifier against a second one, its arithmetization, its hiding and its start-up tests.
pub mod arithmetization;
pub mod hiding;
pub mod objects;
pub mod sample;
pub mod tamper;
use prover::circuit::Witness;

pub fn copy(w: &Witness) -> Witness {
    Witness { w: w.w.clone(), ab: w.ab.clone(), used: w.used, x: w.x, ok: w.ok, rab: w.rab.clone() }
}
