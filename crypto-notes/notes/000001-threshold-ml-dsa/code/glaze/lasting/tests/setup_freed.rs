//! Each block of the heap that a party of a set-up frees is zero or holds public bytes, but for the cases that the
//! watch names. It reads the map of addresses that Linux gives.
#![cfg(target_os = "linux")]
#[path = "cases/public.rs"]
mod public;
#[path = "cases/public_setup.rs"]
mod runs;

use glaze_lasting::params::Form;
use glaze_lasting::setup::{Party, shape::Shape};
use glaze_lasting::{columns, trees};

const FORM: Form = Form::small(1, 3);
const START: &str = "glaze-lasting/setup-start";
/// The copies of a sealed message.
const SEALED: usize = 2;

fn names(sid: &[u8; 64], prover: usize, verifier: usize) {
    public::open(&[trees::Names::new(sid, prover, verifier, 0)]);
    columns::setup_label(sid, prover, verifier);
}

fn shown<E>(_: &mut Party<E>, _: &Shape) {}
