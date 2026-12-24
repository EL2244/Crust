//! Each block of the heap that a party of a set-up frees is zero or holds public bytes, but for the cases that the
//! watch names. It reads the map of addresses that Linux gives.
#![cfg(target_os = "linux")]
extern crate glaze_lasting_samples as glaze_lasting;

#[path = "../../lasting/tests/cases/public.rs"]
mod public;
#[path = "../../lasting/tests/cases/public_setup.rs"]
mod runs;

use glaze_lasting::inner::{Label, Use, Vectors};
use glaze_lasting::params::Form;
use glaze_lasting::samples::Counters;
use glaze_lasting::setup::{Allowed, Party, Spot, leaves, shape::Shape};
use glaze_lasting::trees::Names;

const FORM: Form = Form::small(1, 1, [3, 2]);
const START: &str = "glaze-samples/setup-start";
/// The copies of a sealed message.
const SEALED: usize = 3;

fn names(sid: &[u8; 64], prover: usize, verifier: usize) {
    drop([0, 3].map(|x| (Names::new(sid, prover, verifier, x), leaves::label(sid, prover, verifier, x))));
    let places = Shape { form: FORM, threshold: 2, parties: 4 }.places();
    Vectors::new(&Label { setup: *sid, prover, run: *sid, using: Use::Setup }, FORM.own(), 0, places);
}

/// Counters end the message of step 6, and time shows them.
fn shown<E: Allowed>(party: &mut Party<E>, shape: &Shape) {
    let places = shape.places();
    party.bend(Box::new(move |spot| {
        let Spot::Keys(_, m) = spot else { return };
        let all = (m.len() - 400..m.len()).filter_map(|cut| Counters::read(&m[cut..], places));
        public::by(Some(public::ALL), || all.for_each(|x| x.write(&mut Vec::new())));
    }));
}
