//! The hashes of all messages on fixed seeds, and the steps that the second program forms again.
mod common;
mod steps;

use common::{by_values, grouped, honest, masks, mixed, set_up, wide};
use harness::{Meter, Vectors, seed::Seeds};
use large_engine::points::Terms;

#[test]
fn runs() {
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"), "Runs.");
    for t in [Terms::most(5, 1), Terms::most(13, 4)] {
        let (seeds, mut m) = (Seeds::Fixed("vectors"), Meter::new(t.n).with_transcript());
        let keys = set_up(&mut m, &t, seeds).unwrap();
        let (plan, inputs, _) = mixed(&t, false, seeds);
        v.bytes(
            &format!("{} last digest", t.n),
            &honest(&mut m, &keys, &plan, inputs, seeds)[0].digest().unwrap(),
        );
        v.bytes(&format!("{} transcript", t.n), &m.transcript());
        let (keys, (plan, inputs, _)) = (grouped(&mut m, &keys, seeds).unwrap(), mixed(&t, true, seeds));
        honest(&mut m, &keys, &plan, inputs, seeds);
        v.bytes(&format!("{} transcript on keys of three", t.n), &m.transcript());
        let (plan, inputs) = wide(&t);
        honest(&mut m, &keys, &plan, inputs, seeds);
        v.bytes(&format!("{} transcript with wide wires", t.n), &m.transcript());
        let (plan, inputs) = masks(&t);
        honest(&mut m, &keys, &plan, inputs, seeds);
        v.bytes(&format!("{} transcript with masks only", t.n), &m.transcript());
        let ((keys, plan, inputs), mut m) = (by_values(&keys), Meter::new(t.n - 1).with_transcript());
        honest(&mut m, &keys, &plan, inputs, seeds);
        v.bytes(&format!("{} transcript by values on a part", t.n), &m.transcript());
    }
    v.finish();
}

#[test]
fn steps() {
    steps::judge(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/steps.txt"));
}

#[test]
fn refused_steps() {
    steps::judge(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/steps-refused.txt"));
}

#[test]
fn edge_steps() {
    steps::judge(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/steps-edges.txt"));
}
