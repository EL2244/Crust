//! The plain form: one honest signer repeats its bytes of Name seven times for each pool, in the turn whose idle signers
//! are corrupt, and the releases of the first runs give its rest.
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
mod regress_support;
use attacks_pingo::expect;
use regress_support::replay::{Road, play};

#[test]
fn a_few_releases() {
    expect(play("seven repeats of Name at place 0", Road::Repeat, 7, 200, &[60]).1.cosine > 0.25);
}

#[test]
#[ignore = "about seven minutes on four cores"]
fn many_releases_and_a_control() {
    let got = play("seven repeats of Name at place 0", Road::Repeat, 7, 6400, &[125, 500, 2000]).1;
    expect(got.cosine > 0.85 && got.error < got.hidden / 2.0);
    let (more, got) = play("control, new bytes at Name", Road::Fresh, 7, 500, &[125]);
    expect(more == 0 && got.cosine.abs() < 0.1);
}
