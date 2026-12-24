//! The own place in the list of Name. The coordinator lists the strings of two more pools of one honest signer at the
//! places of the two cheaters. variants/own_place.toml lets a signer find its string at any place.
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
mod regress_support;
use attacks_pingo::expect;
use regress_support::replay::{Road, play};

#[test]
fn further_pools_refuse_the_list() {
    let (more, got) = play("strings at the places of the cheaters", Road::Place, 2, 90, &[25]);
    expect(more == 0 && got.cosine.abs() < 0.1);
}

#[test]
#[ignore = "about six minutes on four cores"]
fn three_pools_on_one_name() {
    let (more, got) = play("strings at the places of the cheaters", Road::Place, 2, 6400, &[125, 500, 2000]);
    expect(more == 0 && got.cosine.abs() < 0.1);
}
