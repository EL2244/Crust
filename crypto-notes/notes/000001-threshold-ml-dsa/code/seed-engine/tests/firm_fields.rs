//! Small values in the answers of a search.
#![cfg(all(feature = "firm", feature = "lab"))]
mod common;

use common::dead::{Cheat, End, Group, More, Play, play};
use common::dealt;
use common::firm::{crews, some, terms};
use common::moves::SEEDS;
use seed_engine::firm::Fault;
use seed_engine::program::{Ring, members};
use seed_engine::run::Run;

/// A value on a row of bits that lies outside the field of points names its sender at once, where a zero would pass.
#[test]
fn small_values_lie_in_their_field() {
    let (t, mut played) = (terms(1), 0);
    let (mut g, p) = (Group::new(dealt(&t, SEEDS)), some(&t, 4));
    let (all, who, program) = (crews(&g.keys, p), 1 << members(p)[1], Play::Second(More::new(&t, p)));
    for case in 0..3 * program.plan().rounds() {
        let mut run = |by: u8| {
            let mut zero = false;
            let alter = &mut |_, _, _: &mut Run| {};
            let sent = &mut |step, _, _: &mut Run, m: &mut Vec<u8>| {
                if step == 2 + case / 3 && m.len() > 64 {
                    m[5 * (case % 3)] ^= 1;
                }
            };
            let answer = &mut |_, q: &[u8], _: &mut Run, mut out: Vec<u8>| {
                if q[..2] == [4, 0] && out.len() < Ring::K.bytes(1) {
                    out.iter_mut().filter(|x| **x == 0).for_each(|x| (*x, zero) = (by, true));
                }
                Some(out)
            };
            let cheat = Cheat { who, rules: 0, carried: 0, points: 0, alter, sent, answer };
            let r = play(&mut g, &all, &program, cheat);
            (r, zero)
        };
        let (r, zero) = run(0);
        if zero && r.path.ends_with(&[3, 4, 5]) {
            let now = run(0x80).0;
            assert!(now.path.ends_with(&[3, 4]) && now.end == End::Out(Fault::Named(who)), "{case}");
            played += 1;
        }
    }
    assert!(played > 0);
}
