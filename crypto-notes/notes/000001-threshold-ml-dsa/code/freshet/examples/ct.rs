//! Short runs for the check on secrets: four parties prepare views and vote in them, beside one cheater at a time.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/support/mod.rs"]
mod support;
use common::*;
use freshet::prepare::party::Deal;
use freshet::prepare::shape::{LEAF_LEN, SPOT_TESTS};
use harness::Meter;
use harness::seed::Seeds;
use range_keys::wire::{get_values, put_values};
use support::{Forge, Run, SPARES, join, prepare, shape, split};

/// One view beside a false row and a false share of party 1, then plain votes in the next view.
fn vote(c: &Committee, s: &mut Session, voters: &[usize]) {
    let m = message(FIRST, b"a block");
    let flip = |from_end: usize| {
        move |i: usize, vote: &mut Vec<u8>| {
            let at = vote.len() - from_end;
            vote[at] ^= u8::from(i == 1);
        }
    };
    let (notarization, read) = notarize(c, s, &m, voters, flip(60)).unwrap();
    assert_eq!(read, 4);
    let made = finalize(c, s, &m, &open(c, &m, &notarization), voters, flip(700)).unwrap();
    assert_final(s, &m, &made.bytes);
    let holding = &mut s.holdings[voters[0] - 1];
    holding.pass(&s.table, FIRST + 1).unwrap();
    holding.pass_final(&s.table, FIRST + 1).unwrap();
    assert!(holding.notarize(&s.table, &message(FIRST + 1, b"a block")).is_err());
}

fn main() {
    let c = committee(4, Seeds::Fixed("ct"));
    let run = || Run::new(&c, shape(2, 2, 1, 1));
    let (mut s, all) = prepare(&mut Meter::new(4), &c, &run()).unwrap().session(&c);
    vote(&c, &mut s, &all);

    // A false root draws a complaint, which convicts the dealer.
    let forge = |forge: &Forge, deal: &mut Deal| {
        if forge.i == 2 {
            deal.front[forge.g.roots_at() + LEAF_LEN * 2] ^= 1;
            forge.reseal(deal);
        }
    };
    let made = prepare(&mut Meter::new(4), &c, &Run { forge: &forge, ..run() }).unwrap();
    assert_eq!(made.named, [2]);

    // A false sum on the spares makes its sender show its points.
    let (mut meter, count) = (Meter::new(4), 4 * (run().shape.opened() + SPOT_TESTS));
    meter.tamper(move |hop, message| {
        if (hop.step, hop.from_party, hop.party) != (SPARES, true, 3) {
            return Some(message);
        }
        let mut parts = split(&message, 5);
        let mut values = get_values(&parts[0], count).unwrap();
        values[count - 1] = mldsa::ring::add(values[count - 1], 1);
        parts[0].clear();
        put_values(&mut parts[0], &values);
        Some(join(&parts.iter().map(|p| &p[..]).collect::<Vec<_>>()))
    });
    assert_eq!(prepare(&mut meter, &c, &run()).unwrap().named, [4]);

    vote(&c, &mut session(&c, 2, 2), &c.all());
}
