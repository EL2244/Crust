//! The real circuit and engine on the test dealer's keys: a batch gives its outputs out once, and two lanes in
//! setting A sign under a stock key.
mod common;
#[path = "support/run.rs"]
mod run;

use common::{Shape, Tape, deal};
use gyre_helped::circuit::{Attempts, Ready};
use gyre_helped::engine::Helper;
use gyre_helped::hand_off::Sender;
use gyre_helped::key::HelperKey;
use gyre_helped::pack::Geometry;
use gyre_helped::shows::View;
use gyre_helped::sign::Signer;
use harness::seed::Seeds;
use harness::{Meter, Phase};

#[test]
fn three_of_seven_with_two_lanes_signs_under_a_stock_key() {
    let (cell, geo) = (run::Cell::a(3, 7, 2, 2), Geometry::new(7, 2, 2).unwrap());
    let dealt = deal(Shape::a(3, 7, 2), "run 3 of 7");
    let (publics, message) = ([&dealt.public; 7], b"three of seven");
    let keys: Vec<HelperKey> = (0..7).map(|a| dealt.helper(a)).collect();
    let mut signers: Vec<Option<Signer>> = dealt.signers().into_iter().map(Some).collect();
    let (mut meter, seeds) = (Meter::new(7), Seeds::Fixed("run 3 of 7"));
    for number in 0..8 {
        let handed =
            run::prepare(&mut meter, &cell, &geo, &publics, &keys, &mut signers, number, seeds).unwrap();
        meter.begin(Phase::Online);
        for place in run::live(&handed) {
            let s = cell.signers();
            let got = run::attempt(&mut meter, &publics, &handed, &mut signers, &s, place, message).unwrap();
            if let Some(sig) = got {
                return meter.signed_stock(dealt.public.pk(), b"", message, &sig);
            }
        }
    }
    panic!("no attempt passed in eight batches");
}

#[test]
fn a_batch_gives_its_outputs_out_once() {
    let dealt = deal(Shape::a(3, 5, 1), "once");
    let (public, geo) = (&dealt.public, Geometry::new(5, 2, 1).unwrap());
    let task = Tape::new("once", 1).bytes();
    let helper = |a: usize| {
        let seed = Tape::new("once", 2 + a as u64).bytes();
        let program = Attempts::for_key(View::of(geo.to_points[a].clone()), public);
        Helper::new(&geo, a, dealt.helper_pair_keys(a), public.kid(), task, &seed, program)
    };
    let mut helpers: Vec<Helper<Attempts>> = (0..5).map(helper).collect();
    let mut meter = Meter::new(5);
    meter.begin(Phase::Offline);
    run::batch(&mut meter, &geo, &mut helpers, &task).unwrap();
    let rid = helpers[0].rid();
    let sends = |a: usize, group: Ready| {
        Sender::from_parts(public, dealt.helper(a), public.kid(), rid, [5, 2, 1], vec![group])
    };
    // A program that has not run gives no outputs.
    assert!(sends(0, Attempts::for_key(View::of(geo.to_points[0].clone()), public).ready()).is_none());
    let program = helpers[0].program_mut().unwrap();
    let (first, second) = (program.ready(), program.ready());
    assert!(sends(0, second).is_none());
    // Outputs that carry another key's kid (made under another matrix) are refused too.
    let mut other = helpers[1].program_mut().unwrap().ready();
    other.kid[0] ^= 1;
    assert!(sends(1, other).is_none());
    // The twin: the first outputs make a sender.
    assert!(sends(0, first).is_some());
}
