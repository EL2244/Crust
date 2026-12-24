//! A short run for the check on secret branches and addresses, on fixed seeds that the harness marks secret. In each
//! setting it makes a key, stores and loads it, and runs one batch for two attempts, its hand-off and both attempts.
//! In setting A each signer is also a helper and a sender. The first attempt is honest. On these seeds it signs in
//! setting A and fails its test in setting B. On the second the coordinator claims false values, on which the test
//! passes for any key.
#[path = "../tests/support/run.rs"]
mod run;

use gyre_helped::finish::Session;
use gyre_helped::pack::Geometry;
use gyre_helped::sign::formatted;
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};

fn main() {
    play(run::Cell::a(2, 3, 1, 2), "ct b", true);
    play(run::Cell::b(2, 3, 5, 1, 2, 1), "ct", false);
}

fn play(cell: run::Cell, label: &'static str, signs: bool) {
    let (seeds, geo) = (Seeds::Fixed(label), Geometry::new(cell.m, cell.h, cell.k).unwrap());
    let mut meter = Meter::new(cell.parties());
    let mut parties = run::keygen(&mut meter, &cell.committee().unwrap(), seeds).expect("a key");
    let (helper_keys, mut signers) = run::keys(&mut meter, &cell, &mut parties, seeds).unwrap();
    let (publics, s) = (run::publics(&parties).unwrap(), cell.signers());
    let handed =
        run::prepare(&mut meter, &cell, &geo, &publics, &helper_keys, &mut signers, 0, seeds).unwrap();
    let mut live = run::live(&handed);
    let (place, lane) = live.remove(0);

    meter.begin(Phase::Online);
    for other in live {
        let got = run::attempt(&mut meter, &publics, &handed, &mut signers, &s, other, b"first").unwrap();
        assert_eq!(got.is_some(), signs);
        got.iter().for_each(|sig| meter.signed_stock(publics[0].pk(), b"", b"first", sig));
    }
    let m = formatted(b"", b"second").unwrap();
    let (mut session, one) = Session::open(publics[0], &handed, place, lane, &m).unwrap();
    let r1 = meter.round(&s, &mut signers, To::All(&one), |i, p, b| {
        p.as_mut().unwrap().round1_among(publics[i], &[0, 1], &m, b)
    });
    let two = session.round_two(&all(r1).unwrap()).unwrap();
    let r2 =
        meter.round(&s, &mut signers, To::All(&two), |i, p, b| p.as_mut().unwrap().round2(publics[i], b));
    all(r2).unwrap();
    let (three, passes) = session.claim_two(publics[0], &[4190208; 1280], &[4190208; 1536]).unwrap();
    assert!(passes, "values in the middle of the range pass the test");
    let r3 =
        meter.round(&s, &mut signers, To::All(&three), |i, p, b| p.as_mut().unwrap().round3(publics[i], b));
    assert!(session.finish(publics[0], &all(r3).unwrap()).is_err(), "false claims give no signature");
}
