//! A loop that keeps only its last verdict, in the coordinator of Nilas (crate nilas) with three signers.
//! If the responses give no signature, the honest coordinator runs the public test on each one and names the first that fails.
//! A cheater that stays inside this test spoils a few sessions in a hundred. In the variant only the last signer is tested.
//! Party 1 is corrupt. It runs each step truly, and then changes a high bit of its response.
//! The judge runs sessions until one signs, a party is named or the budget of the key is spent.
#[path = "../../../nilas/tests/common/mod.rs"]
mod common;
use attacks_general::report;
use common::{Stop, World};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use mldsa::Set;

#[test]
fn a_false_response_before_the_last() {
    for cheats in [false, true] {
        let (mut world, mut meter) = (World::new(Set::MlDsa65, 3, 3, Seeds::Fixed("flags")), Meter::new(3));
        let mut live = world.keygen(&mut meter, &[0, 1, 2]).unwrap();
        meter.tamper(move |hop, mut m| {
            if cheats && hop.phase == Phase::Online && hop.step == 1 && hop.from_party && hop.party == 0 {
                m[1] ^= 0x40;
            }
            Some(m)
        });
        let mut lost = 0;
        let end = loop {
            let session = world.commit(&mut meter, &mut live);
            match session.and_then(|nonces| world.session(&mut meter, &mut live, nonces, b"", b"approved")) {
                Ok(None) => lost += 1,
                end => break end.map(|_| "a signature"),
            }
        };
        let spent = matches!(end, Err(Stop::Retired | Stop::Refused(_, nilas::Abort::Budget)));
        let play = if cheats { "Nilas, a false response" } else { "Nilas, no cheater" };
        report(play, spent, false, &format!("{end:?} after {lost} sessions with no signature and no name"));
    }
}
