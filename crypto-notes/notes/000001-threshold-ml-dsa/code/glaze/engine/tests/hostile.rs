//! Altered messages cause no panic, no false exponential and no false signature. The engine is moulin-mpc's insecure
//! one, so that the campaigns run many cases.
#[allow(dead_code)]
mod common;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::meter::Phase;
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_of_the_session_is_refused_or_leaves_true_values() {
    let (group, keys) = common::cut(2, 4, 2, Seeds::Fixed("glaze-engine/hostile")).expect("a key");
    let (request, mut crs) = (common::request(&group, 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let far = glaze::comb::far(group.derived().level, group.derived().window);
    let run = |meter: &mut Meter, seeds: Seeds| {
        meter.begin(Phase::Offline);
        let coins = common::read(&mut common::coins::<Plain>(meter, &crs, &keys, &request, seeds, 0)?.1);
        for k in 0..2 {
            assert!(common::split(common::sum(&coins, k, |c| c.e).to_u64(), 4, far).is_some());
            // The coordinator hands out parts of the MACs, and glaze's check of the links refuses a false one.
            if common::macs_hold(&coins, k, 0) != [true; 15] {
                return Err(common::Fail::Coordinator("a false MAC"));
            }
        }
        Ok(())
    };
    campaign(|| Meter::new(2), run).assert_clean();
}

#[test]
fn each_change_of_a_whole_signature_is_refused_or_borne() {
    let run = |meter: &mut Meter, seeds: Seeds| {
        let made = common::whole::<Plain>(meter, 8, 4, seeds);
        // A false signature is a fault of the run, and no refusal.
        assert!(!matches!(&made, Err(common::Fail::Coordinator(why)) if why.contains("verifiers")));
        made
    };
    campaign(|| Meter::new(8), run).assert_clean();
}
