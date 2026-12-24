//! Altered messages in the bound form cause no panic and no false signature: five signers on ML-DSA-87, on dealt
//! coins at both levels and on a session of the insecure engine.
#[allow(dead_code)]
mod common;
use common::bound;
use common::run::{SMALL, small_in};
use glaze_joined::form::{BOUND, Form};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use std::sync::Arc;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_in_signing_is_refused_or_borne() {
    for (t, level) in [(5, 192), (4, 228)] {
        let play = |meter: &mut Meter, seeds| {
            let (group, keys) = small_in(Form { kind: BOUND, level }, t, 2, 0);
            bound::short(meter, &group, keys, seeds)
        };
        campaign(|| Meter::new(5), play).assert_clean();
    }
}

#[test]
fn each_change_in_a_whole_run_is_refused_or_borne() {
    let (key, group) = bound::dealt_key(Form { kind: BOUND, level: 192 }, SMALL, 0, 1);
    let group = Arc::new(group);
    let play = |meter: &mut Meter, seeds| {
        bound::whole::<moulin_mpc::engine::Plain>(meter, &group, key.keys(SMALL), 2, seeds)
    };
    campaign(|| Meter::new(5), play).assert_clean();
}
