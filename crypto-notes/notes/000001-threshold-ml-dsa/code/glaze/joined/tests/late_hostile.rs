//! Altered messages in the late form cause no panic and no false signature: signers on ML-DSA-87 and dealt coins, at
//! both levels and on a key on the grid.
#[allow(dead_code)]
mod common;
use common::bound;
use common::run::SMALL;
use glaze_joined::form::{Form, LATE};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use std::sync::Arc;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_in_signing_is_refused_or_borne() {
    for (number, level) in [(SMALL, 192), (SMALL, 228), (223, 192)] {
        let (key, group) = bound::dealt_key(Form { kind: LATE, level }, number, 0, 4);
        let group = Arc::new(group);
        let play = |meter: &mut Meter, seeds| bound::short(meter, &group, key.keys(number), seeds);
        campaign(|| Meter::new(7), play).assert_clean();
    }
}
