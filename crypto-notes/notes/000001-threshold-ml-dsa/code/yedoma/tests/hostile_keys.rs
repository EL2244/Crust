//! Altered messages in key generation.
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod common;

use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use seed_engine::keys::{Long, Terms};
use yedoma::profile::Profile;

#[global_allocator]
static WATCH: harness::hostile::Watch = harness::hostile::Watch;

/// The first call takes no input, so a change of the empty message to it is borne.
#[test]
fn only_the_empty_first_message_may_change() {
    let p = Profile::least(1);
    let record = common::Record::dealt(3, Seeds::Run(0));
    let keys = record.deal(&Terms { n: 3, f: 1, holders: [0; 64], long: Long::Aes, slots: 1 }, &[1; 64]);
    let report = harness::hostile::campaign(
        || Meter::new(3),
        |m, seeds| {
            m.begin(Phase::Keygen);
            common::generate(m, &p, (&keys, &record), seeds, 0)
        },
    );
    report.assert_clean();
    assert!(
        report.borne.iter().all(|line| line.contains("step: 0, party") && line.contains("from_party: false"))
    );
}
