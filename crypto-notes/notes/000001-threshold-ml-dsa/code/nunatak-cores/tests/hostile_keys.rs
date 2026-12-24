//! Altered messages in key generation.
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod common;
#[path = "common/record.rs"]
mod record;

use harness::meter::{Meter, Phase};
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::{Long, Terms};

#[global_allocator]
static WATCH: harness::hostile::Watch = harness::hostile::Watch;

/// The first call takes no input, so a change of the empty message to it is borne.
#[test]
fn only_the_empty_first_message_may_change() {
    campaign(Profile::row(Form::Exact, 1, 3, 3).unwrap());
    campaign(Profile::packed(Form::Exact, 2, 3).unwrap());
}

fn campaign(p: Profile) {
    let terms = Terms { n: p.n, f: p.f, holders: [0; 64], long: Long::Aes, slots: p.slots };
    let record = record::Record::dealt(p.n);
    let keys = record.deal(&terms, &[1; 64]);
    let report = harness::hostile::campaign(
        || Meter::new(p.n),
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
