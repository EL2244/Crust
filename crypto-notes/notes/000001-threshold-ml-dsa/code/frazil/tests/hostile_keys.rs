//! Altered messages in key generation.
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod common;

use frazil::families::covering;
use frazil::profile::{Form, Profile};
use harness::hostile::{Report, campaign};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use seed_engine::keys::{Long, Terms, deal};
use seed_engine::setup::holders;

#[global_allocator]
static WATCH: harness::hostile::Watch = harness::hostile::Watch;

/// The first call takes no input, so a change of the empty message to it is borne, and no other.
fn clean(report: Report) {
    report.assert_clean();
    let first = |line: &String| line.contains("step: 0, party") && line.contains("from_party: false");
    assert!(report.borne.iter().all(first), "{:?}", report.borne);
}

#[test]
fn only_the_empty_first_message_may_change() {
    for n in [3, 4] {
        let p = Profile::row(Form::Three, 3, n, 1).unwrap();
        let kems = common::kems(n, Seeds::Run(1));
        let terms = Terms { n, f: 1, holders: holders(&kems).unwrap(), long: Long::Aes, slots: p.slots };
        let keys = (common::as_run(deal(&terms, &[5; 64], &[1; 64]).unwrap(), None), kems);
        let run = |m: &mut Meter, seeds| {
            m.begin(Phase::Keygen);
            common::once(m, &p, &keys, seeds, 0)
        };
        clean(campaign(|| Meter::new(n), run));
    }
}

/// The set-up on the covering among nine, and key generation on it.
#[test]
fn runs_on_a_covering_refuse_or_bear_each_change() {
    let p = Profile::row(Form::Three, 7, 9, 3).unwrap();
    let terms = Terms { n: 9, f: 3, holders: [7; 64], long: Long::Aes, slots: p.slots };
    let set_up = |m: &mut Meter, seeds| common::set_up_on(m, &terms, || covering(&p), seeds);
    clean(campaign(|| Meter::new(9), set_up));
    let keys = set_up(&mut Meter::new(9), Seeds::Run(1)).unwrap();
    let run = |m: &mut Meter, seeds| {
        m.begin(Phase::Keygen);
        common::once(m, &p, &keys, seeds, 0)
    };
    clean(campaign(|| Meter::new(9), run));
}

#[test]
#[cfg(feature = "sealed")]
fn sealed_runs_refuse_or_bear_each_change() {
    let p = Profile::row(Form::Three, 3, 4, 1).unwrap().with_guards(frazil::sealed::Guards::All);
    let terms = Terms { n: 4, f: 1, holders: [7; 64], long: Long::Aes, slots: 2 };
    let (keys, kems) = common::set_up_sealed(&mut Meter::new(4), &terms, Seeds::Run(1)).unwrap();
    let run = |m: &mut Meter, seeds| {
        let mut own: Vec<_> = keys.iter().map(common::again).collect();
        m.begin(Phase::Keygen);
        let ends = common::generate_sealed_with(m, &p, (&mut own, &kems), (seeds, 0), &mut |_, _, _| {});
        ends?.into_iter().collect::<Result<Vec<_>, _>>()
    };
    campaign(|| Meter::new(4), run).assert_clean();
}
