//! Altered messages in key generation and in real batches.
mod common;

use common::{World, dealt, generate_with, of, record, set_up};
use frazil_large::profile::Profile;
use harness::hostile::{Watch, campaign};
use harness::meter::Phase::Keygen;
use harness::{Meter, seed::Seeds};

#[global_allocator]
static WATCH: Watch = Watch;

/// The first call takes no input, so a change of the empty message to it is borne. The coordinator does not read all
/// points of a list.
#[test]
fn no_later_message_to_a_holder_may_change_in_key_generation() {
    let p = Profile::row(5, 7, 2).unwrap();
    let keys = set_up(&mut Meter::new(7), &p, Seeds::Run(1));
    let run = |m: &mut Meter, seeds| {
        m.begin(Keygen);
        of(
            &[0, 1, 2, 3, 4, 5, 6],
            generate_with(
                m,
                (&p, &record(&p, Seeds::Run(1)), &keys),
                (seeds, 0),
                (&|_, _| {}, &mut |_, _| {}),
            )?,
        )
        .map(drop)
    };
    let report = campaign(|| Meter::new(7), run);
    report.assert_clean();
    let first = |line: &String| line.contains("step: 0, party") || line.contains("from_party: true");
    assert!(report.borne.iter().all(first), "{:?}", report.borne);
}

#[test]
fn batches_refuse_or_bear_each_change() {
    changed(Profile::row(5, 7, 2).unwrap());
    changed(Profile::row(5, 7, 2).unwrap().with_absent());
}

fn changed(p: Profile) {
    let keys = set_up(&mut Meter::new(7), &p, Seeds::Run(1));
    let run = |m: &mut Meter, seeds| {
        let mut w = World::of(
            dealt(&p, &record(&p, Seeds::Run(1)), &keys, Seeds::Run(1)),
            keys.clone(),
            seeds,
            (0, 0),
        )
        .small(8, 8);
        (w.short, w.last) = (true, 1);
        if p.absent {
            w.seat(&w.signers(0));
            w.load(m)?;
        }
        w.batch(m, true)?;
        w.batch(m, false)?;
        w.sign(&mut Meter::new(7), &w.signers(0), b"", b"m").map(drop)
    };
    campaign(|| Meter::new(7), run).assert_clean();
}
