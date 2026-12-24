//! Altered messages of the preparation cause no panic and no false signature.
mod common;
mod support;
use common::*;
use freshet::prepare::coordinator::Fault;
use freshet::table::NONE;
use harness::Meter;
use harness::hostile::{Report, Watch, campaign};
use support::*;

#[global_allocator]
static WATCH: Watch = Watch;

fn run(present: usize) -> Report {
    campaign(
        || Meter::new(4),
        |meter, seeds| {
            let c = committee(4, seeds);
            let few = Run { shifts: 1, wide: false, ..Run::new(&c, shape(2, 2, 1, 1)) };
            let (mut s, mut holders) =
                prepare(meter, &c, &Run { present: (1..=present).collect(), ..few })?.session(&c);
            holders.reverse();
            let m = message(FIRST, b"block");
            if s.table.nonce(0) == NONE {
                return Err(Fault::Request);
            }
            let (notarization, _) = notarize(&c, &mut s, &m, &holders, |_, _| ()).ok_or(Fault::TooFew)?;
            let opened = open(&c, &m, &notarization);
            let made = finalize(&c, &mut s, &m, &opened, &holders, |_, _| ()).ok_or(Fault::TooFew)?;
            assert_final(&s, &m, &made.bytes);
            Ok(())
        },
    )
}

/// With one party absent, no slack is left to bear a change.
#[test]
fn three_of_four_parties_refuse_or_bear_each_change() {
    run(3).assert_clean();
}

/// With all present, one party lies outside the base and reads columns.
#[test]
fn four_parties_bear_each_change() {
    let report = run(4);
    assert!(report.faults.is_empty() && report.refused == 0, "{:?}", report.faults);
}
