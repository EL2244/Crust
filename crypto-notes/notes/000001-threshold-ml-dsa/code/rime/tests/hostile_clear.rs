//! Altered messages of the clear form cause no panic and no false signature.
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use rime::Suite;

#[allow(dead_code)]
mod common;

#[global_allocator]
static WATCH: Watch = Watch;

fn under(mode: u8, complain: bool) {
    let run = |meter: &mut Meter, seeds: Seeds| {
        let (data, parties) = common::keygen(meter, Suite::Clear65, false, 2, 3, seeds)?;
        match common::sign_clear(meter, &data, &parties, &[0, 1], mode, complain, 1, seeds) {
            Err(e) if !(complain && e == "Verdict { convicted: 2, suspects: 0 }") => Err(e),
            _ => Ok(()),
        }
    };
    campaign(|| Meter::new(3), run).assert_clean();
}

#[test]
fn two_rounds_refuse_or_bear_each_change() {
    under(0, false);
}

#[test]
fn outcomes_first_refuse_or_bear_each_change() {
    under(1, false);
}

#[test]
fn a_dispute_refuses_or_bears_each_change() {
    under(1, true);
}
