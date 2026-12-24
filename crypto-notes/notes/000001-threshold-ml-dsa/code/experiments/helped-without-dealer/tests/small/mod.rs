//! Runs among five, for tests that change messages.
use crate::common::{self, End, Lines, Made};
use glaze_helped::Layout;
use glaze_helped::ahead::Shape;
use glaze_helped::rows::{self, Kind, Plan};
use harness::Meter;
use harness::seed::Seeds;

const ALL: [usize; 5] = [0, 1, 2, 3, 4];

pub fn meter() -> Meter {
    Meter::new(5).with_transcript()
}

/// A ramp key for 3 of 5, with helpers online or for both forms with helpers ahead.
pub fn plan(ahead: bool) -> Plan {
    let row = rows::find(Kind::Ramp, false, 5, 3).expect("a row");
    if ahead { Plan::ahead(&row, 3, &[]) } else { Plan::new(&row, 3, &[]) }.expect("a plan")
}

pub fn made(ahead: bool) -> Made {
    let one = |run| common::generate(&mut meter(), &plan(ahead), Seeds::Fixed("vectors"), run).ok();
    (0..8).find_map(one).expect("a key")
}

pub fn online(m: &mut Meter, made: &Made, seeds: Seeds) -> End<Lines> {
    common::online(m, made, [&ALL, &[], &[0, 1, 3]], Layout { blocks: 4, attempts: 5 }, (seeds, true))
}

pub fn ahead(m: &mut Meter, made: &Made, coin: bool, seeds: Seeds) -> End<Lines> {
    common::ahead(
        m,
        made,
        [&ALL, &[0, 2, 3]],
        Shape { coin, series: 3, blocks: 2, attempts: 5 },
        (seeds, true),
    )
}
