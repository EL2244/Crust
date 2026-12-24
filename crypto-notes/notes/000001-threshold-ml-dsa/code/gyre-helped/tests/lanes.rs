//! The circuit on two lanes, with results that the test chooses.
use gyre_helped::circuit::{Attempts, R_CANDIDATES, XI_CANDIDATES};
use gyre_helped::shows::{Fresh, Kind, Out, Program, View};
use mldsa::Set;

/// The pairs of the first show after the range test, which keeps a number of 23 bits. Squares and cubes open as 1, and
/// range product j opens as range(j), where 5 passes, 1 fails and 0 voids the lane.
fn pairs(range: impl Fn(usize) -> [u32; 2]) -> usize {
    let mut program = Attempts::new(View::of(vec![1, 1]), &mldsa::sample::expand_a(Set::MlDsa65, &[7; 32]));
    let mut fresh = Fresh::of(vec![1; program.fresh()]);
    loop {
        let shows = program.ask(&mut fresh);
        let tested = shows.len() == XI_CANDIDATES + R_CANDIDATES && shows[0].kind == Kind::Open;
        let out = |j: usize| match shows[j].kind {
            Kind::Keep => Out::Kept(1),
            Kind::Open => Out::Opened(if tested { range(j).to_vec() } else { vec![1, 1] }, 1),
        };
        program.take(&(0..shows.len()).map(out).collect::<Vec<_>>());
        if tested {
            return program.ask(&mut fresh)[0].pairs.len();
        }
    }
}

// The live lane passes over candidate 0. In the control both lanes are live, and they pick apart.
#[test]
fn a_void_lane_takes_the_picks_of_a_live_one() {
    let first = |values: [u32; 2]| pairs(move |j| if j == 0 { values } else { [5, 5] });
    assert_eq!((first([1, 0]), first([0, 1])), (23, 23));
    assert_eq!(first([1, 5]), 46, "the control");
}
