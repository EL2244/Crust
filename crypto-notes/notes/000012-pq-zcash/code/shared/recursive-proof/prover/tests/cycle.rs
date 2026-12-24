//! The recursion closes at each of the four sets of shapes.
#[allow(dead_code)]
#[path = "../src/bin/cycle.rs"]
mod run;
use prover::shape::Variant::*;

#[test]
fn cycle() {
    for (v, bytes) in
        [(Seeded, [80_864, 59_840]), (CubeRoot, [127_880, 107_480]), (Johnson, [104_232, 65_584]), (Unique, [269_728, 212_096])]
    {
        assert_eq!(run::cycle(v, false, None), bytes);
    }
}
#[test]
fn cycle_on_plain_calls() {
    assert_eq!(run::cycle(Seeded, true, None), [80_864, 59_840]);
    assert_eq!(run::cycle(CubeRoot, true, None), [127_880, 107_480]);
}
