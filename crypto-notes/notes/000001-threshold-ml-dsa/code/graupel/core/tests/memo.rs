//! The memo of tests and benchmarks: who evaluates a block, and whose time holds the evaluation.
mod common;

use common::clear::{self, Clear};
use common::memo::Memo;
use graupel::dealer::deal_with;
use graupel::engine::{Engine, public_vectors};
use graupel::table::Table;
use harness::meter::{Meter, Phase, measured};
use harness::seed::fixed;

#[test]
fn each_party_bears_the_time_of_an_evaluation() {
    let dealt = deal_with(2, 3, &fixed("graupel/memo", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, |reader| Clear::load(reader).map(Memo::new)).unwrap();
    let (memo, vectors) = (table.engine(), public_vectors(&[1; 48]));
    // The time that each of three parties spent itself, and the time that the meter holds for it.
    let times = |serves: bool| {
        memo.serve(serves);
        let mut meter = Meter::new(3).with_threaded_parties();
        meter.begin(Phase::Offline);
        let spent = meter.local(&[0, 1, 2], &mut [(); 3], |_, ()| measured(|| memo.evaluate(&vectors)).1.0);
        (spent, meter.of(Phase::Offline).cpu.clone())
    };
    let (spent, held) = times(true);
    assert!(spent[1].max(spent[2]) < spent[0] / 4.0, "the first party alone evaluates");
    assert!(held.iter().all(|&time| time > 0.9 * spent[0] && time < 1.5 * spent[0]), "{held:?}");
    assert!(times(true).0[0] > spent[0] / 4.0, "the switch drops the block that was kept");
    // A party that is served alone bears the evaluation on the critical path too.
    let path = || {
        let mut meter = Meter::new(1).with_threaded_parties();
        meter.local(&[0], &mut [()], |_, ()| memo.evaluate(&vectors));
        meter.of(Phase::Keygen).wall
    };
    memo.forget();
    let (paid, served) = (path(), path());
    assert!(served > 0.5 * paid && served < 1.5 * paid, "{paid} {served}");
    let (spent, held) = times(false);
    assert!(spent.iter().all(|&time| time > spent[0] / 4.0), "each party evaluates");
    assert!((0..3).all(|i| held[i] >= spent[i] && held[i] < 1.5 * spent[i]), "nothing is charged");
}
