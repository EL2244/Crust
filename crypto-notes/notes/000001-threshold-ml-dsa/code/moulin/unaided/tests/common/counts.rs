//! A test of what the rows of a benchmark count, for each driver of whole runs.
use harness::meter::Tally;
use harness::seed::Seeds;
use harness::{Meter, Phase, Setting, To, bench};

use super::{Ended, Outcome};

/// The rounds of one key generation that passes, and of one batch.
const KEYGEN_ROUNDS: u64 = 31;
const BATCH_ROUNDS: u64 = 20;

/// The value of a row, and the count by which it divides.
pub fn row(meter: Meter, what: &str) -> (f64, u64) {
    let rows = bench::rows("test", &Setting::new(2, 2, 1), &[meter]);
    let row = rows.iter().find(|row| row.what == what).expect("the row");
    (row.value, row.runs)
}

/// On runs of two parties with batches of this size: the rows on key generation divide by keys, also where a try ended
/// by chance, and the pass rate divides by all prepared attempts. The search for each case starts at its number.
pub fn hold(size: u64, [again, void]: [u64; 2], run: impl Fn(&mut Meter, Seeds) -> Outcome) {
    let first = |from: u64, sought: &dyn Fn(&Meter, &Outcome) -> bool| {
        let mut each = (from..from + 150).map(|number| {
            let mut meter = Meter::new(2);
            let outcome = run(&mut meter, Seeds::Run(number));
            (number, meter, outcome)
        });
        let (number, meter, outcome) = each.find(|one| sought(&one.1, &one.2)).expect("such a run");
        println!("run {number}");
        (meter, outcome)
    };
    let (meter, _) = first(again, &|meter, _| meter.of(Phase::Keygen).rounds > KEYGEN_ROUNDS);
    assert_eq!(row(meter, "rounds-keygen").1, 1);
    let (meter, mut outcome) =
        first(void, &|meter, made| meter.of(Phase::Online).begun < size * made.batches);
    let prepared = size * outcome.batches;
    let void = prepared - meter.of(Phase::Online).begun;
    assert_eq!(outcome.void_share(), (void as f64, prepared));
    assert_eq!(row(meter, "accept"), (outcome.signatures.len() as f64 / prepared as f64, prepared));
    // The counts add up over batches.
    outcome.prepared(&mut Meter::new(2), 4, 1);
    assert_eq!(outcome.void, void + 3);
    // A batch counts as offline, but for a batch of four on more than 32 signers for which a message waits.
    for (signers, size, waits) in [(33, 4, true), (32, 4, true), (33, 5, true), (33, 4, false)] {
        let (mut meter, late) = (Meter::new(2), (signers, size, waits) == (33, 4, true));
        (outcome.signers, outcome.waits) = (vec![1; signers], waits);
        outcome.begin(&mut meter, &mut false, size);
        meter.round(&[0], &mut [(); 2], To::All(&[]), |_, _, _| Ok::<_, ()>(Vec::new()));
        let [offline, online] = [Phase::Offline, Phase::Online].map(|phase| meter.of(phase).clone());
        assert_eq!([offline.begun, offline.rounds, online.rounds], [!late, !late, late].map(u64::from));
    }
}

/// In a whole run of several batches whose attempts take these rounds, the number of batches that counted as online.
/// All others began the phase ahead of a message, whose time for batches leaves the public tables out.
pub fn late_batches(meter: &Meter, outcome: &Outcome, rounds: u64) -> u64 {
    let [offline, online] = [Phase::Offline, Phase::Online].map(|phase| meter.of(phase));
    let late = outcome.batches - offline.begun;
    assert!(outcome.batches > 1);
    assert_eq!(offline.rounds, BATCH_ROUNDS * offline.begun);
    assert_eq!(online.rounds, rounds * outcome.attempts + BATCH_ROUNDS * late);
    let busiest = offline.cpu.iter().copied().fold(0.0, f64::max);
    assert!(outcome.expansion > 0.005);
    assert!((outcome.batch_time(meter) + outcome.expansion - busiest).abs() < 1e-9);
    late
}

/// The counts of a phase in which no message arrives, so that they hold what comes before the first round alone.
pub fn before_messages<T>(phase: Phase, run: impl FnOnce(&mut Meter) -> Result<T, Ended>) -> Tally {
    let mut meter = Meter::new(4);
    meter.tamper(move |hop, message| (hop.phase != phase).then_some(message));
    assert!(run(&mut meter).is_err());
    meter.of(phase).clone()
}

/// In a whole run of two parties each spends time on public tables, in key generation and ahead of the first batch,
/// and the coordinator on the opening. The critical path holds both.
pub fn tables_count(run: impl Fn(&mut Meter) -> Result<Outcome, Ended>) {
    for phase in [Phase::Keygen, Phase::Offline] {
        let spent = before_messages(phase, &run);
        assert!(
            spent.begun == 1 && spent.cpu[0] > 0.005 && spent.cpu[1] > 0.005 && spent.coordinator_cpu > 0.0
        );
        assert!(spent.wall > spent.coordinator_cpu + spent.cpu[0] - 0.001);
    }
}
