//! Figures that rows and clocks give.
use harness::bench::rows;
use harness::meter::{charge, thread_time};
use harness::{Meter, Phase, Row, Setting};
use rustix::time::{ClockId, clock_gettime};
use std::time::Duration;

#[test]
fn a_timed_row_takes_31_samples_or_3_in_a_quick_run() {
    let due = if std::env::args().any(|a| a == "quick") { 3 } else { 31 };
    let row = Row::time("d", &Setting::new(2, 3, 1), "w", || std::thread::sleep(Duration::from_millis(6)));
    assert_eq!(row.runs, due);
}

#[test]
fn the_first_signature_waits_for_both_phases() {
    let mut meter = Meter::new(2);
    for (phase, seconds) in [(Phase::Offline, 5.0), (Phase::Online, 2.0)] {
        meter.begin(phase);
        meter.coordinator(|| charge((0.0, seconds)));
    }
    meter.signed();
    let all = rows("d", &Setting::new(2, 2, 1), &[meter]);
    let first = all.iter().find(|row| row.what == "wall-first").unwrap();
    assert_eq!((first.value / 1e3).round(), 7.0);
}

#[test]
fn the_time_of_a_thread_is_in_seconds() {
    let now = || Duration::try_from(clock_gettime(ClockId::ThreadCPUTime)).unwrap();
    let start = now();
    let ((), time) = thread_time(|| {
        let inner = now();
        while now() - inner < Duration::from_millis(30) {}
    });
    assert!(0.029 < time && time < (now() - start).as_secs_f64() + 0.001);
}
