//! Rows of the preparation: bytes and processor time for each view.
use super::*;
use crate::common::*;
use harness::bench::{Row, Setting, cells, quick};
use harness::seed::Seeds;

pub fn print() {
    // Each session has one key, so that all parties of a run fit in memory.
    for (_, n) in cells(&[(3, 4), (7, 10), (17, 25), (25, 37), (43, 64), (67, 100)]) {
        let views = if quick() { 64 } else { freshet::Setting::new(n).unwrap().span };
        let c = committee(n, Seeds::Run(0));
        let mut meter = Meter::new(n);
        let run = Run { wide: false, ..Run::new(&c, shape(views, views, 48, 15)) };
        let (mut s, holders) = prepare(&mut meter, &c, &run).unwrap().session(&c);
        let m = message(FIRST, b"block");
        let (notarization, _) = notarize(&c, &mut s, &m, &holders, |_, _| ()).unwrap();
        let made = finalize(&c, &mut s, &m, &open(&c, &m, &notarization), &holders, |_, _| ()).unwrap();
        assert_final(&s, &m, &made.bytes);
        let setting = Setting::new(c.setting.t, n, c.setting.f).with("views", views);
        let tally = meter.of(Phase::Offline);
        let bytes =
            |what, total: u64| Row::exact("freshet", &setting, what, total as usize / views, "B").print();
        bytes("bytes-offline", *tally.sent.iter().max().unwrap());
        bytes("in-bytes-offline", *tally.received.iter().max().unwrap());
        bytes("coordinator-bytes-offline", tally.received.iter().sum());
        bytes("store", (s.holdings[0].bytes().len() + freshet::stored::CHECK + s.table.bytes().len()) as u64);
        let time =
            |what, seconds: f64| Row::median("freshet", &setting, what, &[(seconds, views as u64)]).print();
        time("cpu-party-offline", tally.cpu.iter().copied().fold(0.0, f64::max));
        time("cpu-coordinator-offline", tally.coordinator_cpu);
    }
}
