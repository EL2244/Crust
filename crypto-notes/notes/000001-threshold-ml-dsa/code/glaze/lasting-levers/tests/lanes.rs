//! The draw of the words of a lane ends.
#[allow(dead_code)]
#[path = "common/coins.rs"]
mod dealt;
use dealt::{Dealt, FAR};
use glaze_lasting_levers::claims::Lanes;
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::layout::Layout;
use std::sync::mpsc;
use std::time::Duration;

/// The call runs on a thread of its own, so that a loop with no end fails the test.
#[test]
fn the_lanes_of_a_call_come_back() {
    let layout = Layout::new(2, 2, 2, 11, 128, false, Class::A).expect("a layout");
    let dealt = Dealt::new(&layout, 2, 1, &[]);
    let (record, (to, from)) = (dealt.run(&layout, 1, &|_, _| ()).expect("a run"), mpsc::channel());
    let count = Lanes::count(&layout);
    std::thread::spawn(move || to.send(Lanes::new(&layout, FAR, &record, 3, 1, &[9; 64])).is_ok());
    let lanes = from.recv_timeout(Duration::from_secs(20)).expect("lanes");
    assert_eq!(dealt.differences(&lanes).len(), count);
}
