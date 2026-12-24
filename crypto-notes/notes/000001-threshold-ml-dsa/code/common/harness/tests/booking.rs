//! Times follow the phase under which work is booked.
use harness::meter::charge;
use harness::{Meter, Phase};

#[test]
fn booked_work_takes_its_times_along() {
    let (mut meter, mut parties) = (Meter::new(2), [(); 2]);
    meter.begin(Phase::Offline);
    meter.local(&[0, 1], &mut parties, |_, _| charge((1.0, 1.0)));
    meter.book(Phase::Online);
    meter.idle(1);
    meter.local(&[0, 1], &mut parties, |_, _| charge((2.0, 3.0)));
    meter.coordinator(|| charge((4.0, 5.0)));
    let times = |phase| {
        let t = meter.of(phase);
        ([t.cpu[0], t.coordinator_cpu, t.wall].map(f64::round), t.busy.clone())
    };
    assert_eq!(times(Phase::Online), ([2.0, 4.0, 8.0], vec![1, 0]));
    assert_eq!(times(Phase::Offline), ([1.0, 0.0, 1.0], vec![1, 1]));
}
