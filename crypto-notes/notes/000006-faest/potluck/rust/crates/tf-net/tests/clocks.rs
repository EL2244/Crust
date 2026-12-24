//! The clocks for the reports.

use std::time::Duration;
use tf_net::meter::{machine_time, process_cpu_time};

#[test]
fn waiting_takes_time_but_no_processor() {
    let before = [machine_time(), process_cpu_time()];
    std::thread::sleep(Duration::from_millis(200));
    assert!(machine_time() - before[0] >= Duration::from_millis(200));
    assert!(process_cpu_time() - before[1] < Duration::from_millis(100));
}
