//! Times the streams of tables and the checks of plain lists, on one thread.
#[path = "../../../aggregate/list/tests/common/mod.rs"]
mod common;

use aggregate_list::check_from_bytes;
use std::hint::black_box;
use std::time::Instant;
use table_from_keys::{WORDS, eight_streams};

const RUNS: usize = 21;

/// The median, least and greatest time in ms of RUNS calls, after one that is not timed.
fn time(mut call: impl FnMut()) -> [f64; 3] {
    call();
    let mut ms = [0.0; RUNS].map(|_: f64| {
        let start = Instant::now();
        call();
        start.elapsed().as_secs_f64() * 1e3
    });
    ms.sort_by(f64::total_cmp);
    [ms[RUNS / 2], ms[0], ms[RUNS - 1]]
}

fn main() {
    let cpu = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let name = cpu.lines().find_map(|l| l.strip_prefix("model name")).unwrap_or(": unknown");
    println!("processor{}", name.trim_start());
    println!("built for AVX-512: {}; medians of {RUNS} runs", cfg!(target_feature = "avx512bw"));
    let mut out = Box::new([[0; 8]; WORDS]);
    for (keys, positions) in [(683, 683u64), (683, 171), (4032, 1008), (832, 112)] {
        let mut streams = 0;
        let table = time(|| {
            streams = 0;
            for first in (0..positions).step_by(8) {
                eight_streams(black_box(&[1; 7]), first, &mut out);
                black_box(&out);
                streams += 8
            }
        });
        let list = common::List::new(keys, true);
        let (bytes, signed) = (list.key_bytes(), list.signed());
        let whole = time(|| check_from_bytes(&bytes, &signed).unwrap());
        let shown = |t: [f64; 3]| format!("{:.1} ms ({:.1} to {:.1})", t[0], t[1], t[2]);
        println!("{positions} positions, as {streams} streams in {} compressions:", streams * WORDS / 8);
        println!("  streams {}; list of {keys} from key bytes {}", shown(table), shown(whole));
        println!("  streams over list {:.2}", table[0] / whole[0]);
    }
}
