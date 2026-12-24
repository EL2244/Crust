//! Sizes and times of the forms of this build. The prover and the setup use all threads, and a check uses one.
include!("../tests/kit/name.rs");
#[path = "../tests/kit/mod.rs"]
mod kit;

use flat_prove::Pool;
use flat_verify::{Runner, Serial};
use harness::seed::Seeds;
use harness::{Row, Setting};
use kit::*;
use std::time::Instant;

const CELLS: [(usize, usize); 6] =
    [(17, 25), (67, 100), (171, 256), (683, 1024), (4032, 4032), (10923, 16128)];

/// The most memory that the process has held since the last call, where the system tells it.
fn peak() -> Option<usize> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    std::fs::write("/proc/self/clear_refs", "5").ok()?;
    let line = status.lines().find_map(|l| l.strip_prefix("VmHWM:"))?;
    Some(1024 * line.trim().strip_suffix(" kB")?.parse::<usize>().ok()?)
}
fn timed<T>(call: impl FnOnce() -> T) -> (T, (f64, u64)) {
    let start = Instant::now();
    (call(), (start.elapsed().as_secs_f64(), 1))
}
fn main() {
    let served = |n: usize| FORMS.into_iter().filter(move |f| n <= 1024 || f.1 == "registered");
    let Some(wanted) = std::env::args().find_map(|a| a.strip_prefix("form=").map(str::to_owned)) else {
        // Each form runs in a process of its own, so that no buffer of another form counts as its memory.
        for (s, n) in harness::bench::cells(&CELLS) {
            for form in served(n) {
                let mut child = std::process::Command::new(std::env::current_exe().unwrap());
                child.args([format!("{s}-of-{n}"), format!("form={}", form.1)]);
                assert!(child.args(harness::bench::quick().then_some("quick")).status().unwrap().success())
            }
        }
        return;
    };
    let repeats = if harness::bench::quick() { 1 } else { 5 };
    for (s, n) in harness::bench::cells(&CELLS) {
        let lists: Vec<_> =
            (0..repeats).map(|i| Signed::new(Seeds::Run(0), s, n, format!("block {i}").as_bytes())).collect();
        let (v, last) = (&lists[0], s - 1);
        harness::stock::assert_verifies(&v.keys[v.indices[last]], CONTEXT, b"block 0", &v.signatures[last]);
        for (form, name, id) in served(n).filter(|f| f.1 == wanted) {
            let setting = Setting::default().with("signers", s).with("keys", n).with("category", CATEGORY);
            let setting = setting.with_text("form", name);
            let many = setting.clone().with("threads", Pool.threads());
            peak();
            let (setup, time) = timed(|| Setup::new(form, &v.keys));
            Row::median(id, &many, "wall-setup", &[time]).print();
            let (objects, times): (Vec<_>, Vec<_>) =
                lists.iter().map(|v| timed(|| setup.aggregate(v).unwrap())).unzip();
            Row::median(id, &many, "wall", &times).print();
            if let Some(bytes) = peak() {
                Row::exact(id, &many, "peak-memory", bytes, "B").print()
            }
            let sizes: Vec<_> = objects.iter().map(|o| (o.len() as f64, 1)).collect();
            Row::mean(id, &setting, "verify-bytes", "B", &sizes).print();
            let check = || setup.check(&v.message, &objects[0], &Serial).unwrap();
            Row::time(id, &setting, "verify-time", check).print();
        }
    }
}
