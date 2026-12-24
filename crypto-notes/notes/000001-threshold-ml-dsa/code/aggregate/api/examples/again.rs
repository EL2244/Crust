//! The memory and the times of several whole runs in one process, at the settings of the benchmark.
//!
//! Each setting has a process of its own, which plays all parts on new keys in each run and drops what a run gave
//! before the next. A line gives the greatest resident memory after each run, what it gained from the first run to
//! the last, and the memory that is still resident at the end. With the word times it also gives the median times.
//! Words: T-of-N, form= and part= select as in the benchmark, and runs= sets the count of runs (3).
#[path = "../tests/common/mod.rs"]
mod common;

use aggregate::any_keys;
use common::*;
use harness::bench;

const TEXT: [u8; 32] = [7; 32];
const CELLS: [(usize, usize); 6] =
    [(17, 25), (67, 100), (171, 256), (683, 1024), (4032, 4032), (10_923, 16_128)];
const FORMS: [&str; 5] = ["module", "ring", "tree", "level3", "any-keys"];

/// A figure of the process's status, in MB.
fn status(name: &str) -> f64 {
    let all = std::fs::read_to_string("/proc/self/status").unwrap();
    let line = all.lines().find_map(|l| l.strip_prefix(name)).unwrap();
    line.trim_end_matches("kB").trim().parse::<f64>().unwrap() * 1024e-6
}

fn parts(form: &str, t: usize, n: usize) -> Vec<&'static str> {
    let all = match form {
        "module" | "ring" => vec![("first", true), ("four", n == 1024), ("each", true)],
        "tree" => vec![("first", true), ("eight", n == 1024), ("middle", n > 4096)],
        "level3" => vec![("first", n <= 1024)],
        _ => vec![("first", t <= any_keys::MOST_ENTRIES)],
    };
    all.into_iter().filter(|p| p.1).map(|p| p.0).collect()
}

/// One whole run of a setting, on the keys of a seed.
fn run(form: &str, part: &str, t: usize, n: usize, seed: u64) -> Run {
    let (at, each) = (indices(t, n), |i: usize| text(&[&TEXT[..24], &(i as u64).to_le_bytes()].concat()));
    let (keys, body) = (signers(seed, n), |i| if part == "each" { each(i) } else { text(&TEXT) });
    let cut = |shard| {
        groups(&at, if n > 1024 { shard } else { n }, if part == "four" { t.div_ceil(4) } else { usize::MAX })
    };
    match (form, part) {
        ("module", _) => run_two_layer(&keys, &cut(4032), &body),
        ("ring", _) => run_ring(&keys, &cut(4080), &body),
        ("tree", "eight") => run_tree(&keys, &groups(&at, n, t.div_ceil(8)), &text(&TEXT), 1),
        ("tree", _) => {
            run_tree(&keys, &groups(&at, 1024, 1008), &text(&TEXT), if part == "middle" { 1 } else { 4 })
        }
        ("level3", _) => run_level3(&keys, &at, &text(&TEXT)),
        _ => {
            let nu = [(48, 6), (240, 8), (usize::MAX, 10)].into_iter().find(|x| t <= x.0).unwrap().1;
            run_any(&keys[..t], nu, t.div_ceil(1008), each)
        }
    }
}

fn report(form: &str, part: &str, t: usize, n: usize, runs: u64, times: bool) {
    let (mut peaks, mut seconds) = (Vec::new(), [const { Vec::new() }; 5]);
    for seed in 0..runs {
        let r = run(form, part, t, n, seed);
        let own = [
            r.set_up.0 + r.set_up.1,
            r.prove_inner,
            r.check_inner + r.middle,
            r.aggregate[0],
            r.aggregate[1],
        ];
        seconds.iter_mut().zip(own).for_each(|(all, x)| all.push(x));
        drop(r);
        peaks.push(status("VmHWM:"))
    }
    let (first, last) = (peaks[0], peaks[peaks.len() - 1]);
    let list: Vec<_> = peaks.iter().map(|p| format!("{p:.0}")).collect();
    print!("{t}-of-{n} {form} {part}: peaks {} MB, ", list.join(" "));
    print!("gain {:.0}%, resident {:.0} MB", 100.0 * (last / first - 1.0), status("VmRSS:"));
    if times {
        let names = ["set-up", "inner", "check or middle", "small", "fast"];
        for (name, all) in names.into_iter().zip(&mut seconds) {
            all.sort_by(f64::total_cmp);
            print!(", {name} {:.3} s", all[all.len() / 2])
        }
    }
    println!()
}

fn main() {
    let word = |key: &str| std::env::args().find_map(|a| a.strip_prefix(key).map(str::to_owned));
    let (form, part, runs) = (word("form="), word("part="), word("runs=").map_or(3, |x| x.parse().unwrap()));
    let (alone, times) = (word("alone").is_some(), word("times").is_some());
    if !alone {
        let vector = cfg!(target_feature = "avx512f");
        println!("{} threads, {runs} runs, built for AVX-512: {vector}", threads())
    }
    for (t, n) in bench::cells(&CELLS) {
        for f in FORMS.into_iter().filter(|f| form.as_ref().is_none_or(|x| x == f)) {
            for p in parts(f, t, n).into_iter().filter(|p| part.as_ref().is_none_or(|x| x == p)) {
                if alone {
                    report(f, p, t, n, runs, times);
                    continue;
                }
                let mut child = std::process::Command::new(std::env::current_exe().unwrap());
                child.args([
                    format!("{t}-of-{n}"),
                    format!("form={f}"),
                    format!("part={p}"),
                    format!("runs={runs}"),
                ]);
                assert!(child.arg("alone").args(times.then_some("times")).status().unwrap().success())
            }
        }
    }
}
