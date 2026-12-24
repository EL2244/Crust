//! Sizes and times of each form: registration, inner proofs, aggregation and verification.
#[path = "../tests/common/mod.rs"]
mod common;

use aggregate::*;
use common::*;
use harness::{Row, Setting, bench};
use std::sync::atomic::{AtomicBool, Ordering};

const TEXT: [u8; 32] = [7; 32];

/// The greatest resident memory of the process, in bytes, where the system tells it. Pools keep their pages, so it
/// is read after the first run of a setting, in a process of its own, and a second call is a fault.
fn peak() -> Option<usize> {
    static ASKED: AtomicBool = AtomicBool::new(false);
    assert!(!ASKED.swap(true, Ordering::Relaxed), "one process measures one setting");
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let kb: usize =
        status.lines().find_map(|l| l.strip_prefix("VmHWM:"))?.trim_end_matches("kB").trim().parse().ok()?;
    Some(1024 * kb)
}

/// Prints the rows of some runs, and times the check of the last.
fn report(design: &str, setting: &Setting, runs: &[Run], verify: impl Fn(&[u8])) {
    let wall = |s: &Setting, what, f: &dyn Fn(&Run) -> f64| {
        Row::median(design, s, what, &runs.iter().map(|r| (f(r), 1)).collect::<Vec<_>>()).print()
    };
    let last = runs.last().unwrap();
    if last.register > 0.0 {
        wall(setting, "wall-register", &|r| r.register);
        Row::exact(design, setting, "header-bytes", last.header.len(), "B").print()
    }
    wall(setting, "wall-setup-prover", &|r| r.set_up.0);
    wall(setting, "wall-setup-aggregator", &|r| r.set_up.1);
    wall(setting, "wall-prove-inner", &|r| r.prove_inner);
    if last.middle > 0.0 {
        wall(setting, "wall-middle", &|r| r.middle)
    } else {
        wall(setting, "wall-check-inner", &|r| r.check_inner)
    }
    if last.join.1 > 0 {
        wall(setting, "wall-join", &|r| r.join.0);
        Row::exact(design, setting, "middle-bytes", last.join.1, "B").print()
    }
    Row::exact(design, setting, "inner-bytes", last.inner[0].len(), "B").print();
    for (k, set) in ["small", "fast"].into_iter().enumerate() {
        let s = setting.clone().with_text("set", set);
        wall(&s, "wall-aggregate", &|r| r.aggregate[k]);
        // Provers of different shards run side by side, each on its own machine.
        let checks = |r: &Run| r.check_inner * r.inner.len() as f64 + r.middle;
        wall(&s, "prove-time", &|r| r.prove_inner + checks(r) + r.aggregate[k]);
        let sizes: Vec<_> = runs.iter().map(|r| (r.aggregates[k].len() as f64, 1)).collect();
        Row::mean(design, &s, "verify-bytes", "B", &sizes).print();
        Row::time(design, &s, "verify-time", || verify(&last.aggregates[k])).print()
    }
}

/// Times the check in the verifier's plainer builds: the default one, which has no unsafe code, and the one
/// that takes the processor's carry-less product alone.
fn plain_checks(setting: &Setting, run: &Run) {
    macro_rules! time {
        ($build:ident) => {{
            use $build::two_layer::{load_for, open, verify};
            let h = open(&run.header, &$build::Id::trusted(&run.id).unwrap()).unwrap();
            let (systems, text) = (load_for(&h), text(&TEXT));
            let m = $build::Message::new(&text.ctx, &text.body).unwrap();
            let any = $build::Need::AtLeast(core::num::NonZeroU64::MIN);
            for (k, set) in ["small", "fast"].into_iter().enumerate() {
                let s = setting.clone().with_text("set", set).with_text("build", stringify!($build));
                let check = || drop(verify(&systems, &h, &m, &run.aggregates[k], any).unwrap());
                Row::time("moraine-two-layer", &s, "verify-time", check).print()
            }
        }};
    }
    time!(portable);
    time!(clmul)
}

const CELLS: [(usize, usize); 6] =
    [(17, 25), (67, 100), (171, 256), (683, 1024), (4032, 4032), (10_923, 16_128)];
const FORMS: [&str; 5] = ["module", "ring", "tree", "level3", "any-keys"];

/// The settings of a form at a cell.
fn parts(form: &str, t: usize, n: usize) -> Vec<&'static str> {
    let all = match form {
        "module" | "ring" => vec![("first", true), ("four", n == 1024), ("each", !bench::quick())],
        "tree" => vec![("first", true), ("eight", n == 1024), ("middle", n > 4096)],
        "level3" => vec![("first", n <= 1024)],
        _ => vec![("first", t <= any_keys::MOST_ENTRIES)],
    };
    all.into_iter().filter(|p| p.1).map(|p| p.0).collect()
}

/// Starts a process for each setting. The words form= and part= select among them, and alone marks such a process.
fn main() {
    let word = |key: &str| std::env::args().find_map(|a| a.strip_prefix(key).map(str::to_owned));
    let (form, part, alone) = (word("form="), word("part="), std::env::args().any(|a| a == "alone"));
    let forms = &FORMS[..if bench::quick() && form.is_none() { 1 } else { FORMS.len() }];
    for (t, n) in bench::cells(&CELLS) {
        for f in forms.iter().filter(|f| form.as_ref().is_none_or(|x| x == *f)) {
            for p in parts(f, t, n).into_iter().filter(|p| part.as_ref().is_none_or(|x| x == p)) {
                if alone {
                    run(f, p, t, n);
                    continue;
                }
                let mut child = std::process::Command::new(std::env::current_exe().unwrap());
                child.args([format!("{t}-of-{n}"), format!("form={f}"), format!("part={p}"), "alone".into()]);
                assert!(child.args(bench::quick().then_some("quick")).status().unwrap().success())
            }
        }
    }
}

/// The rows of one setting.
fn run(form: &str, part: &str, t: usize, n: usize) {
    let (repeats, m) = (if bench::quick() { 1 } else { 3 }, message(&text(&TEXT)));
    let id = |r: &Run| Id::trusted(&r.id).unwrap();
    let (at, each) = (indices(t, n), |i: usize| text(&[&TEXT[..24], &(i as u64).to_le_bytes()].concat()));
    let setting = Setting::new(t, n, t - 1).with_text("form", form).with("threads", threads().get());
    let runs =
        |design: &str, setting: &Setting, run: &dyn Fn(&[harness::stock::Signer]) -> Run| -> Vec<Run> {
            let first = run(&signers(0, n));
            if let Some(bytes) = peak() {
                Row::exact(design, setting, "peak-memory", bytes, "B").print()
            }
            core::iter::once(first).chain((1..repeats).map(|r| run(&signers(r, n)))).collect()
        };
    let last = repeats as usize - 1;
    macro_rules! two {
        ($form:ident, $run:ident, $shard:literal) => {{
            let most = if part == "four" { t.div_ceil(4) } else { usize::MAX };
            let groups = groups(&at, if n > 1024 { $shard } else { n }, most);
            let design = "moraine-two-layer";
            let named = setting.clone().with_text("messages", if part == "each" { "each" } else { "one" });
            let named = if part == "four" { named.with("proofs", 4) } else { named };
            let body = |i| if part == "each" { each(i) } else { text(&TEXT) };
            let all = runs(design, &named, &|s| $run(s, &groups, &body));
            let h = $form::open(&all[last].header, &id(&all[last])).unwrap();
            let systems = $form::load_for(&h);
            if part == "each" {
                let lists = [pair_list(&at, &each)];
                let many = |b: &[u8]| drop($form::verify_each(&systems, &h, &lists, b).unwrap());
                return report(design, &named, &all, many);
            }
            report(design, &named, &all, |b| drop($form::verify(&systems, &h, &m, b, ANY).unwrap()));
            if part == "first" {
                Row::time(design, &setting, "load-time", || $form::load_for(&h)).print();
                if form == "module" {
                    plain_checks(&named, &all[last])
                }
            }
        }};
    }
    match form {
        "module" => two!(two_layer, run_two_layer, 4032),
        "ring" => two!(ring, run_ring, 4080),
        "tree" => {
            let (groups, left, setting) = match part {
                "eight" => (groups(&at, n, t.div_ceil(8)), 1, setting.with("proofs", 8)),
                "middle" => (groups(&at, 1024, 1008), 1, setting.with("middle", 1)),
                _ => (groups(&at, 1024, 1008), 4, setting),
            };
            let all = runs("merging", &setting, &|s| run_tree(s, &groups, &text(&TEXT), left));
            let h = tree::open(&all[last].header, &id(&all[last])).unwrap();
            let systems = tree::load_for(&h);
            let check = |b: &[u8]| drop(tree::verify(&systems, &h, &m, b, ANY, tree::DEFAULT_DEPTH).unwrap());
            report("merging", &setting, &all, check)
        }
        "level3" => {
            let all = runs("moraine-two-layer", &setting, &|s| run_level3(s, &at, &text(&TEXT)));
            let h = level3::open(&all[last].header, &id(&all[last])).unwrap();
            let systems = level3::load_for(&h);
            let check = |b: &[u8]| drop(level3::verify(&systems, &h, &m, b, ANY).unwrap());
            report("moraine-two-layer", &setting, &all, check)
        }
        _ => {
            let nu = if t <= 48 {
                6
            } else if t <= 240 {
                8
            } else {
                10
            };
            let all = runs("unregistered-keys", &setting, &|s| run_any(&s[..t], nu, t.div_ceil(1008), each));
            let (held, systems) = (entries(&signers(repeats - 1, t), each), any_keys::load());
            let held: Vec<_> = held.iter().map(|x| (&x.0, &x.1)).collect();
            report("unregistered-keys", &setting, &all, |b| any_keys::verify(&systems, &held, b).unwrap());
            let keys: Vec<_> = signers(repeats - 1, t).iter().map(|s| s.public_key()).collect();
            for (k, set) in ["small", "fast"].into_iter().enumerate() {
                let s = setting.clone().with_text("set", set).with_text("keys", "bytes");
                let entry = |(i, key): (usize, &Vec<u8>)| {
                    let text = each(i);
                    (any_keys::Key::new(key).unwrap(), any_keys::Message::new(&text.ctx, &text.body).unwrap())
                };
                let check = || {
                    let made: Vec<_> = keys.iter().enumerate().map(entry).collect();
                    let made: Vec<_> = made.iter().map(|x| (&x.0, &x.1)).collect();
                    any_keys::verify(&systems, &made, &all[last].aggregates[k]).unwrap()
                };
                Row::time("unregistered-keys", &s, "verify-time", check).print()
            }
        }
    }
}
