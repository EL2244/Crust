//! times SYSTEM RUNS: proves and verifies each circuit RUNS + 1 times (run 0 first trims the heap), and writes the
//! times of the phases to standard error for times.py.
use prover::{circuit::*, recursion::*};
use skew::demo::*;
use std::time::Instant;

/// Peak resident memory in kB since the last call.
fn peak() -> u64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    let v = s.lines().find(|l| l.starts_with("VmHWM")).unwrap().split_whitespace().nth(1).unwrap().parse().unwrap();
    std::fs::write("/proc/self/clear_refs", "5").unwrap();
    v
}
extern "C" {
    fn malloc_trim(pad: usize) -> i32;
}

fn main() {
    let arg: Vec<String> = std::env::args().collect();
    assert!(arg.len() == 3, "usage: times SYSTEM RUNS");
    let s = NAMES.iter().position(|n| *n == arg[1]).unwrap();
    let runs: u64 = arg[2].parse().unwrap();
    let sh: Vec<Shape> = (0..4).map(|m| shape(m, FIT[s][m])).collect();
    let run = |a: &Any, name: &str, f: &dyn Fn(u64) -> Agg| {
        let mut last = None;
        for i in 0..=runs {
            eprint!("{} {} {} | ", NAMES[s], name, i);
            if i == 0 {
                unsafe { malloc_trim(0) };
            }
            peak();
            let t = Instant::now();
            let p = f(i);
            let (tp, m) = (t.elapsed().as_secs_f64(), peak());
            let t = Instant::now();
            assert!(a.verify(&p));
            eprintln!("  total {:.1} | verify {:.2} | kB {} |", tp * 1e3, t.elapsed().as_secs_f64() * 1e3, m);
            last = Some(p);
        }
        last.unwrap()
    };
    let w = wallet_circuit(&wallet_shape());
    {
        let a = Any::new(s, w.clone(), vec![]);
        run(&a, "wallet", &|i| a.wallet(i, true));
    }
    for (nodes, names) in [
        (binary_tree(&sh[0]), &["2-to-1-wallets", "2-to-1"][..]),
        (wide_tree(&sh[1..]), &["16-to-1", "8-to-1", "wrap", "block"]),
    ] {
        let a = Any::new(s, w.clone(), nodes.clone());
        let mut have: Vec<Agg> = (0..3).map(|i| a.wallet(i, false)).collect();
        for ((id, _), name) in nodes.iter().zip(names) {
            let ch = a.children(*id, &have);
            let p = run(&a, name, &|_| a.merge(*id, &ch, true).unwrap());
            have.push(p);
        }
    }
}
