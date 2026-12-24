//! flat_bench [RUNS]: sizes and times of the flat authority proof, beside Au. Set RAYON_NUM_THREADS=1 for one core.
use base::Rng;
use prover::circuit::*;
use sc_flat::{ap::Ap, sample::*, *};
use std::sync::Arc;
use std::time::Instant;
use step::{Coins, Object, Registry, System};
use values::signature::Scheme;
use values::value;

fn timed<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t = Instant::now();
    let x = f();
    (x, t.elapsed().as_secs_f64() * 1e3)
}
/// A result, with the least and the median time.
fn median<T>(runs: usize, mut f: impl FnMut() -> T) -> (T, [f64; 2]) {
    let mut v: Vec<(T, f64)> = (0..runs).map(|_| timed(&mut f)).collect();
    v.sort_by(|a, b| a.1.total_cmp(&b.1));
    let times = [v[0].1, v[runs / 2].1];
    (v.swap_remove(0).0, times)
}
/// The calls that hash id, rank, reg, root and accumulator.
fn statement_calls(o: &Object) -> usize {
    base::count(|| values::statement(o.id as u64, o.rank, &base::Z, &o.root, &o.acc)).1 as usize
}
fn row(name: &str, r: &Registry, o: &Object, [least, proving]: [f64; 2], runs: usize) {
    let (bytes, sh) = (o.encode(), &r.entry(o.id).shape);
    let (ok, [_, checking]) = median(10 * runs + 1, || r.check_bytes(&bytes, &o.root));
    assert!(ok);
    let (calls, verifier) = (r.n[o.id].0.hash, step::verifier(sh).hash + statement_calls(o));
    println!("{name:18} {calls:6} {:7.2} {:7} {verifier:6} {least:7.1} {proving:7.1} {checking:6.2}", sh.bits(), bytes.len());
}
/// A payment of one cell from a t-of-n account: A, with the host's checks of the signatures, and P.
fn flat(name: &str, set: &str, shape_p: &str, f: Form, runs: usize, with_p: bool) {
    let r = pair(shape(set), shape_p, f, Arc::new(Ap));
    let (mut p, given) = quorum(&f, &Ap, 1, 1, 1, 1);
    let split = if f.two { p.split(f.suite, &mut Rng::new(6), 0) } else { Split::default() };
    let witness = || sc_flat::Witness { split: split.clone(), ..p.assemble(&f, &Ap, &given).unwrap() };
    let prove = || r.step(ID, 0, &[], &witness(), &Coins::default()).unwrap();
    let (o, t) = median(runs, prove);
    assert!(o.root == p.root());
    row(name, &r, &o, t, runs);
    if with_p {
        let vp = value::Params { suite: f.suite, d: 15, trapdoor: None };
        let w = values::sample::cells(&vp, &mut Rng::new(2), &[[given[0].policy.pol; 2]], 10).remove(0);
        let (o, t) = median(runs, || r.step(value::ID as usize, 0, &[], &w, &Coins::default()).unwrap());
        row("P", &r, &o, t, runs);
    }
}
fn recursive(runs: usize) {
    use authority::{chain::Prover, sample::*, Wallet};
    let wallet = Wallet::new(15, Scheme::Ap);
    let r = wallet.registry(System::Real);
    let (prover, p, rng) = (Prover::new(&r, wallet.auth), wallet.auth, &mut Rng::new(3));
    for (t, n) in [(1, 1), (2, 3), (7, 15), (15, 15)] {
        let a = Account::new(&p, rng, t, n);
        let cells = values::sample::cells(&wallet.value, rng, &[[a.pol(); 2]], 10);
        let s = subject(rng, &cells);
        let m = [masked(&p, &s, &cells, &[0], 0, &[(&a, &(0..t as usize).collect::<Vec<_>>())])];
        let (o, time) = median(runs, || prover.prove(&s, &m, &Coins::default()).unwrap());
        row(&format!("Au, {t} of {n}"), &r, &o, time, runs);
    }
    let parties: Vec<Account> = (0..8).map(|_| Account::new(&p, rng, 1, 1)).collect();
    let cells = values::sample::cells(&wallet.value, rng, &parties.iter().map(|a| [a.pol(); 2]).collect::<Vec<_>>(), 10);
    let s = subject(rng, &cells);
    let part = |i: usize| prover.prove_part(&s, &[masked(&p, &s, &cells, &[i], 0, &[(&parties[i], &[0])])], &Coins::default());
    let parts: Vec<_> = (0..8).map(|i| (1 << i, part(i).unwrap())).collect();
    let (o, time) = median(runs, || prover.join(&s, &parts, &Coins::default()).unwrap());
    row("Au, joining 8", &r, &o, time, runs);
}
/// How often a 15-of-15 proof takes longer than a single owner's.
fn quorum_timing(pairs: usize) {
    let f = Form::flat(16);
    let r = pair(shape("A16f"), value::SHAPE_15, f, Arc::new(Ap));
    let cases = [quorum(&f, &Ap, 4, 1, 1, 1), quorum(&f, &Ap, 5, 15, 15, 1)];
    let time = |i: usize| timed(|| r.step(ID, 0, &[], &cases[i].0.assemble(&f, &Ap, &cases[i].1).unwrap(), &Coins::default())).1;
    let longer = (0..pairs).filter(|k| if k % 2 == 0 { time(0) < time(1) } else { time(1) > time(0) }).count();
    println!("15 of 15 took longer than 1 of 1 in {longer} of {pairs} pairs");
}
/// The prover's phases on A16f, in ms, on standard error.
fn phases() {
    let (f, sh) = (Form::flat(16), Shape::parse(shape("A16f")));
    let build = |mode, w: &sc_flat::Witness<Vec<u64>>| {
        let mut c = Cx::new(mode, &sh);
        c.parallel(shared_blocks(&f, &sh), f.r);
        let root = authority(&mut c, &f, &Ap, w);
        let root = values::gadget::trapdoor(&mut c, &root, None, &base::Z);
        values::gadget::publish_flat(&mut c, ID as u64, &base::Z, &root);
        c.finish()
    };
    let ci = build(Mode::Setup, &sc_flat::Witness::empty(f.r)).1.unwrap();
    let (p, given) = quorum(&f, &Ap, 1, 1, 1, 1);
    for seed in 0..5 {
        let (w, checks) = timed(|| p.assemble(&f, &Ap, &given).unwrap());
        let (trace, witness) = timed(|| build(Mode::Witness, &w).0);
        eprint!("signatures {checks:.1} | witness {witness:.1} | ");
        prover::prove::prove_dbg(&ci, &ci.vk, trace, &[seed; 4], true, &mut Default::default()).unwrap();
        eprintln!();
    }
}
fn main() {
    println!("Times in ms: the least and the median for proving, and the median for Check");
    let runs = std::env::args().nth(1).map_or(9, |x| x.parse().unwrap());
    println!("{:18} {:>6} {:>7} {:>7} {:>6} {:>7} {:>7} {:>6}", "proof", "calls", "bits", "bytes", "verif.", "least", "median", "check");
    println!("With the seeded pin and the trapdoor branch");
    for (set, r) in [("A4m", 4), ("A4s", 4), ("A8f", 8), ("A8m", 8), ("A16f", 16), ("A16m", 16), ("A16s", 16)] {
        flat(set, set, value::SHAPE_15, Form::flat(r), runs, set == "A16s");
    }
    flat("A16f, no copies", "A16f", value::SHAPE_15, Form { copies: false, ..Form::flat(16) }, runs, false);
    flat("A16f, a = 2", "A16f", value::SHAPE_15, Form { two: true, ..Form::flat(16) }, runs, false);
    recursive(runs);
    println!("Without the pin");
    for set in ["A16f-unpinned", "A16m-unpinned", "A16s-unpinned"] {
        flat(set, set, value::SHAPE_15, Form::flat(16), runs, false);
    }
    println!("The variant of the standard-parts design: no pin, no trapdoor branch");
    for (set, r) in [("A3f", 3), ("A3m", 3), ("A4f", 4), ("A4m", 4), ("A8f", 8), ("A8m", 8), ("A16f", 16)] {
        let set = format!("{set}-unpinned");
        flat(&set, &set, value::SHAPE_UNPINNED, Form::variant(r), runs, r == 16);
    }
    quorum_timing(20);
    phases();
}
