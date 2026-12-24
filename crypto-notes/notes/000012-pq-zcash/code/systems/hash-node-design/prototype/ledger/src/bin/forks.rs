//! forks RUNS STEPS: the random search over forks on the stand-in, with all checks and with one check deleted at a time.
use circuits::registry::*; use delivery::{Dk, Toy}; use ledger::{chain::Rules, search::run, world::*, Params}; use rayon::prelude::*; use step::System;
const DELETED: [&str; 12] = ["K3.late", "K3.early", "K4.tg0", "K4.tg1", "K4.bw", "K4.fwd.life", "K1.check", "undo.sets", "undo.trees", "undo.ring", "undo.pool", "scan.rewind"];
fn usage() -> ! { eprintln!("usage: forks RUNS STEPS"); std::process::exit(2) }
fn main() { let a: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap_or_else(|_| usage())).collect(); if a.len() != 2 { usage() }
    let r = Rules::short(Params::SMALL, Toy::CT); let cf = config(&r, System::StandIn, Shapes::TEST); let reg = &*Box::leak(Box::new(build(&cf)));
    std::panic::set_hook(Box::new(|_| ()));
    let go = |off: &[&str], seed: usize| base::without(off, || std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(&mut World::<Toy>::new(r.clone(), cf, reg, seed as u64), a[1]))).unwrap_or(Err("an honest block refused")));
    let clean: Vec<_> = (0..a[0]).into_par_iter().map(|s| go(&[], s)).collect(); let mut n = [0; 4]; for c in &clean { for (x, y) in n.iter_mut().zip(c.expect("with all checks")) { *x += y; } }
    println!("all checks: {} runs of {} steps, nothing found; {} spends mined at once, {} kept versions and blocks mined later, {} forks, {} epoch trees undone", a[0], a[1], n[0], n[1], n[2], n[3]);
    let mut hit = 0; for d in DELETED { let mut f: Vec<&str> = (0..a[0]).into_par_iter().filter_map(|s| go(&[d], s).err()).collect(); let k = f.len(); f.sort(); f.dedup(); hit += (k > 0) as usize; println!("without {d}: {k} runs find {f:?}"); }
    println!("deletions exposed: {hit} of {}", DELETED.len()); }
