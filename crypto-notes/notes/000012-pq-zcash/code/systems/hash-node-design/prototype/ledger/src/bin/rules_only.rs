//! rules_only N: the validator's time for a block of N payments without the check of the block proof (median, ms, one core).
use circuits::registry::*; use delivery::{Dk, L34}; use ledger::{body::X, chain::*, prove::draw, world::*, *}; use std::time::Instant; use step::System;
fn usage() -> ! { eprintln!("usage: rules_only N"); std::process::exit(2) }
fn main() { let n: usize = std::env::args().nth(1).and_then(|x| x.parse().ok()).filter(|n| *n > 0).unwrap_or_else(|| usage()); let r = Rules::specified(Params::SMALL, L34::CT); let cf = config(&r, System::StandIn, Shapes::TEST);
    let mut w = World::<L34>::new(r, cf, Box::leak(Box::new(granting(&cf))), 1); let (a, b) = (w.user(1), w.user(1)); w.mint(&vec![(a, 0, 5000); 2 * n]); w.settle(); let to = [w.payee(b, 6000)];
    let v: Vec<_> = (0..n).map(|i| { let p = w.users[a].w.build(&w.c, &[0], Some(w.users[a].w.notes[2 * i..2 * i + 2].to_vec()), &to, X::default(), vec![], 1, &Z).unwrap(); let (h, x) = draw(&w.c, &p).unwrap(); w.grant(p.version(&cf.p, x, 0, &[]), h) }).collect();
    let blk = w.force(&v, v[0].h).unwrap(); let blk = w.c.finish(blk); let mut t: Vec<f64> = (0..201).map(|_| { let s = Instant::now(); w.c.apply(w.reg, &blk).unwrap(); let e = s.elapsed().as_secs_f64() * 1e3; w.c.pop(); e }).collect();
    t.sort_by(f64::total_cmp); println!("block_{n}_rules\t{:.1}", t[100]); }
