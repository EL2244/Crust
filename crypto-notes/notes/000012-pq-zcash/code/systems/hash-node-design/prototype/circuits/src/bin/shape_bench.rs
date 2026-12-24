//! shape_bench: one step in each wallet shape, on the stand-in application and without the output check (table of "Shapes and costs").
//! Also the output check, true randomness, and the same proofs without the pin.
use circuits::{registry::*, standin}; use facts::*; use prover::circuit::*; use std::{any::Any, sync::atomic::Ordering, time::Instant}; use step::*;
fn null(c: &mut Cx, _: &[Dv], _: Option<&dyn Any>) -> Dv { c.cd(&Z) }
/// (least, median) of n runs, in ms
fn time<T>(n: usize, mut f: impl FnMut() -> T) -> (f64, f64) { f(); let mut v: Vec<f64> = (0..n).map(|_| { let t = Instant::now(); f(); t.elapsed().as_secs_f64() * 1e3 }).collect(); v.sort_by(f64::total_cmp); (v[0], v[n / 2]) }
fn main() { let (s, times) = (Shapes::SMALL, std::env::args().nth(1).as_deref() != Some("sizes")); let cf = Config { p: facts::Params::SMALL, shapes: s, system: System::Real, cyclic: false, tower: false };
    for (name, child, shape, k, calls) in [("c_s", s.c, s.c, 1, 612), ("c_l", Shapes::LARGE.c, Shapes::LARGE.c, 1, 640), ("rf_s", s.c, Shapes::RF, 1, 612), ("fast", Shapes::FAST, Shapes::FAST, 1, 612), ("b", s.c, s.b, 2, 700),
        ("c_unpinned", Shapes::UNPINNED.c, Shapes::UNPINNED.c, 1, 592)] {
        let r = from_table(&cf, vec![Entry::new(NULL, "null", child, (0, 0), &[], 1, 4, null), Entry::new(PAY, "pay", shape, (56, 184), &[NULL], k, 4, standin::app(calls, true)).shared(816)]);
        let (e, n) = (r.entry(PAY), r.step(NULL, 0, &[], &(), &Coins::default()).unwrap()); let kids = vec![&n; k]; let go = |c: &Coins| r.step(PAY, 168, &kids, &(Z, Z), c).unwrap(); let o = go(&Coins::default());
        let header = (10 + o.acc.len()).div_ceil(8) + (10 + o.acc.len()).div_ceil(128) - 1;
        if !times { println!("{name}_room\t{}\n{name}_used\t{}\n{name}_bytes\t{}\n{name}_verifier\t{}\n{name}_bits\t{:.2}", e.shape.cap() - e.shape.zb() - 1, r.n[PAY].0.hash, r.size(PAY), verifier(&e.shape).hash + header, e.shape.bits());
            if e.shape.zk { println!("{name}_random_bytes\t{}", 8 * prover::prove::tape_len(&e.shape)); } continue; }
        let with = time(41, || go(&Coins::default())); r.output_check.store(false, Ordering::Relaxed); let t = time(41, || go(&Coins::default()));
        println!("{name}_least\t{:.1}\n{name}_median\t{:.1}\n{name}_verify\t{:.2}\n{name}_check\t{:.2}", t.0, t.1, time(51, || r.verify(&o)).1, time(51, || r.check(&o)).1);
        if name == "c_s" { let u = time(41, || go(&Coins { tape: true, ..Default::default() })); println!("c_s_with_output_check\t{:.1}\nc_s_tape_least\t{:.1}\nc_s_tape_median\t{:.1}", with.1, u.0, u.1); } } }
