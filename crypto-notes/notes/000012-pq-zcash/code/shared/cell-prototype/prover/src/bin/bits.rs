//! bits SHAPE.. : round-by-round bits, blocks and proof bytes of a parameter set
use prover::{circuit::*, verify::*};
fn count(s: &Shape) -> (Count, usize) { let mut c = Cx::native(); let n = verify_in(&mut c, &Circuit::empty(s), Default::default(), &Default::default(), &[]).steps; (c.n, n) }
fn main() { for a in std::env::args().skip(1) { let s = Shape::parse(&a); let (mut n, steps) = count(&s);
    if !s.keyed() { println!("{} {:.2} bits, {} blocks, {} B {:?}", a, s.bits(), s.cap(), 8 * n.read, n); continue; }
    // ternary paths vary in length: the mean is printed, then the range
    let least = count(&Shape { bin: 2, ..s.clone() }).0.read; n.read = least + 3 * s.slack() / 4;
    let tweaks: usize = (0..s.lv.len()).map(|l| prover::keyed::tweaks(fmt(&s, l), s.lv[l].d, s.lv[l].t)).sum();
    println!("{} {:.2} bits, {} blocks, {} B {:?}; {} to {} B, {steps} transcript steps, 2^{:.2} tweaks in trees", a, s.bits(), s.cap(), 8 * n.read, n, 8 * least, 8 * (least + s.slack()), (tweaks as f64).log2()); } }
