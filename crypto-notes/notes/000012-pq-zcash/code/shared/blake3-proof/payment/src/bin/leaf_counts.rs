use payment::{leaf::*, schedule::*}; use prover::circuit::*;
fn main() { let sh = Shape::parse("14,49,1,1,8,0,128,6,13,48,19,4,13,28,19,5,12,24,13");
    for (n, p) in [("100 TPS", Params::tps100()), ("50K TPS", Params::tps50k())] { for (i, o, b) in [(2, 2, false), (2, 2, true), (2, 4, false), (2, 32, false), (2, 32, true), (4, 4, false), (4, 32, true), (8, 32, true), (8, 8, false), (8, 32, false)] { let (_, c, m) = setup(&p, &Class { ins: i, outs: o, bus: b }, &sh); println!("{n} ({i},{o}) bus {b}: {c:?}"); if o == 2 && !b { println!("  {:?}", m.0); } } } }
