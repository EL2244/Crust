//! Hash calls and glue of the twelve wallet circuits at both scales, against the room in their geometries.
use payment::{leaf::*, sample::*, schedule::Params};
use prover::circuit::Shape;

fn main() {
    for (scale, p) in [(Scale::S, Params::tps100()), (Scale::L, Params::tps50k())] {
        for (g, classes) in all_classes(scale) {
            let sh = Shape::parse(g);
            for cl in classes {
                let (_, c, m) = setup(&p, &cl, &sh);
                println!("{scale:?} ({},{}): calls {} of {}, products {}, dot gates {}, adders {}, aux words {}", cl.ins, cl.outs, c.hash, sh.cap() - sh.zb() - 1, c.mul, c.dot, c.alu, c.aux);
                if (cl.ins, cl.outs) == (2, 2) { println!("  {:?}", m.0); }
            }
        }
        let mut one = p;
        one.one = true;
        println!("{scale:?} (2,2) with one signature check: calls {}", setup(&one, &Class { ins: 2, outs: 2, bus: false }, &Shape::parse(scale.geometries()[0])).1.hash);
    }
}
