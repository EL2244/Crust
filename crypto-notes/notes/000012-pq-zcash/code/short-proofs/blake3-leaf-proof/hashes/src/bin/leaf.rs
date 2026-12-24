use hashes::{circuit::*, demo, prove::*, verify::*};
use std::time::Instant;
fn main() { let sh = Shape::parse(&std::env::args().nth(1).unwrap());
    let n = (1 << sh.nb) - sh.zb() - 1; let mut c = Cx::new(Mode::Setup, &sh); demo(&mut c, n, 1); eprintln!("circuit {:?} ok {}", c.n, c.ok); let ci = c.finish().1.unwrap();
    let (mut bp, mut bv) = (1e9f64, 1e9f64);
    for it in 0..5 { let t = Instant::now(); let mut c = Cx::new(Mode::Witness, &sh); demo(&mut c, n, 7 + it); let w = c.finish().0; let x = w.x;
        let p = prove(&ci, &ci.vk, w, &[it, 2, 3, 4], it == 4).unwrap(); let tp = t.elapsed().as_secs_f64(); let t = Instant::now(); let (ok, cn) = verify(&ci, &x, &p); let tv = t.elapsed().as_secs_f64();
        bp = bp.min(tp); bv = bv.min(tv); if it == 4 {
            println!("n {} ok {} prove {:.0} ms verify {:.2} ms bytes {} verifier {:?}", n, ok, bp * 1e3, bv * 1e3, p.len() * 8, cn); } assert!(ok); } }
