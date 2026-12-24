use prover::{circuit::*, hash::*, prove::*, verify::*};
use std::time::Instant;
pub fn demo(c: &mut Cx, n: usize, s: u64) { // Merkle paths with private positions, comparisons and sums
    let mut acc = c.digest(&[s, 2, 3, 4]); let mut tot = c.word(5); let z = c.ck(0);
    for i in 0..n { let p = (acc[0].v() % 3) as usize; let e1 = c.bit(p == 1); let e2 = c.bit(p == 2); c.enforce(e1.f(), e2.f(), z.f());
        let t = c.ck(tweak(T_APP, 0, 0, i as u64)); let nx = c.node(&t, &acc, &e1, &e2, [&[i as u64, s, 1, 2], &[9, 9, s, i as u64]]);
        if i % 24 == 0 { let l = c.less(&acc, &nx); tot = c.alu(&tot, &nx[1], &l).0; } acc = nx; }
    acc[0] = acc[0].xor(&tot); c.publish_or_preimage(&std::array::from_fn(|i| acc[i].v()), &acc, [0; 12], &[0; 4]); }
/// leaf SHAPE  -- proves and checks a leaf circuit that fills the shape
fn main() { let sh = Shape::parse(&std::env::args().nth(1).unwrap());
    let n = sh.cap() - sh.zb() - 2; let mut c = Cx::new(Mode::Setup, &sh); demo(&mut c, n, 1); eprintln!("circuit {:?} ok {}", c.n, c.ok); let ci = c.finish().1.unwrap();
    if std::env::var("TAPE").is_ok() { let t = Instant::now(); let tape = true_words(tape_len(&sh)); let tr = t.elapsed().as_secs_f64();
        let mut c = Cx::new(Mode::Witness, &sh); demo(&mut c, n, 7); let w = c.finish().0; let x = w.x; let l = tape.len(); let p = prove_tape(&ci, &ci.vk, w, &[1; 4], tape).unwrap();
        println!("tape {} B draw {:.0} ms prove (cold) {:.0} ms ok {}", 8 * l, tr * 1e3, t.elapsed().as_secs_f64() * 1e3 - tr * 1e3, verify(&ci, &x, &p).0); return; }
    let (mut bp, mut bv, mut sum, mut cold, mut mx) = (1e9f64, 1e9f64, 0., 0., 0);
    for it in 0..21 { let t = Instant::now(); let mut c = Cx::new(Mode::Witness, &sh); demo(&mut c, n, 7 + it); let w = c.finish().0; let x = w.x;
        let p = prove(&ci, &ci.vk, w, &[it, 2, 3, 4], it == 20).unwrap(); let tp = t.elapsed().as_secs_f64(); let t = Instant::now(); let (ok, cn) = verify(&ci, &x, &p); let tv = t.elapsed().as_secs_f64();
        if it == 0 { cold = tp; } else { sum += tp / 20.; } mx = mx.max(p.len()); bp = bp.min(tp); bv = bv.min(tv); if it == 20 {
            println!("bits {:.2} n {} ok {} prove mean {:.0} cold {:.0} min {:.0} ms verify {:.2} ms bytes {} verifier {:?}", sh.bits(), n + 1, ok, sum * 1e3, cold * 1e3, bp * 1e3, bv * 1e3, mx * 8, cn); } assert!(ok); } }
