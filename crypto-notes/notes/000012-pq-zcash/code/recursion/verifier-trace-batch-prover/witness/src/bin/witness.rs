//! witness -- times of the witness phase, of the conversion and of the check on an incoming wallet proof (medians of warm runs)
use tuned::phase::Phase; use wide::merge::*;
fn main() { keep_memory(); for (kind, n) in [("small", 14), ("small", 56), ("small", 112), ("large", 88), ("large148", 72)] {
    let b = Batch::new(kind, n); let (m, ch) = (&b.merge, b.children()); let p = Phase::new(m); reset_peak(); let mut t = p.empty();
    let tuned = median(9, || { p.run(&ch, &mut t).unwrap(); }); let mem = peak(); let own = median(5, || { m.witness(&ch).unwrap(); }); let w = m.witness(&ch).unwrap().0; let conv = median(5, || { table(m.circuit(), &w); });
    let u = table(m.circuit(), &w); assert!(u.w == t.w && u.x == t.x && wide::f8::unpack(&u.a) == wide::f8::unpack(&t.a) && wide::f8::unpack(&u.b) == wide::f8::unpack(&t.b));
    let a = &b.proofs[0]; let x = [1, a.stmt[0], a.stmt[1], a.stmt[2], a.stmt[3], 0, 0, 0];
    let (check, fast) = (median(21, || assert!(base::verify::verify(m.wallet(), &x, &a.proof).0)), median(21, || assert!(p.check(a)))); let acc = p.run(&ch, &mut t).unwrap().acc; let dec = median(9, || assert!(m.decide(&acc)));
    println!("{n} {kind}: tuned {tuned:.4} s ({:.2} ms per proof) base {own:.3} s ({:.2}) conversion {conv:.4} s check {:.2} ms tuned check {:.2} ms decide {:.2} ms proof {} bytes memory of tuned {mem} MB", tuned * 1e3 / n as f64, own * 1e3 / n as f64, check * 1e3, fast * 1e3, dec * 1e3, 8 * a.proof.len()); } }
