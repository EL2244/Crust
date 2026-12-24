//! counts -- the merge circuits of Section J
use wide::{circuit::*, merge::*};
fn main() { for (kind, n) in [("small", 14), ("small", 56), ("small", 112), ("large", 88), ("large148", 72)] {
    let b = Batch::new(kind, n); let (m, c) = (&b.merge, b.merge.circuit()); let k = &m.reg.n[MERGE]; let (w, a) = m.witness(&b.children()).unwrap(); let t = table(c, &w);
    assert!(satisfied(c, &t) && m.statement(&a.stmt, &a.acc) == t.x && m.decide(&a.acc));
    println!("{n} {kind}: shape {} calls {} blocks {} of {} products {} dot groups {} linear {} constraints {} of {} entries {} copies {} digest calls {} calls per wallet proof {}",
        c.shape.id, k.hash, w.used, c.shape.blocks(), k.mul, k.dot, k.lin, 8 * c.groups(), 1 << c.shape.nw, c.entries(), 1 << c.kb, m.desc.calls, { let s = b.proofs[0].stmt; base::verify::verify(m.wallet(), &[1, s[0], s[1], s[2], s[3], 0, 0, 0], &b.proofs[0].proof).1.hash }); } }
