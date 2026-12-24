use wide::{circuit::*, merge::*, F};
#[test] fn merge_circuit() { let b = Batch::new("toy", 6); let (m, c) = (&b.merge, b.merge.circuit()); let (t, a) = b.table();
    assert!(c.kb == 1 && satisfied(c, &t) && t.x == m.statement(&a.stmt, &a.acc) && m.decide(&a.acc));
    let mut u = t.clone(); u.w[40 * c.tb + W_CTR] ^= 1; assert!(!satisfied(c, &u));
    let mut acc = a.acc.clone(); *acc.last_mut().unwrap() ^= 1; assert!(!m.decide(&acc) && m.statement(&a.stmt, &acc) != t.x);
    // a corrupted wallet proof, or a proof for another statement, gives no witness
    let mut p = b.proofs[0].clone(); p.proof[300] ^= 1; let mut ch = b.children(); ch[3] = &p; assert!(m.witness(&ch).is_none());
    let mut p = b.proofs[0].clone(); p.stmt[0] ^= 1; let mut ch = b.children(); ch[5] = &p; assert!(m.witness(&ch).is_none()); }
#[test] fn admissibility() { let b = Batch::new("toy", 2); let c = b.merge.circuit(); assert!(admissible(c));
    let ctr = |c: &Circuit| c.rep.ent[3].iter().position(|e| e.word as usize & 63 == W_CTR).unwrap();
    // a counter with no constraint
    let mut d = c.clone(); let i = ctr(&d); d.rep.ent[3].remove(i); assert!(!admissible(&d));
    // a counter whose constant has tier 1
    let mut d = c.clone(); let e = d.rep.ent[3][ctr(c)]; let l = e.coef.0.iter().position(|&x| x == 1).unwrap();
    d.rep.ent[3].iter_mut().find(|x| x.row == e.row && x.word == c.public[0]).unwrap().coef.0[l] |= 1 << 58; assert!(!admissible(&d));
    // index bits that are not constrained to be bits
    let mut d = c.clone(); for e in &mut d.rep.ent[2] { if e.coef == F::ONE { e.coef = F::k(2); } } assert!(!admissible(&d)); }
#[test] fn descriptions() { let b = Batch::new("toy", 2); let w = &b.merge.words; assert!(describe(&[b.merge.circuit()]) == *w);
    assert!(parse(&w[..w.len() - 1]).is_none()); let mut v = w.clone(); v[2] = 99; assert!(parse(&v).is_none());
    let mut v = w.clone(); v[26] ^= 1; assert!(parse(&v).is_some() && digest(&v).0 != digest(w).0); }
