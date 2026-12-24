use tuned::{circuit::Fv, claims::Leaf, phase::Phase}; use wide::{circuit::*, f8::unpack, merge::*, F};
use base::{block::*, field::eq_table, verify::*};
fn pt(n: usize, s: u64) -> Vec<F> { base::hash::prg(&[s, 0, 0, 0], 0, 3 * n).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect() }
#[test] fn claims_match_the_base_system() { let ci = wallet_circuit(&wallet_shape("toy")); let l = Leaf::new(&ci); let fv = |v: &[F]| -> Vec<Fv> { v.iter().map(|&v| Fv { v }).collect() }; let tab = |r: &[F]| eq_table(r, F::ONE);
    let (a, xw, rl) = (pt(3, 1), pt(8, 2), pt(14, 3)); let mut cf = vec![F::ZERO; 32]; cf[..2].copy_from_slice(&a[..2]); cf[2] = F::ONE;
    assert!(l.block([a[0], a[1]], a[2], &fv(&xw), &fv(&rl)).1 == Mv::block(&tab(&rl[..8]), &tab(&rl[8..])).dot(&cf, &skip_rows(a[2], &xw)));
    let (cf, xg, rw) = (pt(32, 4), pt(ci.sh.ng(), 5), pt(8 + ci.sh.nb, 6));
    assert!(l.glue(&fv(&cf), &fv(&xg), &fv(&rw)).1 == Mv::glue(&ci, &tab(&rw[..8]), &tab(&rw[8..])).dot(&cf, &tab(&xg))); }
#[test] fn same_table_as_the_base_system() { for (kind, n) in [("toy", 1), ("toy", 2), ("toy", 3), ("toy", 12), ("small", 14)] { let b = Batch::new(kind, n); let p = Phase::new(&b.merge); let (u, a) = b.table(); let mut t = p.empty();
    for rot in [1, 0] { let mut ch = b.children(); ch.rotate_left(rot); let o = p.run(&ch, &mut t).unwrap(); assert!(satisfied(b.merge.circuit(), &t) && (rot == 1 || o.acc == a.acc && o.stmt == a.stmt)); }
    assert!(u.w == t.w && u.x == t.x && unpack(&u.a) == unpack(&t.a) && unpack(&u.b) == unpack(&t.b)); } }
#[test] fn bad_wallet_proofs_are_refused() { let b = Batch::new("toy", 2); let p = Phase::new(&b.merge); let mut t = p.empty(); assert!(p.check(&b.proofs[0]));
    for i in (0..b.proofs[0].proof.len()).step_by(7) { let mut x = b.proofs[0].clone(); x.proof[i] ^= 1 << (i % 64); assert!(!p.check(&x) && p.run(&[&b.proofs[1], &x], &mut t).is_none()); }
    let mut x = b.proofs[0].clone(); x.stmt[2] ^= 1; assert!(!p.check(&x)); x = b.proofs[0].clone(); x.proof.push(0); assert!(!p.check(&x)); }
