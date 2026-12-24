//! The portable implementation of Check in shared/sealed-cells/reference agrees with ours, on full-size objects and on altered ones.
use circuits::{registry::*, tower::*, wallet::{flows::*, kit::*}}; use facts::{tree::Tree, *}; use step::{Coins, System};
#[test] fn agree() { let cf = Config { p: Params::SMALL, shapes: Shapes::SMALL, system: System::Real, cyclic: false, tower: true }; let r = build(&cf); let second = proving::bridge::table(&r);
    let (pv, mut w) = (Prover::new(&r, &cf, Coins::default()), World::new(cf.p, 1)); let a = Account::new(&mut w.r, 1, 1); let plans = [w.payment(&a, 1, [false; 2]), w.payment(&a, 1, [false; 2])]; let dr = w.draw(0, 0);
    let v: Vec<Piece> = plans.iter().map(|p| Piece { obj: pv.pay(p, &[approve(&pv, p, &p.all(), &[&a])], None, &dr).unwrap().obj, tree: Tree::leaf(p.version_digest(&cf.p, dr.x, 0).unwrap()), anc: w.anc.digest() }).collect();
    let (t, to) = (Tower::new(&r, cf.shapes, Coins::default()), Target { anc: w.anc, ring: &|_| None }); let d = t.descend(&[&v[0], &v[1]], &[], &[], &to, &[v[0].tree.root, v[1].tree.root]).unwrap();
    let (j, wide) = (r.step(J, 56, &[&pv.null.obj; 2], &circuits::wallet::apps::JoinWit { both: 1, fin: circuits::wallet::build::skip_fin() }, &pv.coins).unwrap(), t.first(&[&v[0]], &to).unwrap());
    for o in [&pv.null.obj, &v[0].obj, &j, &wide[0].obj, &d.obj, &t.release(&d).unwrap().obj, &t.seal(&d).unwrap().obj] { let b = o.encode(); assert!(r.check_bytes(&b, &o.root) && second.check(&b, &o.root) && !second.check(&b, &[9; 4]));
        for i in (0..3).chain((3..b.len()).step_by(b.len() / 71)) { let mut x = b.clone(); x[i] ^= 1 << (i % 8); assert!(!r.check_bytes(&x, &o.root) && !second.check(&x, &o.root), "{i}"); } }
    for id in [PAY, REL, SEAL] { let (d, f) = (r.dense(id), r.format[id].unwrap()); let e: Vec<_> = d.chunks(3).map(reference::field::F::at).collect(); assert!(second.mx((f.ng, f.nb, f.ib), &e[..f.rounds()]) == e[f.rounds()]); } }
