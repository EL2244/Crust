//! A stand-in for Pay, to time shapes and to test the tower: one signature check and filler, exporting at(x, anc) for any x.
use facts::{gadgets::*, *}; use prover::circuit::*; use std::{any::Any, sync::OnceLock};

pub fn app(calls: usize, signature: bool) -> impl Fn(&mut Cx, &[Dv], Option<&dyn Any>) -> Dv + Send + Sync {
    static S: OnceLock<(Dg, sigrows::Sg)> = OnceLock::new();
    move |c, _, w| { let (x, a) = w.map_or((Z, Z), |w| *w.downcast_ref::<(Dg, Dg)>().unwrap()); let (x, a, start) = (c.digest(&x), c.digest(&a), c.n.hash);
        if signature { let r = sigrows::Rows::new("ap"); let (kd, s) = S.get_or_init(|| { let k = r.gen(&Z); (k.ak, r.sign(&k, &Z, &Z)) }); let (kd, m) = (c.digest(kd), c.digest(&Z)); r.verify_in(c, s, &kd, &m); }
        let (mut y, k) = (x.clone(), c.cd(&Z)); while c.n.hash + 2 < start + calls { y = up(c, &k, &y, None).1; }
        at(c, &x, &a) }
}
