//! Real proofs of A with real signatures.
use prover::circuit::Kdf;
use sc_flat::{ap::Ap, sample::*, *};
use std::sync::Arc;
use step::*;

// a small insecure shape
const SHAPE: &str = "11,52,1,1,8,1,220,6,11,8,0,5,7,4,0@9";
fn registry(f: Form) -> Registry {
    let p = Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "test" };
    Registry::new(p, vec![entry(ID, SHAPE, f, Arc::new(Ap))])
}
#[test]
fn honest_proofs_verify_and_calls_are_as_counted() {
    for (f, calls) in [(Form::flat(4), 1476), (Form::variant(3), 1136), (Form::variant(4), 1475), (Form::standard(3), 120 + 338 * 3)] {
        let r = registry(f);
        assert_eq!(r.n[ID].0.hash, calls);
        for (t, n, c) in [(1, 1, 1), (2, 3, 2), (3, 15, 32)] {
            let (p, given) = quorum(&f, &Ap, t, t, n, c);
            let o = r.step(ID, 0, &[], &p.assemble(&f, &Ap, &given).unwrap(), &Coins::default()).unwrap();
            assert!(r.check_bytes(&o.encode(), &p.root()) && !r.check_bytes(&o.encode(), &p.m[0]));
        }
    }
}
