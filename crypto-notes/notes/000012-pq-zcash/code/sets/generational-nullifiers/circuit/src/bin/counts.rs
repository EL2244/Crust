//! Hash calls of the segment circuit, by rule, class, claim slots, outputs and signature.
use segment::{ledger::*, run::*};
fn main() {
    for name in ["none", "few", "hypertree"] {
        let s = Signer::named(name);
        for (slots, outs) in [(3, 1), (3, 2), (4, 1)] {
            let n: Vec<_> = (0..4)
                .map(|k| {
                    let (l, a, notes) = example(k, s.pk(), 1);
                    let r = native(&a.spend(&l, &s, k, slots, &notes, &vec![10; outs], 5));
                    assert!(r.0);
                    r
                })
                .collect();
            println!(
                "signature {name}, {slots} claim slots, {outs} outputs: calls in classes 0 to 3 {:?}",
                n.iter().map(|r| r.3.hash).collect::<Vec<_>>()
            );
            if (slots, outs) == (3, 1) {
                println!("  class 0 {:?}\n  class 1 {:?}\n  class 3 {:?}", n[0].2, n[1].2, n[3].3);
            }
        }
    }
}
