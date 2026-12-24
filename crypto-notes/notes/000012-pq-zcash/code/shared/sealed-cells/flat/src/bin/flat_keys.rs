//! Checks Lemma K' on the matrices of P and A: keys, counters, lengths and flags of every hash call.
use sc_flat::{ap::Ap, keys::*, *};
use std::collections::HashSet;
use std::sync::Arc;

fn main() {
    let of_p = ["st", "agg", "td", "ow", "pk", "cm", "leaf", "nf", "nt", "rk", "lk", "fg", "rs"];
    let two = Form { two: true, ..Form::flat(16) };
    for (name, set, f) in [("A4", "A4m", Form::flat(4)), ("A8", "A8f", Form::flat(8)), ("A16", "A16f", Form::flat(16)), ("A16, a = 2", "A16f", two)] {
        let r = pair(shape(set), values::value::SHAPE_15, f, Arc::new(Ap));
        let (p, a) = (r.c[values::value::ID as usize].as_ref().unwrap(), r.c[ID].as_ref().unwrap());
        for (name, ci, names) in [(name, a, &NAMED[..]), ("P", p, &of_p[..])] {
            let list = calls(ci);
            let free = |g: &dyn Fn(&Call) -> Option<u64>| list.iter().filter(|x| g(x).is_none()).count();
            println!("{name}: {} calls {:?}", list.len(), census(ci, names));
            println!("  not constant: counters {}, lengths {}, flags {}", free(&|x| x.counter), free(&|x| x.length), free(&|x| x.flags));
        }
        let k0: HashSet<_> = proof_keys(p).into_iter().chain(proof_keys(a)).collect();
        let others: HashSet<_> = signature_keys().into_iter().chain(NAMED.iter().chain(&of_p).map(|g| base::kdom(g))).collect();
        println!("  distinct keys in K0 {}, shared with named keys or K1 {}", k0.len(), k0.intersection(&others).count());
    }
}
