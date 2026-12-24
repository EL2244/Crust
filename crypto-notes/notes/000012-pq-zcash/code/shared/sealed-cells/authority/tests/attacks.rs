use base::{seen, without};
use sc_authority::{attacks::*, *};
use step::System;
use values::signature::Scheme;

#[test]
fn refused_intact_and_accepted_after_deletion() {
    let w = Wallet::new(15, Scheme::Ideal);
    let (r, all) = (w.registry(System::StandIn), all(&w));
    let mut bad = vec![];
    for a in &all {
        if !without(&a.delete, || a.wins(&w, &r)) {
            let f = without(&a.delete, || (a.apply(&w, &r), base::failed()).1);
            bad.push(format!("no win: {} {:?} {f:?}", a.what, a.delete));
        } else if a.apply(&w, &r) == Some(a.target(&w, &r)) {
            bad.push(format!("accepted: {}", a.what));
        }
    }
    for n in seen().into_iter().filter(|n| !n.starts_with("step.")) {
        if !all.iter().any(|a| a.delete.contains(&n)) && !IMPLIED.iter().any(|x| x.0 == n) {
            bad.push(format!("no attack on {n}"));
        }
    }
    assert!(bad.is_empty(), "{bad:#?}");
}

#[test]
fn circuits_agree_with_the_integer_model() {
    let w = Wallet::new(15, Scheme::Ideal);
    let n = mutate::compare(&w, &w.registry(System::StandIn), 1, 4000);
    assert!(n.iter().all(|x| x.1 > x.0 / 50), "{n:?}");
}
