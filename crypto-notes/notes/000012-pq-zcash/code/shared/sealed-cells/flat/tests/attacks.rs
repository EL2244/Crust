//! The attacks of src/attacks.rs, against the relation and through forced provers, and honest layouts.
use base::{failed, seen, set_hints, without};
use prover::circuit::Kdf;
use sc_flat::ap::{Ap, Ideal, Signer};
use sc_flat::attacks::*;
use sc_flat::sample::*;
use sc_flat::*;
use std::sync::Arc;
use step::{Cheat, Coins, Params, Registry, System};

fn run<S: Signer>(s: &S, accepted: impl Fn(&Form, &Forgery<S>) -> bool) -> usize {
    let mut n = 0;
    for (f, list) in suites::<S>() {
        for (name, make) in list {
            let x = make(&mut World::new(f, s));
            set_hints(x.hints.clone());
            assert!(!accepted(&f, &x), "{name} is accepted in {f:?}");
            failed();
            assert!(without(&[name], || accepted(&f, &x)), "{name} is refused without its check in {f:?}: {:?}", failed());
            set_hints(vec![]);
            n += 1;
        }
    }
    n
}

#[test]
fn against_the_relation() {
    let s = Ideal::default();
    let n = run(&s, |f, x| holds(f, &s, &x.w) == Ok(x.root));
    let aimed: Vec<_> = suites::<Ideal>().into_iter().flat_map(|x| x.1).map(|x| x.0).collect();
    let rest: Vec<_> = seen().into_iter().filter(|x| !aimed.contains(x)).collect();
    println!("{n} attacks; checks with no attack: {rest:?}");
    // If nm is no bit, the mask both equals the one before and misses the cover, so it is empty.
    assert_eq!(rest, ["a.nm.bit"]);
}
/// The same witnesses with real signatures, through a prover that is forced to prove them.
#[test]
fn against_forced_provers() {
    let n = run(&Ap, |f, x| {
        let shape = ["11,52,1,1,8,1,220,6,11,8,0,5,7,4,0@9", "12,52,1,1,8,1,400,6,12,8,0,5,8,4,0@9"][f.r / 8];
        let p = Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "test" };
        let r = Registry::new(p, vec![entry(ID, shape, *f, Arc::new(Ap))]);
        let cheat = Cheat { force: true, ..Default::default() };
        r.step_with(ID, 0, &[], vec![], &x.w, &Coins::default(), &cheat).is_some_and(|o| r.check_bytes(&o.encode(), &x.root))
    });
    println!("{n} forced proofs refused, and accepted once the check is deleted");
}

#[test]
fn layouts() {
    let (s, f) = (Ideal::default(), Form::flat(16));
    let mut w = World::new(f, &s);
    // the club funds cell 0, and a single owner cell 1, under another class
    let p = w.pay("cl");
    let given = [w.lone.sign(&s, 0, &p.m, 1, 2), w.club.sign(&s, 2, &p.m, 0, 1), w.club.sign(&s, 0, &p.m, 0, 1)];
    assert_eq!(holds(&f, &s, &p.assemble(&f, &s, &given).unwrap()), Ok(p.root()));
    assert_eq!(p.assemble(&f, &s, &given[..2]).err(), Some(Refusal::Quorum));
    assert_eq!(p.assemble(&Form::standard(3), &s, &given).err(), Some(Refusal::Masks));
    for t in 1..=15 {
        let (p, given) = quorum(&f, &s, t, t, 15, 32);
        assert_eq!(holds(&f, &s, &p.assemble(&f, &s, &given).unwrap()), Ok(p.root()));
        assert_eq!(p.assemble(&Form::flat(8), &s, &given).is_ok(), t <= 8);
    }
    // sixteen parties, one signature each
    let parties: Vec<Account> = (0..16).map(|_| Account::new(f.suite, &s, &mut w.r, 1, 1)).collect();
    let p = Payment::new(f.suite, &mut w.r, &parties.iter().map(|a| [a, a]).collect::<Vec<_>>());
    let given: Vec<_> = parties.iter().enumerate().map(|(i, a)| a.sign(&s, 0, &p.m, 0, 1 << i)).collect();
    assert_eq!(holds(&f, &s, &p.assemble(&f, &s, &given).unwrap()), Ok(p.root()));
}
/// Under the option of two proofs: two parties, a lone payer with an idle proof, and a single cell.
#[test]
fn two_proofs() {
    let (s, f) = (Ideal::default(), Form { two: true, ..Form::flat(16) });
    let mut w = World::new(f, &s);
    for (by, c0) in [("lt", 1), ("lt", 2), ("ll", 3), ("ll", 0), ("l", 0)] {
        let mut p = w.pay(by);
        let split = p.split(f.suite, &mut w.r, c0);
        for side in 0..by.len() as u64 {
            let mask = if by.len() == 1 { 1 } else { c0 ^ side * p.all() };
            let signer = if mask == 0 || mask == 2 && by == "lt" { &w.thief } else { &w.lone };
            let mut x = p.assemble(&f, &s, &[signer.sign(&s, 0, &p.m, 0, mask)]).unwrap();
            x.split = Split { side, ..split.clone() };
            assert_eq!(holds(&f, &s, &x), Ok(root_of_side(side, &p.m, &p.rk)));
        }
    }
}
