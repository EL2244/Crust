//! What surrounds the relation of A: P under the option of two proofs, the prover's list, and shares.
use base::{without, Rng};
use sc_flat::ap::{Ap, Ideal, Signer};
use sc_flat::{sample::*, *};
use std::sync::Arc;
use step::{Cheat, Coins, Registry};
use values::*;

struct World {
    r: Rng,
    thief: Account,
    lone: Account,
    club: Account,
}
impl World {
    fn new<S: Signer>(f: &Form, s: &S) -> World {
        let mut r = Rng::new(7);
        let [thief, lone, club] = [(1, 1), (1, 1), (2, 3)].map(|(t, n)| Account::new(f.suite, s, &mut r, t, n));
        World { r, thief, lone, club }
    }
}
/// Under the option of two proofs, P of a first cell opens rk_0 to the commitment that A opens.
#[test]
fn value_proof_under_two_proofs() {
    let (s, f) = (Arc::new(Ap), Form { two: true, ..Form::flat(4) });
    let make = || pair(shape("A4m"), value::SHAPE_15, f, s.clone());
    let (r, mut w, id) = (make(), World::new(&f, &*s), value::ID as usize);
    assert_eq!(r.n[id].0.hash, 159);
    let (vp, pol) = (value::Params::sealed(15), [w.lone.policy.pol, w.thief.policy.pol]);
    let mut cells = values::sample::cells(&vp, &mut w.r, &pol.map(|x| [x; 2]), 9);
    let (usual, mask) = (cells[0].fact.rk, values::sample::mask(&mut w.r));
    let proved = |r: &Registry, x: &value::Witness| {
        let cheat = Cheat { force: true, ..Default::default() };
        r.step_with(id, 0, &[], vec![], x, &Coins::default(), &cheat).is_some_and(|o| r.check_bytes(&o.encode(), &x.fact.digest()))
    };
    assert!(!proved(&r, &cells[0]) && proved(&r, &cells[1]));
    (cells[0].cs, cells[0].fact.rk) = (f.suite.com("sp", &[1, 0, 0, 0], &mask), split_commitment(f.suite, &usual, 1, &mask));
    assert!(proved(&r, &cells[0]));
    // the victim's notes under the thief's policy
    let other = cells[1].fact.rk;
    (cells[0].free[0], cells[0].fact.rk) = (other, split_commitment(f.suite, &other, 1, &mask));
    assert!(!proved(&r, &cells[0]) && without(&["rk.split"], || proved(&make(), &cells[0])));
    // a later cell has no split
    (cells[1].cs, cells[1].fact.rk) = (cells[0].cs, cells[0].fact.rk);
    assert!(!proved(&r, &cells[1]));
}
/// Masks by their lowest cell, and policies in the order given.
#[test]
fn order_of_the_list() {
    let (s, f) = (Ideal::default(), Form::flat(8));
    let mut w = World::new(&f, &s);
    let p = Payment::new(f.suite, &mut w.r, &[[&w.lone, &w.thief], [&w.club; 2], [&w.thief; 2]]);
    for [a, b] in [[&w.lone, &w.thief], [&w.thief, &w.lone]] {
        let given = [w.club.sign(&s, 2, &p.m, 0, 2), a.sign(&s, 0, &p.m, 0, 5), w.club.sign(&s, 1, &p.m, 0, 2), b.sign(&s, 0, &p.m, 0, 5)];
        let x = p.assemble(&f, &s, &given).unwrap();
        let keys = [(a, 0), (b, 0), (&w.club, 1), (&w.club, 2)].map(|(q, i)| q.policy.members[i].0);
        assert!(x.checks[..4].iter().map(|c| c.kd).eq(keys) && holds(&f, &s, &x) == Ok(p.root()));
    }
}
/// Shares and the assembler. A bad share is refused. Without the named test the assembler takes it.
#[test]
fn shares() {
    let (s, f) = (Ideal::default(), Form::flat(8));
    let mut w = World::new(&f, &s);
    let p = Payment::new(f.suite, &mut w.r, &[[&w.thief; 2], [&w.club; 2], [&w.thief; 2]]);
    let parties = [Party { mask: 5, budget: 4 }, Party { mask: 2, budget: 4 }];
    let club = [0, 2].map(|i| w.club.sign(&s, i, &p.m, 0, 2));
    let of = |q, given: &[_]| share(&f, &s, &p.m, &p.rk, q, &p.cells, given);
    let [a, b] = [of(parties[0], &[w.thief.sign(&s, 0, &p.m, 0, 5)]).unwrap(), of(parties[1], &club).unwrap()];
    let joined = |a: &Share<()>| join(&f, &s, &p.m, &p.rk, &[(parties[1], b.clone()), (parties[0], a.clone())]);
    assert_eq!(holds(&f, &s, &joined(&a).unwrap()), Ok(p.root()));
    assert_eq!(of(Party { mask: 2, budget: 1 }, &club).err(), Some(Refusal::TooMany));
    let greedy = [(parties[0], a.clone()), (Party { mask: 2, budget: 5 }, b.clone())];
    assert_eq!(join(&f, &s, &p.m, &p.rk, &greedy).err(), Some(Refusal::TooMany));
    let changes: [(&[&str], fn(&mut Share<()>)); 5] = [
        (&["share.msg"], |x| x.msg[0] ^= 1),
        (&["share.budget"], |x| x.checks.push(x.checks[0].clone())),
        (&["share.first"], |x| x.checks[0].nw = 0),
        (&["share.inside", "share.relation"], |x| x.slots[1].pointer[0] = bits(4)),
        (&["share.relation"], |x| x.checks[3].kd[0] ^= 1),
    ];
    for (names, change) in changes {
        let mut x = a.clone();
        change(&mut x);
        assert_eq!(joined(&x).err(), Some(Refusal::Share), "{names:?}");
        assert!(without(names, || joined(&x)).is_ok(), "{names:?}");
    }
}
