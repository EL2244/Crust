use base::{failed, without, Rng};
use sc_authority::{chain::*, relation::*, sample::*, *};
use step::{Coins, Registry, System};
use values::signature::Scheme;
use values::*;

#[test]
fn joined_variant() {
    let w = Wallet { shape_au: SHAPE_JOINED.into(), ..Wallet::new(15, Scheme::Ap) };
    let r = Registry::new(registry_params(System::Real), [w.entries_au(), vec![w.entry_joined()]].concat());
    let (pv, g) = (Prover::new(&r, w.auth), &mut Rng::new(5));
    let a = Account::new(&w.auth, g, 1, 1);
    let cells = values::sample::cells(&w.value, g, &[[a.pol(); 2]], 7);
    let s = subject(g, &cells);
    let step = plan(&w.auth, &s, &[masked(&w.auth, &s, &cells, &[0], 0, &[(&a, &[0])])]).steps.remove(0);
    let o = r.step(JOINED, RELEASE, &[&pv.null], &(cells[0].clone(), step), &Coins::default()).unwrap();
    assert!(r.check_bytes(&o.encode(), &sn(&cells[0].fact.digest(), &values::au(&s.root(1)))));
    assert_eq!(r.n[JOINED].1 + 1, 623);
}

/// A transaction of np cells with the bridge; wrong names a cell whose y is made from another policy.
fn bridged(w: &Wallet, g: &mut Rng, by: &[&Account], wrong: Option<usize>) -> (Subject, Vec<CellOpening>) {
    let mut s = Subject { m: [g.dg(), g.dg(), g.dg()], ..Default::default() };
    let open = by.iter().enumerate().map(|(i, a)| {
        let (pol, pad, mask) = ([a.pol(); 2], bridge::pad(&g.dg()), values::sample::mask(g));
        let rk = bridge::commitment(w.auth.suite, &pol, &pad, &mask);
        let y = bridge::masked(&rk, &if wrong == Some(i) { [a.pol(), g.dg()] } else { pol }, &pad);
        s.rk.push(rk);
        s.bridge.push(bridge::public(&rk, &y));
        CellOpening { cell: i, pol, mask, pad }
    }).collect();
    (s, open)
}

#[test]
fn bridge_flows() {
    let w = Wallet { shape_au: SHAPE_JOINED.into(), form: Form { cells: 32, bridge: true }, ..Wallet::new(15, Scheme::Ap) };
    let r = w.registry(System::Real);
    assert_eq!(r.n[AU].1 + 1, 593);
    let (pv, p, g, co) = (Prover::new(&r, w.auth), &w.auth, &mut Rng::new(6), Coins::default());
    let sign = |s: &Subject, a: &Account, cells: &[CellOpening]| {
        let mut m = Masked { class: 0, quorums: vec![], cells: cells.to_vec() };
        m.quorums = vec![a.quorum(p, &(0..a.policy.t as usize).collect::<Vec<_>>(), &m.message(s))];
        m
    };
    for (t, n, c) in [(1, 1, 1), (2, 3, 1), (5, 5, 2), (7, 15, 1), (15, 15, 1), (1, 1, 32)] {
        let a = Account::new(p, g, t, n);
        let (s, open) = bridged(&w, g, &vec![&a; c], None);
        let o = pv.prove(&s, &[sign(&s, &a, &open)], &co).unwrap();
        assert!(r.check_bytes(&o.encode(), &s.root(all_cells(c))));
    }
    for np in [2, 3, 8] {
        let a: Vec<Account> = (0..np).map(|_| Account::new(p, g, 1, 1)).collect();
        let (s, open) = bridged(&w, g, &a.iter().collect::<Vec<_>>(), None);
        let part = |i: usize| (1 << i, pv.prove_part(&s, &[sign(&s, &a[i], &open[i..=i])], &co).unwrap());
        let o = pv.join(&s, &(0..np).map(part).collect::<Vec<_>>(), &co).unwrap();
        assert!(r.check_bytes(&o.encode(), &s.root(all_cells(np))));
    }
    let a = Account::new(p, g, 1, 1);
    let (s, open) = bridged(&w, g, &[&a, &a], Some(1));
    let step = plan(p, &s, &[sign(&s, &a, &open)]).steps.remove(0);
    failed();
    assert!(r.apply(AU, &[Z], &step).is_none() && failed() == ["bridge.test"]);
    assert!(without(&["bridge.test"], || r.apply(AU, &[Z], &step)).is_some());
}

fn single_tx(w: &Wallet, r: &Registry, raise: bool, a: &Account, c: usize, built: &[usize], signs: &[usize], bound: &[u64]) -> bool {
    let (p, g) = (&w.auth, &mut Rng::new(8));
    let cells = values::sample::cells(&w.value, g, &vec![[a.pol(); 2]; c], 7);
    let m = [g.dg(), g.dg(), g.dg()];
    let chain = |who: &[usize]| single::chain(&w.value, p, raise, &cells, &m, &|i, msg| {
        let x = msg(1, all_cells(c));
        let seat = |n: usize| who.get(n).map_or(Seat::idle(p), |k| Seat::signed(&a.policy, *k, n == 0, &x, &a.sign(p, *k, &x)));
        (1, all_cells(c), *bound.get(i).unwrap_or(&16), [seat(2 * i), seat(2 * i + 1)])
    });
    // the links are signed as built
    let (signed, mut proved) = (chain(built), chain(signs));
    proved.iter_mut().zip(&signed).all(|(x, y)| {
        x.cell.fact = y.cell.fact;
        r.apply(P, &[], x) == Some(y.fact())
    })
}

#[test]
fn single_proof_variant() {
    let w = Wallet::new(15, Scheme::Ideal);
    let [plain, raised] = [false, true].map(|b| Registry::new(registry_params(System::StandIn), vec![w.entry_single(b)]));
    let g = &mut Rng::new(9);
    let (a, b) = (Account::new(&w.auth, g, 7, 15), Account::new(&w.auth, g, 2, 3));
    let first: Vec<usize> = (0..7).collect();
    assert!(single_tx(&w, &plain, false, &a, 4, &first, &first, &[]));
    assert!(!single_tx(&w, &plain, false, &a, 4, &first, &[0, 2, 3, 4, 5, 6, 7], &[]), "seat 1 is away");
    assert!(!single_tx(&w, &plain, false, &a, 4, &first[..6], &first[..6], &[]), "six of seven");
    assert!(!single_tx(&w, &plain, false, &b, 2, &[0, 1], &[0, 2], &[]) && single_tx(&w, &raised, true, &b, 2, &[0, 1], &[0, 2], &[]));
    // boundaries at 4, 8 and 12 admit 648 of the 6,435 quorums
    let quorums = (0u32..1 << 15).filter(|x| x.count_ones() == 7);
    let seats = |x: u32| (0..15).filter(|i| x >> i & 1 == 1).collect::<Vec<usize>>();
    let fit = quorums.filter(|x| single_tx(&w, &raised, true, &a, 4, &[0, 1, 4, 5, 8, 9, 12], &seats(*x), &[4, 8, 12])).count();
    assert_eq!(fit, 648);
}

#[test]
fn single_proof_on_real_proofs() {
    let w = Wallet::new(15, Scheme::Ap);
    let r = Registry::new(registry_params(System::Real), vec![w.entry_single(false)]);
    assert_eq!((r.n[P].1 + 1, r.n[P].0.hash, r.size(P)), (835, 837, 59_347));
    let (p, g) = (&w.auth, &mut Rng::new(8));
    let a = Account::new(p, g, 2, 3);
    let cells = values::sample::cells(&w.value, g, &[[a.pol(); 2]], 7);
    let x = single::chain(&w.value, p, false, &cells, &[g.dg(), g.dg(), g.dg()], &|_, msg| {
        let m = msg(0, 1);
        (0, 1, 0, [0, 2].map(|k| Seat::signed(&a.policy, k, k == 0, &m, &a.sign(p, k, &m))))
    });
    let o = r.step(P, 0, &[], &x[0], &Coins::default()).unwrap();
    assert!(r.check_bytes(&o.encode(), &x[0].fact()));
}
