use base::Rng;
use sc_authority::{chain::*, sample::*, *};
use step::{Coins, System};
use values::signature::Scheme;
use values::*;

fn flows(w: &Wallet, system: System, quorums: &[(u64, usize)], parties: &[usize]) {
    let r = w.registry(system);
    let (pv, p, co, mut g) = (Prover::new(&r, w.auth), w.auth, Coins::default(), Rng::new(3));
    let released = |a: &step::Object, s: &Subject, c: usize| {
        assert!(a.id == AU && a.rank == RELEASE && r.check_bytes(&a.encode(), &s.root(all_cells(c))));
        assert!(!r.check_bytes(&a.encode(), &s.root(all_cells(c) ^ 1)));
    };
    for &(t, n) in quorums {
        let a = Account::new(&p, &mut g, t, n);
        let cells = values::sample::cells(&w.value, &mut g, &[[a.pol(), a.pol()]], 7);
        let s = subject(&mut g, &cells);
        let who: Vec<usize> = (n - t as usize..n).collect();
        let m = [masked(&p, &s, &cells, &[0], (t % 3) as usize, &[(&a, &who)])];
        assert_eq!(plan(&p, &s, &m).steps.len(), 1.max(t as i64 - 4) as usize);
        released(&pv.prove(&s, &m, &co).unwrap(), &s, 1);
        let v = r.step(P, 0, &[], &cells[0], &co).unwrap();
        assert!(r.check_bytes(&v.encode(), &cells[0].fact.digest()));
    }
    // four single accounts in one mask of 32 cells; then one mask for each of np parties, whole and joined from parts
    let a: Vec<Account> = (0..16).map(|_| Account::new(&p, &mut g, 1, 1)).collect();
    let pols: Vec<[Dg; 2]> = (0..32).map(|i| [a[i % 4].pol(), a[i / 4 % 4].pol()]).collect();
    let cells = values::sample::cells(&w.value, &mut g, &pols, 7);
    let s = subject(&mut g, &cells);
    let by: Vec<(&Account, &[usize])> = a[..4].iter().map(|x| (x, &[0][..])).collect();
    let m = [masked(&p, &s, &cells, &(0..32).collect::<Vec<_>>(), 0, &by)];
    released(&pv.prove(&s, &m, &co).unwrap(), &s, 32);
    for &np in parties {
        let pols: Vec<[Dg; 2]> = (0..np).map(|i| [a[i].pol(); 2]).collect();
        let cells = values::sample::cells(&w.value, &mut g, &pols, 7);
        let s = subject(&mut g, &cells);
        let m: Vec<Masked> = (0..np).map(|i| masked(&p, &s, &cells, &[i], 0, &[(&a[i], &[0])])).collect();
        released(&pv.prove(&s, &m, &co).unwrap(), &s, np);
        let parts: Vec<_> = (0..np).map(|i| (1 << i, pv.prove_part(&s, &m[i..=i], &co).unwrap())).collect();
        released(&pv.join(&s, &parts, &co).unwrap(), &s, np);
    }
}

#[test]
fn ideal() {
    let q: Vec<(u64, usize)> = (1..=15).flat_map(|n| (1..=n as u64).map(move |t| (t, n))).collect();
    flows(&Wallet::new(15, Scheme::Ideal), System::StandIn, &q, &(2..=16).collect::<Vec<_>>());
}

#[test]
fn real() {
    flows(&Wallet::new(15, Scheme::Ap), System::Real, &[(1, 1), (2, 3), (5, 5), (7, 15), (15, 15)], &[2, 3, 16]);
}

#[test]
fn counts_and_sizes() {
    let r = Wallet::new(15, Scheme::Ap).registry(System::Real);
    for (id, calls, app, size) in [(AU0, 1376, 1356, 71_443), (AU, 2214, 465, 71_443), (ARR, 2135, 0, 71_443),
        (J, 3359, 9, 87_387), (P, 158, 155, 42_883)] {
        println!("{} {:?} {}", r.entry(id).name, r.n[id], r.size(id));
        assert_eq!((r.n[id].0.hash, r.n[id].1, r.size(id)), (calls, app, size));
    }
}

/// The joiner tests a part's id, rank and root, and runs Check.
#[test]
fn the_joiner_refuses_bad_parts() {
    let w = Wallet::new(15, Scheme::Ap);
    let r = w.registry(System::Real);
    let (pv, p, co, g) = (Prover::new(&r, w.auth), w.auth, Coins::default(), &mut Rng::new(4));
    let a = Account::new(&p, g, 1, 1);
    let cells = values::sample::cells(&w.value, g, &[[a.pol(); 2]; 2], 7);
    let s = subject(g, &cells);
    let m = |i| [masked(&p, &s, &cells, &[i], 0, &[(&a, &[0])])];
    let good = pv.prove_part(&s, &m(0), &co).unwrap();
    let early = pv.chain(&plan(&p, &s, &m(0)), PARTY - 1, &co).unwrap();
    let mut junk = good.clone();
    junk.proof[0] ^= 1;
    let other = step::Object { id: ARR, ..good.clone() };
    assert!(pv.accept_part(&s, 1, &good));
    for (names, cov, x) in [(&["part.rank"][..], 1, &early), (&["part.root"], 2, &good), (&["part.check"], 1, &junk),
        (&["part.id", "part.check"], 1, &other)] {
        base::failed();
        assert!(!pv.accept_part(&s, cov, x) && base::failed().last() == Some(&names[0]));
        assert!(base::without(names, || pv.accept_part(&s, cov, x)));
    }
}
