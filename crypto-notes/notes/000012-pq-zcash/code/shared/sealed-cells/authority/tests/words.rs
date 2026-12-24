use base::Rng;
use prover::circuit::Mode;
use sc_authority::{chain::*, relation::*, sample::*, *};
use step::{Cheat, Coins, Object, System};
use values::signature::Scheme;
use values::*;
mod search;
use search::*;

#[test]
fn no_loose_word_in_the_applications() {
    let w = Wallet::new(15, Scheme::Ap);
    let (p, g) = (&w.auth, &mut Rng::new(1));
    let a: Vec<Account> = [(1, 1), (2, 3), (5, 9)].iter().map(|x| Account::new(p, g, x.0, x.1)).collect();
    let pols: Vec<[Dg; 2]> = (0..32).map(|i| if i < 2 { [a[2].pol(); 2] } else { [a[0].pol(), a[1].pol()] }).collect();
    let cells = values::sample::cells(&w.value, g, &pols, 9);
    for i in [0, 1, 31] {
        assert_eq!(application(&w.shape_p, &[], &|c, _| value::relation(c, &w.value, &cells[i]).digest), [(0, 0); 2]);
    }
    let s = subject(g, &cells);
    let masks = [masked(p, &s, &cells, &[0, 1], 1, &[(&a[2], &[0, 1, 3, 6, 8])]),
        masked(p, &s, &cells, &(2..32).collect::<Vec<_>>(), 2, &[(&a[0], &[0]), (&a[1], &[0, 2])])];
    let pl = plan(p, &s, &masks);
    let start = pl.start.clone().unwrap();
    // act of the last three Signers, and keep
    assert_eq!(application(&w.shape_au, &[], &|c, _| au0(c, p, Some(w.shared[0]), &start)), [(0, 0), (4, 0)]);
    // Same root: picks among equal digests, on_p with cov = 0, and what only a closing step reads.
    // Another root: keep, and in the first step the other 30 cells and two classes, which it does not cover.
    let mut root = model::au0(p, &start).unwrap();
    for (x, n) in pl.steps.iter().zip([[(128, 0), (1, 128)], [(3, 18), (1, 0)], [(3, 12), (1, 0)], [(34, 0), (1, 0)]]) {
        assert_eq!(application(&w.shape_au, &[root], &|c, r| relation::au(c, p, w.form, &r[0], x)), n);
        root = model::au(p, &root, x).unwrap();
    }
    let j = Join { m: classes(&s.m), r: s.r(), cov: [3, 12], o: [Z, [5; 4]], free: Z };
    let k = [0, 1].map(|i| sn(&part(j.cov[i], &j.m, &j.r), &j.o[i]));
    assert_eq!(application(&w.shape_au, &k, &|c, r| join(c, r, &j)), [(0, 0); 2]);
}

/// Whole steps, with their children's verifiers and the fold.
#[test]
fn no_loose_word_in_the_steps() {
    let w = Wallet::new(15, Scheme::Ap);
    let r = w.registry(System::Real);
    let whole = |id, rank, kids: &[&Object], x: &dyn std::any::Any, dynamic| search(&r.entry(id).shape, dynamic, &|c| {
        if c.mode == Mode::Setup { r.write(c, id); } else { r.assign(c, id, rank, kids, x, &Cheat::default()); }
    });
    for id in [AU0, AU, J] {
        whole(id, 0, &[], &(), false);
    }
    let (pv, p, co, g) = (Prover::new(&r, w.auth), w.auth, Coins::default(), &mut Rng::new(3));
    let a = Account::new(&p, g, 1, 1);
    let cells = values::sample::cells(&w.value, g, &[[a.pol(); 2]; 2], 7);
    let s = subject(g, &cells);
    let parts = [0, 1].map(|i| pv.prove_part(&s, &[masked(&p, &s, &cells, &[i], 0, &[(&a, &[0])])], &co).unwrap());
    let x = Join { m: classes(&s.m), r: s.r(), cov: [1, 2], ..Default::default() };
    let j = r.step(J, 13, &[&parts[0], &parts[1]], &x, &co).unwrap();
    // the trapdoor's preimage, and in P the words of reg
    assert_eq!(whole(P, 0, &[], &cells[0], true), [(0, 8), (0, 4)]);
    assert_eq!(whole(ARR, 14, &[&j], &(), true), [(0, 8), (0, 0)]);
}
