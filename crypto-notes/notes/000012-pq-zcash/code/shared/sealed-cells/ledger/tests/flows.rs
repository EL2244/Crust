use sc_ledger::{attack, flows, fuzz, host::*, rules::*, setups::*, tx::*};

#[test]
fn ideal_flows() {
    for (d, f, r) in [(Design::Sealed, Form::Tower, 0), (Design::Standard, Form::Bare, 3), (Design::Standard, Form::Tower, 3),
        (Design::Standard, Form::OneLayer, 3), (Design::FlatHash, Form::Tower, 8)] {
        flows::all::<kem::Toy>(&ideal(d, f, r), &mut |n, l| println!("{d:?} {f:?} {n}: {l}"));
    }
}

#[test]
fn ideal_upgrades() {
    flows::upgrade::<kem::Toy>(&ideal(Design::Sealed, Form::Tower, 0), &ideal_at(Design::Sealed, Form::Tower, 0, 19));
    flows::upgrade::<kem::Toy>(&ideal(Design::Standard, Form::Tower, 3), &ideal(Design::Standard, Form::OneLayer, 4));
}

#[test]
fn attacks_lose_and_need_their_checks() {
    for (d, f, r) in [(Design::Sealed, Form::Tower, 0), (Design::Standard, Form::OneLayer, 3)] {
        let s = || ideal(d, f, r);
        for a in attack::list::<kem::Toy>(&s()) { assert!(attack::run(&s, &a, true).ok(), "{}", a.name); }
    }
}

#[test]
fn histories() {
    for seed in 1..=8 { fuzz::history::<kem::Toy>(&ideal(Design::Sealed, Form::Tower, 0), seed, 200).unwrap(); }
}

/// A transaction that reaches a node as a value, and that no bytes encode.
#[test]
fn wrong_lengths() {
    let mut x = attack::Fx::<kem::Toy>::new(&ideal(Design::Sealed, Form::Tower, 0));
    let mut f = x.forge(x.a, &Request { accounts: vec![0], coins: vec![x.coin_a], ..Default::default() });
    let good = x.prove(&mut f).unwrap();
    assert!(check_bundle(&x.w.chain, &good).is_ok());
    let changes: [fn(&mut Tx); 2] = [|t| t.xauth.clear(), |t| t.xauth.push(t.xauth[0])];
    for change in changes {
        let mut b = good.clone();
        change(&mut b.tx);
        assert_eq!(check_bundle(&x.w.chain, &b), Err("C1.decode"));
    }
    f.tx.cells[0].mem.pop();
    let short = x.prove(&mut f).unwrap();
    assert_eq!(check_bundle(&x.w.chain, &short), Err("C1.decode"));
}
