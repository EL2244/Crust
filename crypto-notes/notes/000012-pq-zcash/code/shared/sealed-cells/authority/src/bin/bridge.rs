//! bridge FILE: proves Au with its half of the bridge (K.3) on five transactions, and writes (pol_0, pol_1, alpha, rk, y) for their
//! eight cells, on which the value proofs of systems/sealed-cell-design/supply-option are then made.
use base::Rng;
use sc_authority::{chain::*, relation::*, sample::*, *};
use step::{Coins, System};
use values::signature::Scheme;
use values::*;

fn main() {
    let w = Wallet { shape_au: SHAPE_JOINED.into(), form: Form { cells: 32, bridge: true }, ..Wallet::new(15, Scheme::Ap) };
    let r = w.registry(System::Real);
    let (pv, p, g) = (Prover::new(&r, w.auth), &w.auth, &mut Rng::new(9));
    let mut file = vec![];
    for (t, n, cells) in [(1, 1, 1), (2, 3, 2), (5, 5, 1), (1, 1, 3), (3, 15, 1)] {
        let a = Account::new(p, g, t, n);
        let mut s = Subject { m: [g.dg(), g.dg(), g.dg()], ..Default::default() };
        let mut m = Masked { class: 0, quorums: vec![], cells: vec![] };
        for cell in 0..cells {
            let (pol, alpha, mask) = ([a.pol(); 2], g.dg(), values::sample::mask(g));
            let pad = bridge::pad(&alpha);
            let rk = bridge::commitment(p.suite, &pol, &pad, &mask);
            let y = bridge::masked(&rk, &pol, &pad);
            file.extend(bytes(&[&pol.concat()[..], &alpha, &rk, &y].concat()));
            s.rk.push(rk);
            s.bridge.push(bridge::public(&rk, &y));
            m.cells.push(CellOpening { cell, pol, mask, pad });
        }
        m.quorums = vec![a.quorum(p, &(0..t as usize).collect::<Vec<_>>(), &m.message(&s))];
        let o = pv.prove(&s, &[m], &Coins::default()).unwrap().encode();
        println!("Au, {t}-of-{n}, {cells} cells: {} bytes, accepted {}", o.len(), r.check_bytes(&o, &s.root(all_cells(cells))));
    }
    std::fs::write(std::env::args().nth(1).unwrap(), file).unwrap();
}
