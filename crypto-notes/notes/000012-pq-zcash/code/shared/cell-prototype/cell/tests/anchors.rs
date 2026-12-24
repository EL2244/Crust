//! One block proof over cells with different anchors.
use cell::{kit::*, ledger::*, objects::*, proofs::*, tx::*};

#[test]
fn merges_across_anchors() {
    let ps = Real::new(&Params::new(1, false), "ap", SHAPE_SMALL, stamp::Profile::Throughput);
    let a = Acct::new(&ps.sg, 1, 1, 1);
    let mut w = World::new(&ps, NfSet::default(), 1);
    let notes = w.mint(&[(&a, 1_000_000); 3]);
    let (mut txs, mut proofs, mut anchors) = (vec![], vec![], vec![]);
    for n in notes {
        let mut d = w.draft(X::default(), &[(&a, Some(n), &a, 400_000), (&a, None, &a, 600_000)]);
        let x = w.make(&mut d, &[(0, 1, vec![(&a, vec![0])])]);
        anchors.push(x[0].x.h);
        proofs.extend(w.prove(&x).unwrap());
        txs.push(d.tx);
        w.skip(8);
    }
    assert!(anchors[0] < anchors[1] && anchors[1] < anchors[2]);
    let seal = ps.seal(&ps.and(&proofs).unwrap()).unwrap();
    w.mine(vec![], &txs, &[seal]).unwrap();
}
