//! A prover that holds the witnesses of the last two cells of a three-cell payment, which contain no approval,
//! changes the salt of the link between them and proves both again.
use cell::{build::*, kit::*, ledger::*, objects::*, proofs::*, tx::*};

fn main() {
    let ps = Leaves::new(&Params::new(1, false), "ap", SHAPE_SMALL); // real proofs, not merged
    let a = &Acct::new(&ps.sg, 1, 1, 1); // one key, t = 1
    let mut w = World::new(&ps, NfSet::default(), 2);
    let notes = w.mint(&[(a, 1_000_000); 3]);
    let actions: Vec<_> = notes.iter().flat_map(|n| [(a, Some(*n), a, 1_000_000), (a, None, a, 0)]).collect();
    let mut d = w.draft(X::default(), &actions);
    let honest = w.make(&mut d, &[(0, 5, vec![(a, vec![0])])]);
    let proofs = w.prove(&honest).unwrap();
    let approvals: Vec<u64> = honest.iter().map(|x| x.a.iter().map(|q| q.row.act).sum()).collect();
    println!("approvals in the witnesses of cells 0, 1, 2: {approvals:?}");

    // The stranger uses only honest[1], honest[2], the public transaction and the proof of cell 0.
    let (mut tx, anchor) = (d.tx.clone(), w.c.anchor().unwrap());
    let acts: Vec<_> = honest[1..].iter().flat_map(|x| x.a.clone()).collect();
    let (again, _) = cells(&w.c.p, &mut tx, &anchor, &d.sh, d.public, 1, honest[1].lin, &acts, &mut |_, _| [7; 4]);
    let new = w.prove(&again).unwrap();
    let version = [proofs[0].clone(), new[0].clone(), new[1].clone()];
    println!("statement digests that differ: {:?}", (0..3).map(|i| version[i].active != proofs[i].active).collect::<Vec<_>>());
    println!("same identifier {}, same salt s {}, same links {:?}", tx.txid(w.c.branch()) == d.tx.txid(w.c.branch()), tx.s == d.tx.s,
             (0..2).map(|i| tx.links[i] == d.tx.links[i]).collect::<Vec<_>>());
    println!("control, old proofs with the new link: {:?}", w.mine(vec![], &[tx.clone()], &proofs));
    println!("new version mined: {:?}", w.mine(vec![], &[tx], &version));
}
