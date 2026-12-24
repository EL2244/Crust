//! Honest chains at the design's parameters.
use prime_ledger::coin::Scheme;
use prime_ledger::mempool::Mempool;
use prime_ledger::params::*;
use prime_ledger::proof::Ideal;
use prime_ledger::sim::*;
use prime_ledger::wallet::*;
use prime_ledger::wire::block_bytes;
use prime_ledger::word::*;

fn sim(prune: bool) -> Sim<Ideal> {
    Sim::new(params(vec![first_branch(int(7))]).unwrap(), Ideal::new(int(7)), prune)
}

/// Shields a coin and gives the notes.
fn fund(s: &mut Sim<Ideal>, p: &Party, values: &[u64]) -> Vec<Owned> {
    let (d, e) = (s.shield(p, values), s.epoch());
    s.send(&d).unwrap();
    d.laid.outputs().into_iter().map(|n| p.own(n, e)).collect()
}

#[test]
fn notes_of_every_age() {
    let (mut s, a, b) = (sim(true), Party::new(2), Party::new(3));
    s.skip_to(DEEP);
    let old = fund(&mut s, &a, &[100; 6]);
    let p = s.pay(&a, &old[..1], &[(&b, 98)], 2);
    s.send(&p).unwrap();
    s.skip_to(E + 5);
    let p = s.pay(&a, &old[1..2], &[(&b, 98)], 2);
    s.send(&p).unwrap();
    s.skip_to(2 * E + HOLD);
    let young = fund(&mut s, &a, &[100; 4]);
    s.skip_to(19 * E + HOLD);
    for spends in [vec![old[2]], vec![old[3], young[0]], vec![old[4], old[5], young[1], young[2], young[3]]] {
        let p = s.pay(&a, &spends, &[(&b, 50), (&a, 100 * spends.len() as u64 - 52)], 2);
        s.send(&p).unwrap();
    }
    assert!(s.audit().is_empty());
    assert_eq!(s.chain.history().sorts, (1..20).map(|e| e * E + HOLD).collect::<Vec<_>>());
}

#[test]
fn fifteen_actions_unshielding_and_fee_change() {
    let (mut s, a, b) = (sim(true), Party::new(2), Party::new(3));
    s.skip_to(DEEP);
    let notes = fund(&mut s, &a, &[10; 15]);
    let plan = s.plan(&a, &notes[..9], &[(&b, 1); 6], 30, s.clear(vec![], vec![b.output(54)]));
    let p = s.approve(&a, plan);
    let txs = s.ready(&p, &s.tip(), 12).unwrap();
    s.mine(txs).unwrap();
    let change = a.own(p.laid.plan.fee_note.change(12, 0, &p.laid.txid), 0);
    let q = s.pay(&a, &[change], &[(&b, 17)], 1);
    s.send(&q).unwrap();
    assert_eq!(s.chain.pool(), 60 + 6 + 17);
    assert!(s.audit().is_empty());
}

#[test]
fn merging_cutting_and_a_coinbase_that_carries_the_stamp() {
    let (mut s, a, b) = (sim(true), Party::new(2), Party::new(3));
    s.skip_to(DEEP + 1);
    let notes = fund(&mut s, &a, &[100; 4]);
    let early = s.tip();
    fund(&mut s, &b, &[5]);
    let late = s.tip();
    let mut stamps = vec![];
    for (i, n) in notes.iter().enumerate() {
        let p = s.pay(&a, &[*n], &[(&b, 98)], 2);
        stamps.push(s.prove(&p, if i % 2 == 0 { &early } else { &late }, 2).unwrap());
    }
    let all = s.merge(&late, &stamps).unwrap();
    let first = stamps[0].txs[0].0.clone();
    let one = all.cut(&s.chain.proofs, |t| *t == first).unwrap();
    let three = all.cut(&s.chain.proofs, |t| *t != first).unwrap();
    let mut two_stamps = s.clone();
    two_stamps.mine([s.wrapped(&one), s.wrapped(&three)].concat()).unwrap();

    let bodies: Vec<_> = all.txs.iter().map(|t| t.0.clone()).collect();
    let coinbase = s.chain.coinbase(s.miner.address.owner(), &bodies);
    let plan = s.plan(&b, &[], &[], 0, coinbase);
    let carrier = s.approve(&b, plan);
    let carrier = s.prove(&carrier, &late, 0).unwrap();
    let txs = s.wrapped(&s.merge(&late, &[carrier, all]).unwrap());
    let block = s.raw_block(&txs);
    s.offer(block).unwrap();
    assert!(s.audit().is_empty());
}

#[test]
fn wide_merge() {
    let (mut s, a) = (sim(true), Party::new(2));
    s.skip_to(DEEP + 1);
    fund(&mut s, &a, &[1]);
    let early = s.tip();
    let mut stamps = vec![];
    for _ in 0..40 {
        let p = s.pay(&a, &[], &[], 0);
        stamps.push(s.prove(&p, &early, 0).unwrap());
    }
    fund(&mut s, &a, &[1]);
    let all = Stamped::merge_wide(&s.chain.proofs, &s.tip(), &stamps).unwrap();
    s.mine(s.wrapped(&all)).unwrap();
}

#[test]
fn undoing_restores_the_state() {
    let (mut s, a, b) = (sim(true), Party::new(2), Party::new(3));
    s.skip_to(DEEP);
    let notes = fund(&mut s, &a, &[100; 3]);
    s.skip_to(2 * E - 30);
    let before = s.clone();
    let p = s.pay(&a, &notes[..1], &[(&b, 98)], 2);
    s.send(&p).unwrap();
    fund(&mut s, &b, &[1]);
    s.skip_to(2 * E + 20);
    let q = s.pay(&a, &notes[1..2], &[(&b, 98)], 2);
    s.send(&q).unwrap();
    s.skip_to(2 * E + 70);
    let blocks = s.blocks[2 * E as usize - 30..].to_vec();
    assert_eq!(s.clone().undo(DEEP + 1).unwrap_err().0, "U0.depth");
    s.undo(DEEP).unwrap();
    assert_eq!(
        (s.chain.tip(), s.chain.pool(), s.chain.coins(), s.chain.clock()),
        (before.chain.tip(), before.chain.pool(), before.chain.coins(), before.chain.clock())
    );
    assert_eq!(s.chain.history().size().0, before.chain.history().size().0);

    let mut again = s.clone();
    let sorts = again.chain.history().sorts.len();
    for block in blocks {
        again.offer((*block).clone()).unwrap();
    }
    assert_eq!(again.chain.history().sorts.len(), sorts, "the epoch tree is cached by the final anchor");

    let other = s.pay(&a, &notes[..1], &[(&a, 97)], 3);
    s.send(&other).unwrap();
    s.skip_to(2 * E + 20);
    s.send(&q).unwrap();
    assert_eq!(s.send(&p).unwrap_err(), UNPROVABLE);
    assert!(s.audit().is_empty());
}

#[test]
fn pruning_drops_an_epoch_at_depth_deep() {
    let (mut s, mut full, a) = (sim(true), sim(false), Party::new(2));
    full.chain.proofs = s.chain.proofs.clone();
    s.skip_to(DEEP);
    fund(&mut s, &a, &[1, 2]);
    s.skip_to(2 * E + DEEP - 1);
    assert_eq!(s.chain.history().size(), (5, 4));
    s.skip_to(2 * E + DEEP);
    assert_eq!(s.chain.history().size(), (0, 2));
    for block in &s.blocks {
        full.offer((**block).clone()).unwrap();
    }
    assert_eq!(full.chain.history().size(), (5, 4));
}

#[test]
fn headers_carry_the_anchor_of_the_hold() {
    let later =
        Branch { from: E, id: 2, hold: 25, schemes: vec![Scheme::SlhDsa128f, Scheme::MlDsa44], ..first_branch(int(7)) };
    let (mut s, a) =
        (Sim::new(params(vec![first_branch(int(7)), later]).unwrap(), Ideal::new(int(7)), true), Party::new(2));
    s.skip_to(E - 20);
    let entry = s.tip().anchor;
    fund(&mut s, &a, &[1]);
    let last = s.tip().anchor;
    s.skip_to(E + 30);
    let carried = |h: u32| s.archive.headers[h as usize].anchor;
    assert_eq!([carried(9), carried(10), carried(E - 11), carried(E - 10)], [ZERO, entry, entry, last]);
    assert_eq!(
        [carried(E + 4), carried(E + 5), carried(E + 24), carried(E + 25)],
        [entry, last, last, s.archive.entry(1)]
    );
    assert_eq!(s.chain.history().sorts, [E + 25]);
    s.skip_to(E + 200);
    s.undo(DEEP).unwrap();
    s.mine(vec![]).unwrap();
}

#[test]
fn a_joined_node_follows_the_chain() {
    let (mut s, a, b) = (sim(true), Party::new(2), Party::new(3));
    s.skip_to(DEEP);
    let notes = fund(&mut s, &a, &[100; 2]);
    s.skip_to(E + 50);
    let p = s.pay(&a, &notes[..1], &[(&b, 98)], 2);
    s.send(&p).unwrap();
    s.skip_to(2 * E + 50);
    let p = s.pay(&a, &notes[1..], &[(&b, 98)], 2);
    s.send(&p).unwrap();
    for at in [E + 51, 2 * E, 2 * E + 3, 2 * E + 30] {
        let r = s.replay(at).unwrap();
        let (params, proofs) = (s.chain.params.clone(), s.chain.proofs.clone());
        let join = prime_ledger::validator::Validator::join;
        let mut node = join(params, proofs, s.archive.checkpoint(at, HOLD), r).unwrap();
        for block in &s.blocks[at as usize..] {
            node.connect(block).unwrap();
        }
        assert_eq!((node.pool(), node.coins()), (s.chain.pool(), s.chain.coins()));
    }
}

#[test]
fn a_miner_merges_the_mempool_and_regains_it_after_a_fork() {
    let (mut s, a, b) = (sim(true), Party::new(2), Party::new(3));
    s.skip_to(DEEP);
    let notes = fund(&mut s, &a, &[100; 3]);
    let (mut pool, tip) = (Mempool::default(), s.tip());
    for (fee, note) in [2, 9, 5].into_iter().zip(notes) {
        let p = s.pay(&a, &[note], &[(&b, 100 - fee)], fee);
        let upload = s.prove(&p, &tip, fee).unwrap().transactions(&s.chain.proofs);
        pool.admit(&mut s.chain, &block_bytes(&upload)).unwrap();
    }
    assert_eq!(pool.ranked().iter().map(|u| u[0].tx.balance()).collect::<Vec<_>>(), [9, 5, 2]);
    let best: Vec<_> = pool.ranked()[..2].iter().map(|u| Stamped::read(&s.chain.proofs, u, 0).unwrap()).collect();
    s.mine(s.wrapped(&s.merge(&tip, &best).unwrap())).unwrap();
    assert_eq!(s.archive.blocks.last().unwrap().txs[0].tx.outputs[0].value, SUBSIDY + 14);
    pool.refresh(&mut s.chain);
    assert_eq!(pool.len(), 1);
    s.skip_to(s.height() + DEEP - 1);
    pool.refresh(&mut s.chain);
    s.undo(DEEP).unwrap();
    pool.refresh(&mut s.chain);
    assert_eq!(pool.len(), 3);
}

#[test]
fn many_old_notes_and_large_bundles() {
    let (mut s, a, b) = (sim(true), Party::new(2), Party::new(3));
    s.skip_to(DEEP);
    let old = fund(&mut s, &a, &[10; 200]);
    s.skip_to(E + HOLD);
    let new = fund(&mut s, &a, &[10; 600]);
    for spends in [old[..9].to_vec(), [&old[9..40], &new[..100]].concat(), new[100..].to_vec()] {
        let p = s.pay(&a, &spends, &[(&b, 10 * spends.len() as u64 - 1)], 1);
        s.send(&p).unwrap();
    }
    assert!(s.audit().is_empty());
}
