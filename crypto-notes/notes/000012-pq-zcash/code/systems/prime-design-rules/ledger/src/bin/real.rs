//! A chain with real proofs: shielding, payments from new and old notes, a merge, and refusals. Times go to stderr.
use prime_ledger::mempool::Mempool;
use prime_ledger::params::*;
use prime_ledger::proof::Recursive;
use prime_ledger::sim::*;
use prime_ledger::wire::block_bytes;
use std::time::Instant;

fn timed<T>(what: &str, f: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let r = f();
    eprintln!("{what}: {:.3} s", start.elapsed().as_secs_f64());
    r
}

fn main() {
    std::thread::Builder::new().stack_size(256 << 20).spawn(run).unwrap().join().unwrap();
}

fn run() {
    let prover = timed("laying out the circuits", || Recursive::new(prime_rows::circuits::registry()));
    let mut s = Sim::new(params(vec![first_branch(prover.key())]).unwrap(), prover, true);
    let (alice, bob) = (Party::new(2), Party::new(3));
    s.skip_to(DEEP);
    let funding = s.shield(&alice, &[60, 50, 40, 30]);
    s.send(&funding).unwrap();
    let notes: Vec<_> = funding.laid.outputs().into_iter().map(|n| alice.own(n, 0)).collect();
    let note = |v: u64| *notes.iter().find(|n| n.note.v == v).unwrap();
    println!("block {}: a coin shielded into four notes", s.height() - 1);

    let p = s.pay(&alice, &[note(60), note(50)], &[(&bob, 80), (&alice, 28)], 2);
    let tip = s.tip();
    let stamp = timed("proving the reference payment", || s.prove(&p, &tip, 2).unwrap());
    let upload = stamp.transactions(&s.chain.proofs);
    let mut pool = Mempool::default();
    timed("admitting it to the mempool", || pool.admit(&mut s.chain, &block_bytes(&upload)).unwrap());
    let txs = timed("wrapping it", || s.wrapped(&stamp));
    let lengths = [&txs, &upload].map(|t| t[0].stamp().unwrap().proof.len());
    println!("block proof {} bytes, mergeable proof {} bytes", lengths[0], lengths[1]);
    println!("mergeable proof in a block: refused by {}", s.clone().mine(upload).unwrap_err());
    let mut altered = txs.clone();
    altered[0].bundle.as_mut().unwrap().body.fee = 1;
    println!("another fee under the same proof: refused by {}", s.clone().mine(altered).unwrap_err());
    let block = s.block(txs.clone());
    timed("connecting its block", || s.offer(block).unwrap());
    println!("block {}: 60 + 50 pay 80 and 28, fee 2", s.height() - 1);
    println!("the same again: refused by {}", s.clone().mine(txs).unwrap_err());

    s.skip_to(2 * E + HOLD);
    let (q, r) = (s.pay(&alice, &[note(40)], &[(&bob, 39)], 1), s.pay(&alice, &[note(30)], &[(&bob, 29)], 1));
    let tip = s.tip();
    let stamps = [s.prove(&q, &tip, 1).unwrap(), s.prove(&r, &tip, 1).unwrap()];
    let both = timed("merging two stamps", || s.merge(&tip, &stamps).unwrap());
    s.mine(s.wrapped(&both)).unwrap();
    println!("block {}: two notes of epoch 0 spent under one stamp", s.height() - 1);
    println!("the first payment proved again: {}", s.send(&p).unwrap_err());
    println!("the shielding proved again: refused by {}", s.send(&funding).unwrap_err());

    let bought = bob.own(*p.laid.outputs().iter().find(|n| n.v == 80).unwrap(), 0);
    s.skip_to(20 * E + HOLD);
    let plan = s.plan(&bob, &[bought], &[], 1, s.clear(vec![], vec![bob.output(79)]));
    let cash = s.approve(&bob, plan);
    timed("proving, wrapping and mining a spend of a note 20 epochs old", || s.send(&cash).unwrap());
    println!("block {}: a note of epoch 0 unshielded", s.height() - 1);
    println!("pool {}, broken properties {:?}", s.chain.pool(), s.audit());
}
