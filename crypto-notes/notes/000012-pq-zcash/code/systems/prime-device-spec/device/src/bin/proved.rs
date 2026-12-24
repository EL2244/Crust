//! A shielding and a payment that the device approves, proved by the circuits, mined and found by the scan.
//! With the argument `real` the proofs are recursive proofs, and otherwise the circuits' relations are only run.
use prime_device::host::*;
use prime_device::net::{Act, Mined};
use prime_device::scan::Reader;
use prime_device::scheme::HashSigner;
use prime_device::world::*;
use prime_ledger::coin::output_id;
use prime_ledger::params::{epoch, HOLD};
use prime_ledger::proof::{Ideal, ProofCheck, Prover, Recursive};
use prime_ledger::sim::{first_branch, params, Sim};
use prime_ledger::tx::Tx;
use prime_ledger::wallet as ledger;
use prime_ledger::word::{int, Word};
use prime_signer::Signature;

/// Proves a signed plan at the anchor of rule 12, and mines it.
fn mine<R: Prover + ProofCheck + Clone>(sim: &mut Sim<R>, plan: &Plan) -> Mined {
    let (w, effects) = (plan.witness.as_ref().unwrap(), &plan.tx.body().unwrap().effects);
    let group = &w.groups[0];
    let action = |(act, beta): (&Act, Word)| match *act {
        Act::Spend { note, nk, theta, .. } => {
            ledger::Action::Spend { owned: ledger::Owned { note, beta, nk, epoch: 0 }, theta }
        }
        Act::Output { note, theta, .. } => ledger::Action::Output { note, theta, beta },
    };
    let laid = ledger::Plan {
        account: ledger::Account::new(group.leaves[0].0, group.leaves[0].1, group.hv),
        actions: w.acts.iter().zip(group.links.iter().map(|l| l.beta)).map(action).collect(),
        fee_note: w.fee_note,
        fee_beta: group.links.last().unwrap().beta,
        vbal: effects.vbal,
        memo: effects.memo.clone(),
        clear: Tx { bundle: None, ..plan.tx.clone() },
        descending: false,
    }
    .lay();
    let signature = Signature::from_bytes(&HashSigner::full().params, &group.signatures[0].1).unwrap().to_words();
    let below = sim.height() - HOLD;
    let target = sim.archive.target(epoch(below - 1), below);
    let stamped = laid.prove(&sim.chain.proofs, &sim.archive, &target, w.fee_note.feemax, &signature).unwrap();
    let txs = sim.wrapped(&stamped);
    println!("mined with a block proof of {} bytes: {:?}", txs[0].stamp().unwrap().proof.len(), sim.mine(txs.clone()));
    sim.skip_to(sim.height() + HOLD);
    Mined { tx: txs[0].clone(), txid: laid.txid, anchor_epoch: target.epoch }
}

fn run<R: Prover + ProofCheck + Clone>(key: Word, prover: R) {
    let fw = standard();
    let (alice, bob) = (Person::new(&fw, 1, CHECKED), Person::new(&fw, 2, CHECKED));
    let (a, b, branch) = (alice.export().unwrap(), bob.export().unwrap(), &fw.branches[0]);
    let mut sim = Sim::new(params(vec![first_branch(key)]).unwrap(), prover, true);
    let coinbase = sim.chain.coinbase(a.account.owner(a.policy.as_ref().unwrap(), &int(0)), &[]);
    let block = sim.raw_block(&[coinbase.clone()]);
    sim.offer(block).unwrap();
    sim.skip_to(110);
    let mut approve = |order: Order, z| {
        let mut plan = Draft::checked(NETWORK, branch, &a, &order, (sim.height() - 1, 10), z).unwrap().seal();
        print!("{}", alice.sign(&mut plan).unwrap().text());
        mine(&mut sim, &plan)
    };
    let coin = CoinIn::own(&a, 0, output_id(&coinbase.txid(), 0), coinbase.outputs[0].value, int(0));
    let shielded = approve(Order { coins: vec![coin], ..Default::default() }, [1; 16]);
    let note = Reader::new(a.account, &[branch.memo]).scan(&shielded, &branch.memo).change.unwrap();
    println!("Alice finds {}\n", note.note.v);
    let pays =
        vec![Pay { address: b.account.address(branch.memo.keys, &[7; 16]), v: 800_000, text: b"rent\nJune".into() }];
    print!("{}", bob.address(false, &[7; 16]).unwrap().text());
    let paid = approve(Order { spends: vec![note], pays, ..Default::default() }, [2; 16]);
    let change = Reader::new(a.account, &[branch.memo]).scan(&paid, &branch.memo).change.unwrap();
    let (got, text) = &Reader::new(b.account, &[branch.memo]).scan(&paid, &branch.memo).incoming[0];
    println!("Alice finds {}, and Bob finds {} with the text {}", change.note.v, got.note.v, text.escape_ascii());
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("real") {
        let prover = Recursive::new(prime_rows::circuits::registry());
        run(prover.key(), prover)
    } else {
        run(int(7), Ideal::new(int(7)))
    }
}
