use prime_builder::chain::{Item, PROOF_BYTES};
use prime_builder::prover::{Mode, Prover};
use prime_builder::toy::World;

fn on_a_large_stack(f: fn()) {
    std::thread::Builder::new().stack_size(256 << 20).spawn(f).unwrap().join().unwrap()
}

#[test]
fn each_forgery_is_refused_at_one_place() {
    on_a_large_stack(|| prime_builder::forged::run(&mut World::new(Mode::Relations, false)));
}

/// C5 on real proofs: only the block proof of this very Stamp passes.
#[test]
fn the_validator_reads_the_proof() {
    on_a_large_stack(|| {
        let mut w = World::new(Mode::Proofs, false);
        let plan = w.plan(&[], &[5], 0);
        let (bun, list) = w.outputs(&plan);
        let stamp = w.approve(&plan, &bun, &list);
        let block = w.prover.wrap(&stamp);
        let verdict = |proof| w.chain.clone().block(&w.prover, &[Item::Tx(plan.stamped(Prover::with_proof(&block, proof), &[]))]);
        assert_eq!(verdict(block.proof.clone()), Ok(()));
        assert_eq!(verdict(stamp.proof.clone()), Err("C5"));
        assert_eq!(verdict(None), Err("C5"));
        let good = block.proof.clone().unwrap();
        assert_eq!(prime_rows::registry::encode(&good).len(), PROOF_BYTES);
        for i in (0..good.acc.len() + good.proof.len()).step_by(211) {
            let mut p = good.clone();
            *p.acc.iter_mut().chain(&mut p.proof).nth(i).unwrap() ^= 1;
            assert_eq!(verdict(Some(p)), Err("C5"));
        }
        let mut tx = plan.stamped(block.clone(), &[]);
        tx.body.as_mut().unwrap().memo = vec![1];
        assert_eq!(w.chain.clone().block(&w.prover, &[Item::Tx(tx)]), Err("C5"));
    });
}
