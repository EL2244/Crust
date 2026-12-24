//! The block proof takes PK and AK, and refuses false lists and false proofs.
use ladder::{bench::cases, block_proof::*};
use prover::field::F;
use seal::sealer::{ready_with, Sealer};

fn run() {
    let (mut all, mut r) = (cases(), base::Rng::new(1));
    let mut pick = |n: &str| all.remove(all.iter().position(|x| x.name == n).unwrap());
    let (mut pk, mut ak) = (pick("PK"), pick("AK-S2"));
    let rules = rules(&mut pk, Some(&mut ak), 0, 1, 0.3);
    let mut given = [proofs(&pk, 3, &mut r), proofs(&ak, 2, &mut r)];
    let mut lists = [0, 1].map(|l| receive(&rules, l, &given[l]));
    let mut s = Sealer::new(&rules, 0);
    let proof = seal(&mut s, &lists);
    assert!(check(&rules, &proof, &lists));
    for l in 0..2 {
        lists[l][1].fact[0] ^= 1;
        assert!(!check(&rules, &proof, &lists));
        lists[l][1].fact[0] ^= 1;
    }
    // a zero digest, which marks an empty slot
    let kept = std::mem::take(&mut lists[1][1].fact);
    assert!(!check(&rules, &seal(&mut s, &lists), &lists));
    lists[1][1].fact = kept;
    // a false hint for the matrices of the Keccak block
    lists[0][0] = ready_with(&rules, 0, &given[0][0].0, &given[0][0].1, [F::ONE, F::ZERO, F::ZERO, F::ZERO]);
    assert!(!check(&rules, &seal(&mut s, &lists), &lists));
    // a wallet proof with one word changed, or for another digest
    for l in 0..2 {
        given[l][0].1[700] ^= 1;
        let bad = [0, 1].map(|l| receive(&rules, l, &given[l]));
        assert!(!bad[l][0].slot.ok && !check(&rules, &seal(&mut s, &bad), &bad));
        given[l][0].1[700] ^= 1;
        given[l][0].0[2] ^= 1;
        let bad = [0, 1].map(|l| receive(&rules, l, &given[l]));
        assert!(!check(&rules, &seal(&mut s, &bad), &bad));
        given[l][0].0[2] ^= 1;
    }
}

#[test]
fn seals_over_the_ladder() {
    std::thread::Builder::new().stack_size(1 << 28).spawn(run).unwrap().join().unwrap();
}

/// L3: two formats whose shapes have one number would share their keys under the common digest.
#[test]
#[should_panic(expected = "rule L3")]
fn set_up_refuses_equal_keys() {
    let (mut a, mut b) = (cases().remove(1), cases().remove(1));
    rules(&mut a, Some(&mut b), 0, 1, 0.3);
}
