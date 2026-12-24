//! Malformed proofs and public inputs are refused without a panic.
#[allow(dead_code)]
mod common;
use common::{Rng, World};
use glaze_proof::field::{BITS, P};
use glaze_proof::pack::{Reader, Writer};
use glaze_proof::proof::{Setup, any};
use glaze_proof::{Fail, Fp, Params, Refusal, Statement, leaf, prove, prove_with_cap, verify};
use glaze_proof::{block_commit, block_commit_with_cap};

#[test]
fn malformed_proofs_are_refused() {
    let p = Params::level192();
    let world = World::new(p, 21);
    let st = world.statement();
    let proof = prove(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed).unwrap();
    assert_eq!(verify(&p, &st, &proof), Ok(()));
    for cut in [0, 1, 47, 48, 1000, proof.len() / 2, proof.len() - 1] {
        assert!(verify(&p, &st, &proof[..cut]).is_err(), "cut at {cut}");
    }
    let mut longer = proof.clone();
    longer.push(0);
    assert_eq!(verify(&p, &st, &longer), Err(Refusal::Malformed));
    let mut r = Rng(5);
    for _ in 0..60 {
        let mut bad = proof.clone();
        let i = r.below(bad.len() as u64) as usize;
        bad[i] ^= 1 << r.below(8);
        assert!(verify(&p, &st, &bad).is_err(), "flip at byte {i}");
    }
    let junk: Vec<u8> = (0..proof.len()).map(|_| r.next() as u8).collect();
    assert!(verify(&p, &st, &junk).is_err());
}

#[test]
fn an_element_has_one_encoding_and_spare_bits_are_zero() {
    // At 228 bits a proof has an odd count of elements, so its last byte has four spare bits.
    let p = Params::level228();
    let world = World::new(p, 23);
    let st = world.statement();
    let proof = prove(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed).unwrap();
    assert_eq!(verify(&p, &st, &proof), Ok(()));
    let mut spare = proof.clone();
    *spare.last_mut().unwrap() |= 0x80;
    assert!(spare != proof);
    assert_eq!(verify(&p, &st, &spare), Err(Refusal::Malformed));
    // An element x of the degree test with x + P below 2^44, written again as x (the twin) and as x + P.
    let mut r = Reader::new(&proof);
    let root = r.bytes(p.hash_bytes);
    let test = r.fps(Setup::new(&p).shape.test_len());
    let small = test.iter().position(|x| x.to_u64() + P < 1 << BITS).unwrap();
    for (lift, verdict) in [(0, Ok(())), (P, Err(Refusal::Malformed))] {
        let mut w = Writer::new();
        w.bytes(&root);
        for (i, x) in test.iter().enumerate() {
            w.bits(x.to_u64() + if i == small { lift } else { 0 }, BITS);
        }
        let mut again = w.finish();
        again.extend_from_slice(&proof[again.len()..]);
        assert_eq!(verify(&p, &st, &again), verdict);
    }
}

#[test]
fn malformed_statements_are_refused() {
    let p = Params::level192();
    let w = World::new(p, 22);
    let st = w.statement();
    let proof = prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).unwrap();
    assert_eq!(verify(&p, &st, &proof), Ok(()));
    let (mut high, mut low) = (w.challenge, w.challenge);
    (high[0], low[255]) = (2, -2);
    // Each value lies one past its range, and its twin at the end of the range is refused only as another statement.
    let pairs = [
        (Statement { shifts: [32, 0], ..st }, Statement { shifts: [31, 0], ..st }),
        (Statement { shifts: [0, 32], ..st }, Statement { shifts: [0, 31], ..st }),
        (Statement { b_scaled: 1 << 16, ..st }, Statement { b_scaled: (1 << 16) - 1, ..st }),
        (Statement { multiplier: 1 << 20, ..st }, Statement { multiplier: (1 << 20) - 1, ..st }),
        (Statement { challenge: &high, ..st }, Statement { challenge: &[1; 256], ..st }),
        (Statement { challenge: &low, ..st }, Statement { challenge: &[-1; 256], ..st }),
        (Statement { rotation: &w.rotation[1..], ..st }, Statement { attempt: 6, ..st }),
        (Statement { opened: &w.opened[1..], ..st }, Statement { party: b"party 4", ..st }),
    ];
    for (i, (outside, inside)) in pairs.iter().enumerate() {
        assert_eq!(verify(&p, outside, &proof), Err(Refusal::Malformed), "case {i}");
        let made = prove(&p, outside, &w.pre, w.radius, &w.block_seed, &w.seed);
        assert_eq!(made, Err(Fail::Malformed), "case {i}");
        assert_eq!(verify(&p, inside, &proof), Err(Refusal::Grind), "twin {i}");
    }
}

#[test]
fn a_prover_refuses_a_leaf_or_a_block_that_is_not_its_own() {
    let p = Params::level192();
    let w = World::new(p, 24);
    let st = w.statement();
    let made = |st: &Statement| prove(&p, st, &w.pre, w.radius, &w.block_seed, &w.seed).map(|_| ());
    let (mut opened, mut block) = (w.opened.clone(), w.block);
    *opened.last_mut().unwrap() += Fp::ONE;
    block[p.hash_bytes - 1] ^= 1;
    assert_eq!(made(&Statement { opened: &opened, ..st }), Err(Fail::Leaf));
    assert_eq!(made(&Statement { block: &block, ..st }), Err(Fail::Leaf));
    assert_eq!(made(&st), Ok(()));
}

/// Each number of both sets counts: a true proof at other numbers is refused, and these calls do not panic on them.
#[test]
fn other_parameters_are_refused() {
    let changes: [fn(&mut Params); 13] = [
        |p| p.lambda += 1,
        |p| p.hash_bytes = 65,
        |p| p.salt_bytes -= 1,
        |p| p.s = 15,
        |p| p.lp -= 1,
        |p| p.rho = 0,
        |p| p.mu = 0,
        |p| p.beta = 0,
        |p| p.log_n = 64,
        |p| p.queries = 1,
        |p| p.eta -= 1,
        |p| p.grind = 0,
        |p| p.kappa_digits += 1,
    ];
    for p in [Params::level192(), Params::level228()] {
        let w = World::new(p, 23);
        let (st, context, seed) = (w.statement(), &w.context, &w.block_seed);
        let cap = block_commit_with_cap(&p, context, seed, &w.pre.kappa).unwrap().1;
        for change in changes {
            let mut other = p;
            change(&mut other);
            assert!(!other.known());
            let made = [
                block_commit(&other, context, seed, &w.pre.kappa).map(drop),
                block_commit_with_cap(&other, context, seed, &w.pre.kappa).map(drop),
                leaf(&other, context, seed, &w.pre).map(drop),
                prove(&other, &st, &w.pre, w.radius, seed, &w.seed).map(drop),
                prove_with_cap(&other, &st, &w.pre, w.radius, seed, &w.seed, &cap).map(drop),
            ];
            assert_eq!(made, [Err(Fail::Malformed); 5], "{other:?}");
            assert_eq!(verify(&other, &st, &[]), Err(Refusal::Malformed), "{other:?}");
        }
        let weak = Params { queries: 1, grind: 0, ..p };
        let w = World::new(weak, 23);
        let proof = any::prove(&weak, &w.statement(), &w.pre, w.radius, &w.block_seed, &w.seed).unwrap();
        assert_eq!(any::verify(&weak, &w.statement(), &proof), Ok(()), "the twin passes");
        assert_eq!(verify(&weak, &w.statement(), &proof), Err(Refusal::Malformed));
    }
}

#[test]
fn a_shape_whose_degree_bound_fails_is_refused() {
    // Rows of 15 entries leave a free place in their column of 16.
    let shape = |s| std::panic::catch_unwind(|| Setup::new(&Params { s, ..Params::level192() }).shape.nc);
    assert!(shape(15).is_err() && shape(16).is_ok());
}
