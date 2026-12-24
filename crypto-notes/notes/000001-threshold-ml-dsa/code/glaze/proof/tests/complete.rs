//! Honest proofs pass, in a shell below the top and in a part of the top interval.
#[allow(dead_code)]
mod common;
use common::World;
use glaze_proof::proof::any;
use glaze_proof::{Fail, Fp, Params, Statement, block_commit_with_cap, prove, prove_with_cap, verify};

#[test]
fn honest_proofs_verify() {
    let p = Params::level192();
    for seed in 0..3 {
        let w = World::new(p, seed);
        let st = w.statement();
        let proof = prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).expect("prove");
        assert_eq!(verify(&p, &st, &proof), Ok(()));
    }
}

#[test]
fn the_top_interval_verifies() {
    let p = Params::level192();
    let seed = (0..2000).find(|&s| World::new(p, s).shell >= 31).expect("a world in the top interval");
    let w = World::new(p, seed);
    let st = w.statement();
    let proof = prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).expect("prove");
    assert_eq!(verify(&p, &st, &proof), Ok(()));
}

#[test]
fn the_higher_level_verifies() {
    let p = Params::level228();
    let w = World::new(p, 9);
    let st = w.statement();
    let proof = prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).expect("prove");
    assert_eq!(verify(&p, &st, &proof), Ok(()));
}

#[test]
fn positions_are_distinct() {
    // Among 128 positions, 27 draws repeat one nearly always, and a tree is not opened twice at one place.
    let p = Params { log_n: 7, ..Params::level192() };
    for seed in 0..3 {
        let w = World::new(p, seed);
        let st = w.statement();
        let proof = any::prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).expect("prove");
        assert_eq!(any::verify(&p, &st, &proof), Ok(()));
    }
}

#[test]
fn a_kept_cap_gives_the_same_proof() {
    let p = Params::level192();
    let w = World::new(p, 4);
    let st = w.statement();
    let (digest, cap) = block_commit_with_cap(&p, &w.context, &w.block_seed, &w.pre.kappa).unwrap();
    assert_eq!(digest[..p.hash_bytes], w.block[..p.hash_bytes]);
    let full = prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).unwrap();
    let capped = prove_with_cap(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed, &cap).unwrap();
    assert_eq!(full, capped);
    assert_eq!(verify(&p, &st, &capped), Ok(()));
    // A cap of another block does not lead to this block's commitment.
    let (_, other) = block_commit_with_cap(&p, &w.context, &[9; 32], &w.pre.kappa).unwrap();
    assert!(prove_with_cap(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed, &other).is_err());
    assert!(prove_with_cap(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed, &cap[1..]).is_err());
}

#[test]
fn the_prover_refuses_a_false_link_leaf_or_block() {
    let p = Params::level192();
    let w = World::new(p, 5);
    let run = |st: Statement| prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).map(|_| ());
    assert_eq!(run(w.statement()), Ok(()));
    for j in 0..8 {
        let mut st = w.statement();
        if j < 4 {
            st.links[j] += Fp::ONE;
        } else {
            st.link_challenge[j - 4] += Fp::ONE;
        }
        assert_eq!(run(st), Err(Fail::Leaf), "{j}");
    }
    // Two equal faults do not cancel.
    let (mut st, mut opened) = (w.statement(), w.opened.clone());
    st.links[0] += Fp::ONE;
    st.links[1] += Fp::ONE;
    assert_eq!(run(st), Err(Fail::Leaf));
    opened[5] += Fp::ONE;
    let mut st = Statement { opened: &opened, ..w.statement() };
    st.links[2] += Fp::ONE;
    assert_eq!(run(st), Err(Fail::Leaf));
    opened[6] += Fp::ONE;
    assert_eq!(run(Statement { opened: &opened, ..w.statement() }), Err(Fail::Leaf));
    let mut block = w.block;
    (block[0], block[1]) = (block[0] ^ 1, block[1] ^ 1);
    assert_eq!(run(Statement { block: &block, ..w.statement() }), Err(Fail::Leaf));
}

#[test]
fn the_nonce_reads_the_whole_seed_under_a_label() {
    let p = Params::level192();
    let w = World::new(p, 6);
    let st = w.statement();
    let proof = |seed: &[u8; 32]| prove(&p, &st, &w.pre, w.radius, &w.block_seed, seed).unwrap();
    let mut other = w.seed;
    other[20] ^= 1;
    // The twin: one seed gives one proof.
    assert_eq!(proof(&w.seed), proof(&w.seed));
    // Seeds that share their first eight bytes give different proofs, so the nonce does not start at those bytes.
    assert_ne!(proof(&w.seed), proof(&other));
}

#[test]
fn the_logarithm_of_p_is_rounded_down() {
    let gap = (glaze_proof::field::P as f64).log2() - glaze_proof::params::LOG_P;
    assert!((0.0..1e-6).contains(&gap), "{gap}");
}

#[test]
fn normal_values_follow_their_formula() {
    let (mut words, mut r) = (common::Rng(1), common::Rng(1));
    for _ in 0..10_000 {
        let [u, v] = [words.next(), words.next()].map(|x| (x >> 11) as f64 / 2f64.powi(53));
        let want = (-2.0 * u.ln()).sqrt() * (core::f64::consts::TAU * v).cos();
        assert!((r.normal() as f64 / 2f64.powi(56) - want).abs() < 2f64.powi(-40));
    }
}
