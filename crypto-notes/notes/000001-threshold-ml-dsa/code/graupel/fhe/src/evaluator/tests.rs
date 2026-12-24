//! Vectors of the steps that follow a block, on uniform ciphertexts. The file vectors/README.md defines the
//! inputs.
use super::*;
use crate::table::small_row;
use crate::testing::Rng;
use crate::weights::{nonce_weights, roots};
use harness::Vectors;

fn bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|x| x.to_le_bytes()).collect()
}

#[test]
fn vectors_on_uniform_ciphertexts() {
    let mut out = Vectors::open("vectors/readouts.txt", "Steps on uniform ciphertexts, as README.md says.");
    let (mut engine, ring, row) =
        (Evaluator::without_rows(), opening::Ring::new(), small_row(RowKind::Zero, 0));
    let roots = roots();
    let weights = (0..ATTEMPTS * POLYS).flat_map(|at| nonce_weights(&roots, at / POLYS, at % POLYS));
    out.digest("weights", &Vec::from_iter(weights.flat_map(|x| x.to_le_bytes())));

    let mut r = Rng(21);
    let mut nonces = Vec::new();
    for kernel in engine.circuit.cx.kernels[..BOTTOM].iter().cycle().take(4 * BOTTOM) {
        let mut limb = Vec::from_iter((0..DEGREE).map(|_| r.below(kernel.p()) as u32));
        kernel.smul(&mut limb, kernel.r());
        nonces.extend(limb);
    }
    let mut r = Rng(22);
    let mut half = || ring.from_residues(&r.uniform(&row));
    let mut strands =
        |count| Vec::from_iter((0..count).map(|_| opening::Ciphertext { c0: half(), c1: half() }));
    let product = Arc::new(strands(STRIDE));
    let shared = Arc::new(Shared { one_hot: strands(STRIDE), exponentials: strands(1).remove(0) });
    engine.gamma = strands(STRIDE);
    let products = from_fn(|_| Some(product.clone()));
    let mut block = Block { products, shared, nonces, bounds: [[0.0; 3 + POLYS]; ATTEMPTS] };

    let share = ring.from_residues(&Rng(23).uniform(&row));
    for first in [false, true] {
        out.digest(&format!("read-out, first {first}"), &bytes(&engine.nonce_shares(&block, &share, first)));
    }
    let (c, e) = (from_fn(|i| i as i64 % 3 - 1), from_fn(|i| i as i64 % 25 - 12));
    let both =
        |ct: opening::Ciphertext| [ct.c0, ct.c1].map(|half| bytes(&ring.residues(&half, PART))).concat();
    for k in [0, 3, 6] {
        let attempt = block.take(k).unwrap();
        out.digest(&format!("statistic {k}"), &both(engine.statistic(&attempt, &c, &e)));
        out.digest(&format!("reject bit {k}"), &both(engine.reject_bit(&attempt, &from_fn(|i| i % 3 == 0))));
    }
    let mut words = Vec::new();
    engine.gamma_words(&mut |piece| words.extend(bytes(piece)));
    out.digest("words of gamma", &words);
    words.clear();
    engine.words(&block, true, &mut |piece| words.extend(bytes(piece)));
    out.digest("words of the nonce ciphertexts", &words);
    // Each attempt has strands of its own here, so that their order shows.
    block.products = from_fn(|_| Some(Arc::new(strands(STRIDE))));
    words.clear();
    engine.words(&block, false, &mut |piece| words.extend(bytes(piece)));
    out.digest("words of the other ciphertexts", &words);
    out.finish();
}
