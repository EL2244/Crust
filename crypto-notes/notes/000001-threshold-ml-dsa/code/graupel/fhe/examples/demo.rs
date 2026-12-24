//! Deals a table under keys drawn afresh, evaluates one block, opens its nonces and compares them with the
//! model.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Rng, Secrets, modulus, whole};
use graupel_fhe::opening::Ring;
use graupel_fhe::{ATTEMPTS, NONCE_SCALE, P4, POLYS};
use num_bigint::BigInt;
use std::time::Instant;

fn main() {
    let fresh = || u64::from_le_bytes(harness::seed::fresh::<8>());
    let (secrets, ring, mut r) = (Secrets::draw(fresh()), Ring::new(), Rng(fresh()));
    let start = Instant::now();
    let engine = secrets.evaluator(&mut r);
    println!("dealt and loaded a table in {:.1} s", start.elapsed().as_secs_f64());

    let (vectors, start) = (r.vectors(), Instant::now());
    let block = engine.evaluate(&vectors);
    println!("evaluated a block of {ATTEMPTS} attempts in {:.1} s", start.elapsed().as_secs_f64());

    let opened = whole(&engine.nonce_shares(&block, &ring.from_integers(&secrets.opening), true));
    // Distances on the circle are counted in units of 1 / (Q p^4).
    let circle = modulus() * P4;
    let distance = |x: &BigInt, value: i64| {
        let gap = ((x * P4 - modulus() * value) % &circle + &circle) % &circle;
        gap.clone().min(&circle - gap)
    };
    for (k, clear) in secrets.model().block(&vectors).iter().enumerate() {
        let scaled = |i: usize| clear.x[i] * NONCE_SCALE[(i >= 1_280) as usize] as i64;
        let square = |i: usize| distance(&opened[k * POLYS * 256 + i], scaled(i)).pow(2);
        let squares = (0..POLYS * 256).map(square).sum::<BigInt>();
        let bound = block.bounds()[k][3..].iter().map(|b| b * b).sum::<f64>().sqrt();
        let shift = 60 - bound.log2() as i32;
        let most = (&circle * (bound * 2f64.powi(shift)) as u64) >> shift;
        assert!(squares <= most.pow(2), "the nonce differs from the model's");
        let (tenths, bound) = (circle.pow(10).bits() - squares.pow(5).bits(), bound.log2());
        println!(
            "attempt {k}: the nonce opens to the model's, noise 2^-{}.{}, certified bound 2^{bound:.1}",
            tenths / 10,
            tenths % 10
        );
    }
}
