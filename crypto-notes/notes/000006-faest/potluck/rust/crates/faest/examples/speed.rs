//! Prints the time that one signer takes to sign and to verify a short message.
//!
//! The variants take turns, so that a change in the machine's speed affects them all alike.

use faest::{Params, Scheme, SecretKey, Variant};
use std::time::Instant;

#[global_allocator]
static ALLOCATOR: tf_core::alloc::WipingAllocator = tf_core::alloc::WipingAllocator;

#[derive(Default)]
struct Samples {
    signing: Vec<f64>,
    verifying: Vec<f64>,
    bytes: usize,
}

fn summary(mut times: Vec<f64>) -> String {
    times.sort_by(f64::total_cmp);
    let [low, median, high] = [1, 2, 3].map(|quarter| times[quarter * times.len() / 4]);
    format!("{median:.3} ({low:.3}-{high:.3}) | {:.3}", times.iter().sum::<f64>() / times.len() as f64)
}

fn main() {
    println!("One signer, in milliseconds: median (quartiles) and mean.\n");
    println!("| set | variant | runs | mean bytes | sign | mean | verify | mean |");
    println!("| --- | --- | --- | --- | --- | --- | --- | --- |");
    for params in Params::ALL {
        let runs = if params.name().ends_with('f') { 1000 } else { 200 };
        let mut signers = Variant::ALL
            .map(|variant| (SecretKey::generate(Scheme { params: *params, variant }), Samples::default()));
        for _ in 0..runs {
            for (key, samples) in &mut signers {
                let start = Instant::now();
                let signature = key.sign(&[0; 32]);
                samples.signing.push(start.elapsed().as_secs_f64() * 1e3);
                let start = Instant::now();
                assert!(key.public_key().verify(&[0; 32], &signature));
                samples.verifying.push(start.elapsed().as_secs_f64() * 1e3);
                samples.bytes += signature.len();
            }
        }
        for (key, Samples { signing, verifying, bytes }) in signers {
            let (set, variant) = (params.name(), key.public_key().scheme.variant.name());
            let [sign, verify] = [signing, verifying].map(summary);
            println!("| {set} | {variant} | {runs} | {} | {sign} | {verify} |", bytes / runs);
        }
    }
}
