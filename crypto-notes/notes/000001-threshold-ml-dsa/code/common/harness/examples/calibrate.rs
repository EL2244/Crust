//! Times a fixed piece of work, once for each core and spread over the meter's threads, to show how steady a
//! machine is.
//!
//! It prints the median and the extremes, in milliseconds of processor time, over 20 repeats.
use harness::{Meter, Phase, vectors};

fn main() {
    let n = std::thread::available_parallelism().map_or(1, usize::from);
    let ids: Vec<usize> = (0..n).collect();
    let mut buffers = vec![vec![0u8; 1 << 20]; n];
    let mut samples = Vec::new();
    for _ in 0..20 {
        let mut meter = Meter::new(n);
        meter.local(&ids, &mut buffers, |_, buffer| {
            for _ in 0..8 {
                let digest = vectors::digest(buffer);
                buffer[..32].copy_from_slice(&digest);
            }
        });
        samples.extend(meter.of(Phase::Keygen).cpu.iter().map(|seconds| seconds * 1e3));
    }
    samples.sort_by(f64::total_cmp);
    let at = |fraction: f64| samples[(fraction * (samples.len() - 1) as f64) as usize];
    println!("least {:.2} median {:.2} p90 {:.2} most {:.2}", at(0.0), at(0.5), at(0.9), at(1.0));
}
