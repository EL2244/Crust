//! One timed run: the prover on all cores, the verifier on one. Bytes go to standard output, times to standard error.
//! With ROUNDS set, it also lists every round's message bits, bits ground and seed, and the Keccak calls, which agree.py
//! compares with the certificate, and the peak memory in kB.
use crate::{
    tower::Report,
    transcript::{GROUND, PATH_BITS, SEARCHED},
};
use std::{sync::atomic::Ordering::Relaxed, time::Instant};

/// processor time of all threads, in seconds
pub fn core_seconds() -> f64 {
    extern "C" {
        fn clock_gettime(id: i32, t: *mut [i64; 2]) -> i32;
    }
    let mut t = [0; 2];
    unsafe { clock_gettime(2, &mut t) };
    t[0] as f64 + t[1] as f64 * 1e-9
}
/// returns the proof's length
pub fn run(name: &str, prove: impl FnOnce() -> (Vec<u8>, Report), verify: impl Fn(&[u8]) -> bool + Sync) -> usize {
    let (c0, t0) = (core_seconds(), Instant::now());
    GROUND.store(0, Relaxed);
    let (proof, rep) = prove();
    let (core, wall) = (core_seconds() - c0, t0.elapsed().as_secs_f64());
    let one = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
    let mut times = vec![];
    let mut ok = true;
    for _ in 0..3 {
        SEARCHED.store(0, Relaxed);
        let t = Instant::now();
        ok &= one.install(|| verify(&proof));
        times.push(t.elapsed().as_secs_f64());
    }
    times.sort_by(f64::total_cmp);
    if std::env::var("ROUNDS").is_ok() {
        let status = std::fs::read_to_string("/proc/self/status").unwrap();
        let peak = status.lines().find_map(|l| l.strip_prefix("VmHWM:")?.split_whitespace().next()).unwrap();
        println!("rounds ({:?}, {:?}, {peak})", rep.rounds, rep.calls);
    }
    let bytes: Vec<usize> = rep.bits.iter().map(|b| b.div_ceil(8)).collect();
    println!(
        "{name}: {} bytes, layers {bytes:?}, nonces {} bytes, paths {} bytes, Keccak calls {:?}, {}",
        proof.len(),
        rep.nonce_bits.div_ceil(8),
        PATH_BITS.load(Relaxed).div_ceil(8),
        rep.calls,
        if ok { "accepted" } else { "refused" }
    );
    eprintln!(
        "{name}: prover {core:.1} core-s, {wall:.1} s (layers {:.1?}), nonces 2^{:.1}; verifier {:.3} s, search 2^{:.1}",
        rep.seconds,
        (GROUND.load(Relaxed) as f64).log2(),
        times[1],
        (SEARCHED.load(Relaxed) as f64).log2()
    );
    assert!(ok);
    proof.len()
}
