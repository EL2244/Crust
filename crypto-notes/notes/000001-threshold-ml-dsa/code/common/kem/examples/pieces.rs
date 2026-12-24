//! The time of 8,192 encapsulations to one ML-KEM-1024 key, which the maker and each verifier of a sealed pad run for
//! one pair (proofs/enrolled-pads-commitments.md, section 2), and its multiples if all pairs are sealed. The first line
//! is this crate on seeded coins, as the form needs. Each call also reads the key and wipes 96 KiB of stack. The second
//! line stands in for vectorized code: aws-lc-rs draws its own coins, so it shows a speed and cannot run the form.
//! Both expand the matrix at each call. Seed trees, streams and hashes of the pieces are not counted.
use aws_lc_rs::kem as aws;
use harness::seed::fixed;
use kem::Set::MlKem1024 as SET;
use std::hint::black_box;
use std::time::Instant;

const PIECES: u64 = 8192;
const RUNS: usize = 7;

/// Seconds of each run, in rising order.
fn timed(mut one: impl FnMut(usize)) -> Vec<f64> {
    let mut runs: Vec<f64> = (0..RUNS)
        .map(|_| {
            let start = Instant::now();
            (0..PIECES as usize).for_each(&mut one);
            start.elapsed().as_secs_f64()
        })
        .collect();
    runs.sort_by(f64::total_cmp);
    runs
}

fn main() {
    let seed = fixed("key", 0);
    let ek = kem::public_key(SET, &seed);
    let coins: Vec<[u8; 32]> = (0..PIECES).map(|i| fixed("coins", i)).collect();
    let theirs = aws::EncapsulationKey::new(&aws::ML_KEM_1024, &ek).expect("a key");
    let (ciphertext, secret) = kem::encapsulate(SET, &ek, &coins[0]).expect("a key");
    assert_eq!(kem::decapsulate(SET, &seed, &ciphertext), Some(secret));
    let (ciphertext, secret) = theirs.encapsulate().expect("a key");
    assert_eq!(
        &kem::decapsulate(SET, &seed, ciphertext.as_ref()).expect("a ciphertext")[..],
        secret.as_ref()
    );
    let ours = timed(|i| drop(black_box(kem::encapsulate(SET, black_box(&ek), &coins[i]))));
    let other = timed(|_| drop(black_box(theirs.encapsulate())));
    println!(
        "library | seconds for {PIECES} calls, median of {RUNS} runs (least, most) | microseconds a call \
         | minutes for T deals of N pairs, and for N deals, at 17 of 25; at 67 of 100"
    );
    for (name, runs) in [("this crate", ours), ("aws-lc-rs, on its own coins", other)] {
        let pair = runs[RUNS / 2];
        let minutes = |deals: u32, pairs: u32| f64::from(deals * pairs) * pair / 60.0;
        println!(
            "{name} | {pair:.3} ({:.3}, {:.3}) | {:.1} | {:.1}, {:.1}; {:.0}, {:.0}",
            runs[0],
            runs[RUNS - 1],
            1e6 * pair / PIECES as f64,
            minutes(17, 25),
            minutes(25, 25),
            minutes(67, 100),
            minutes(100, 100)
        );
    }
}
