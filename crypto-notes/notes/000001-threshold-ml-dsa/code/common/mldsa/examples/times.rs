//! Nanoseconds for a signature under an expanded key, as a mean over 256 fixed messages, and for a permutation of 24
//! rounds. Each figure is the median of 15 repeats. The last line is a digest of all signatures.
//! prototypes/timed-changes runs this on builds with and without the clearing of secrets.
use harness::meter::thread_time;
use harness::{hex, seed};
use mldsa::{Set, SigningKey, Xof, keccak};
use std::hint::black_box;

fn median(name: &str, calls: u32, mut call: impl FnMut(u32)) {
    let mut once = || thread_time(|| (0..calls).for_each(&mut call)).1 * 1e9 / f64::from(calls);
    let mut all: Vec<f64> = (0..15).map(|_| once()).collect();
    all.sort_by(f64::total_cmp);
    println!("{name} {:.2}", all[7]);
}

fn main() {
    let mut digest = Xof::shake256();
    for (set, name) in [(Set::MlDsa44, "sign-44"), (Set::MlDsa65, "sign-65"), (Set::MlDsa87, "sign-87")] {
        let (mut pk, mut sk, mut sig) =
            (vec![0; set.pk_len()], vec![0; set.sk_len()], vec![0; set.sig_len()]);
        assert!(mldsa::keygen(set, &seed::fixed("mldsa/times", 0), &mut pk, &mut sk));
        let key = SigningKey::expand(set, &sk).unwrap();
        median(name, 256, |m| assert!(key.sign(b"", &m.to_le_bytes(), &[0; 32], &mut sig)));
        for m in 0..256u32 {
            assert!(key.sign(b"", &m.to_le_bytes(), &[0; 32], &mut sig));
            digest = digest.with(&sig);
        }
    }
    let mut state = [1; 25];
    median("permutation", 1 << 16, |_| keccak::keccak_p(black_box(&mut state), 24));
    println!("digest {}", hex(&digest.with(&state[0].to_le_bytes()).digest32()));
}
