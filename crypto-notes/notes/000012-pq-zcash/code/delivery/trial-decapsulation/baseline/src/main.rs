//! Times standard ML-KEM-1024 decapsulation of each ciphertext under each of M keys, one call at a time and one key after another:
//! AWS-LC, and the library of note 000003 with encoded and with precomputed keys.
//! Usage: baseline M N, for M keys and N ciphertexts. Times are microseconds per ciphertext, over all M keys.
use aws_lc_sys as aws;
use fastpq::{mlkem1024 as kem, Cpu};
use std::time::Instant;

const RUNS: usize = 51;

fn bytes<const N: usize>(state: &mut u64) -> [u8; N] {
    let mut out = [0; N];
    for b in &mut out {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *b = (state.wrapping_mul(0x2545F4914F6CDD1D) >> 56) as u8;
    }
    out
}

/// Runs `trial(key, ciphertext)` on all pairs RUNS times. Prints the least and the median time, and returns a digest of the keys.
fn time(name: &str, m: usize, cts: &[[u8; kem::CT]], mut trial: impl FnMut(usize, &[u8; kem::CT]) -> [u8; 32]) -> u64 {
    let (mut times, mut digest) = (vec![], 0u64);
    for _ in 0..RUNS {
        digest = 0;
        let start = Instant::now();
        for i in 0..m {
            for ct in cts {
                let k = trial(i, ct);
                digest = digest.rotate_left(5) ^ u64::from_le_bytes(k[..8].try_into().unwrap());
            }
        }
        times.push(start.elapsed().as_secs_f64() * 1e6 / cts.len() as f64);
    }
    times.sort_by(f64::total_cmp);
    println!("{name:44} keys {m}: us a ciphertext min {:.2} median {:.2}", times[0], times[RUNS / 2]);
    digest
}

/// The targets of note 000003's library that this processor runs, numbered as in its include/fastpq.h.
#[cfg(target_arch = "x86_64")]
fn targets() -> Vec<(&'static str, u32)> {
    let mut targets = vec![("AVX2", 1)];
    if is_x86_feature_detected!("avx512vl") {
        targets.push(("AVX-512 on 256-bit registers", 2));
    }
    if is_x86_feature_detected!("avx512vbmi2") && is_x86_feature_detected!("avx512vnni") {
        targets.push(("AVX-512", 3));
    }
    targets
}

#[cfg(target_arch = "aarch64")]
fn targets() -> Vec<(&'static str, u32)> {
    vec![("NEON", 4)]
}

fn main() {
    let arg = |i: usize| std::env::args().nth(i).unwrap().parse::<usize>().unwrap();
    let (m, n, mut state, best) = (arg(1), arg(2), 88172645463325252u64, Cpu::detect());
    let mut keys = vec![([0; kem::EK], [0; kem::DK]); m + 1];
    for (ek, dk) in &mut keys {
        kem::keygen(best, ek, dk, &bytes(&mut state));
    }
    // One ciphertext in 16 is for one of the M keys, and the others are for a stranger's key.
    let mut cts = vec![[0; kem::CT]; n];
    for (j, ct) in cts.iter_mut().enumerate() {
        let to = if j % 16 == 0 { j / 16 % m } else { m };
        kem::encaps(best, ct, &mut [0; 32], &keys[to].0, &bytes(&mut state)).unwrap();
    }
    let mut digests = vec![];

    let contexts: Vec<_> = keys[..m]
        .iter()
        .map(|(_, dk)| unsafe {
            let key = aws::EVP_PKEY_kem_new_raw_secret_key(aws::NID_MLKEM1024, dk.as_ptr(), dk.len());
            aws::EVP_PKEY_CTX_new(key, std::ptr::null_mut())
        })
        .collect();
    digests.push(time("AWS-LC", m, &cts, |i, ct| {
        let (mut k, mut len) = ([0; 32], 32);
        assert_eq!(unsafe { aws::EVP_PKEY_decapsulate(contexts[i], k.as_mut_ptr(), &mut len, ct.as_ptr(), ct.len()) }, 1);
        k
    }));

    for (name, target) in targets() {
        let cpu = unsafe { Cpu::named(target) };
        digests.push(time(&format!("note 000003, {name}"), m, &cts, |i, ct| {
            let mut k = [0; 32];
            kem::decaps(cpu, &mut k, ct, &keys[i].1).unwrap();
            k
        }));
        let mut prepared: Vec<_> = (0..m).map(|_| kem::PreparedDk::new()).collect();
        for (p, (_, dk)) in prepared.iter_mut().zip(&keys) {
            p.prepare(cpu, dk).unwrap();
        }
        digests.push(time("  with precomputed keys", m, &cts, |i, ct| {
            let mut k = [0; 32];
            prepared[i].decaps(&mut k, ct).unwrap();
            k
        }));
    }
    assert!(digests.iter().all(|d| *d == digests[0]), "the libraries disagree");
}
