//! Times the kernels and two libraries on one thread. A line gives the name of a unit, the median, the least and the
//! largest of nine runs of 0.2 s or more, in ns of processor time, and what one unit is. run.sh writes runs.txt.
//! Run: cargo run --release -p unit-times --example times
use aws_lc_rs::cipher::{AES_256, EncryptingKey, EncryptionContext, UnboundCipherKey};
use aws_lc_rs::iv::FixedLength;
use rustix::time::{ClockId, clock_gettime};
use shake::{ExtendableOutput, Shake256, Update, XofReader};
use std::hint::black_box;
use unit_times::keccak::{self, RATE};
use unit_times::prime;

fn now() -> f64 {
    let t = clock_gettime(ClockId::ThreadCPUTime);
    t.tv_sec as f64 * 1e9 + t.tv_nsec as f64
}

/// Times a call that does this many units and takes a running number. A call that gives false did not run.
fn time(name: &str, units: usize, what: &str, mut call: impl FnMut(usize) -> bool) {
    if !call(0) {
        return println!("# {name}: not run, since the processor lacks its instructions");
    }
    let mut run = |calls: usize| {
        let start = now();
        (0..calls).for_each(|i| assert!(black_box(call(i))));
        now() - start
    };
    let calls = (0..).map(|e| 1 << e).find(|&calls| run(calls) > 2e8).unwrap();
    let mut all: Vec<f64> = (0..9).map(|_| run(calls) / (calls * units) as f64).collect();
    all.sort_by(f64::total_cmp);
    println!("{name:28} {:9.4} {:9.4} {:9.4}  {what}", all[4], all[0], all[8]);
}

fn bytes(name: &str, len: usize) -> Vec<u8> {
    let (mut h, mut out) = (Shake256::default(), vec![0; len]);
    h.update(name.as_bytes());
    h.finalize_xof().read(&mut out);
    out
}

/// Numbers of N words, whose last word has this many bits.
fn numbers<const N: usize>(name: &str, count: usize, bits: u32) -> Vec<[u64; N]> {
    let words: Vec<u64> =
        bytes(name, 8 * N * count).as_chunks().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
    let mut out = words.as_chunks::<N>().0.to_vec();
    out.iter_mut().for_each(|x| x[N - 1] >>= 64 - bits);
    out
}

fn key(i: usize) -> [u8; 32] {
    core::array::from_fn(|b| (i >> (b % 8)) as u8)
}

/// The weights 1 to 31 in turn. They have 80 / 31 bits in the mean.
fn weight(i: usize) -> u8 {
    1 + (i % 31) as u8
}

fn library_ctr(key: &EncryptingKey, data: &mut [u8]) -> bool {
    key.less_safe_encrypt(data, EncryptionContext::Iv128(FixedLength::from([0; 16]))).is_ok()
}

fn libraries() {
    let cipher = |i| EncryptingKey::ctr(UnboundCipherKey::new(&AES_256, &key(i)).unwrap()).unwrap();
    let (fixed, mut data) = (cipher(0), vec![0u8; 1 << 14]);
    time("aws-lc-aes-ctr", 1 << 14, "a byte of AES-256 in counter mode, on 16 KiB under one key", |_| {
        library_ctr(&fixed, &mut data)
    });
    for kib in [8, 64] {
        let (mut stream, mut room) = (vec![0u8; kib << 10], vec![0u8; (5 * kib) << 10]);
        let what = format!("a byte of a stream of {kib} KiB under a new key, added in place to one sum");
        time(&format!("aws-lc-aes-sum-{kib}k"), kib << 10, &what, |i| library_ctr(&cipher(i), &mut stream));
        let what = format!(
            "a byte of a stream of {kib} KiB under a new key, written over zeros and then added to its planes"
        );
        time(&format!("aws-lc-aes-planes-{kib}k"), kib << 10, &what, |i| {
            stream.fill(0);
            library_ctr(&cipher(i), &mut stream);
            for (_, plane) in
                room.chunks_mut(kib << 10).enumerate().filter(|(c, _)| (weight(i) >> c) & 1 == 1)
            {
                plane.iter_mut().zip(&stream).for_each(|(x, s)| *x ^= s);
            }
            true
        });
    }
    let mut data = vec![0u8; 136 << 9];
    time("aws-lc-sha3-256", 1 << 9, "a block of 136 bytes hashed, in 68 KiB", |_| {
        black_box(aws_lc_rs::digest::digest(&aws_lc_rs::digest::SHA3_256, &data));
        true
    });
    time("shake-shake256", 1 << 9, "a block of 136 bytes of output, in 68 KiB", |i| {
        let mut h = Shake256::default();
        h.update(&key(i));
        h.finalize_xof().read(&mut data);
        true
    });
    time("shake-shake256-call", 1, "a call on 64 bytes with 32 bytes of output", |i| {
        let mut h = Shake256::default();
        h.update(&data[..32]);
        h.update(&key(i));
        h.finalize_xof().read(&mut data[..32]);
        true
    });
}

fn portable() {
    let (mut state, mut out) = ([1; 25], vec![[0; RATE]; 32]);
    time("keccak-24-one", 32, "a permutation of 24 rounds and 136 bytes of output, on one state", |_| {
        keccak::one::<24>(&mut state, &mut out);
        true
    });
    time("keccak-12-one", 32, "the same at 12 rounds", |_| {
        keccak::one::<12>(&mut state, &mut out);
        true
    });
    let (a, b) = (numbers::<4>("a", 256, 62), numbers::<4>("b", 256, 62));
    time("product-p25519", 256, "a product modulo 2^255 - 19 with its sum, each reduced", |_| {
        black_box(prime::dot_p(black_box(&a), &b));
        true
    });
    let (a, b): (Vec<i64>, Vec<i64>) = a.iter().map(|x| (x[0] as i64, x[1] as i64)).unzip();
    time("product-words", 256, "a product of signed words with its sum in 128 bits", |_| {
        black_box(prime::dot_words(black_box(&a), &b));
        true
    });
}

#[cfg(target_arch = "x86_64")]
fn vectors() {
    use unit_times::small::{Factor, GF32};
    use unit_times::wide::*;
    let (mut state, mut out) = ([Lanes4([1; 4]); 25], vec![[Lanes4([0; 4]); RATE]; 32]);
    time(
        "keccak-24-four",
        128,
        "a permutation of 24 rounds and 136 bytes of output, for one of four states on AVX2",
        |_| four::<24>(&mut state, &mut out),
    );
    time("keccak-12-four", 128, "the same at 12 rounds", |_| four::<12>(&mut state, &mut out));
    let (mut state, mut out) = ([Lanes8([1; 8]); 25], vec![[Lanes8([0; 8]); RATE]; 32]);
    time(
        "keccak-24-eight",
        256,
        "a permutation of 24 rounds and 136 bytes of output, for one of eight states on AVX-512",
        |_| eight::<24>(&mut state, &mut out),
    );
    time("keccak-12-eight", 256, "the same at 12 rounds", |_| eight::<12>(&mut state, &mut out));
    time("aes-schedule", 1, "the round keys of AES-256", |i| black_box(Schedule::new(&key(i))).is_some());
    for (bits, pour) in [(128, pour128 as fn(&Schedule, u8, &mut [u8]) -> bool), (512, pour512)] {
        for kib in [8, 64] {
            let mut room = vec![0u8; (PLANES * kib) << 10];
            for (form, what) in
                [("alone", "written"), ("sum", "added to one sum"), ("planes", "added to its planes")]
            {
                let what = format!("a byte of a stream of {kib} KiB under a new key on {bits} bits, {what}");
                time(&format!("aes-{bits}-{form}-{kib}k"), kib << 10, &what, |i| {
                    let w = if form == "planes" { weight(i) } else { (form == "sum") as u8 };
                    Schedule::new(&key(i)).is_some_and(|k| pour(&k, w, &mut room))
                });
            }
        }
    }
    // Each of 64 rows of output takes 20 rows of input. The instructions are the same for all fields of up to 256 elements.
    let factors: Vec<Factor> = (0..32).map(|c| Factor::new(GF32, c)).collect();
    for rows in [256, 4096] {
        let input: Vec<u8> = bytes("rows", rows * ROW).iter().map(|x| x & 31).collect();
        let (input, mut out) = (input.as_chunks::<ROW>().0, vec![[0; ROW]; 64]);
        let terms: Vec<_> =
            (0..20 * 1024).map(|k| (&input[k * 199 % rows], &factors[weight(k) as usize])).collect();
        type Add = fn(&mut Row, &[(&Row, &Factor)]) -> bool;
        for (form, add) in [("gfni", add_by_matrices as Add), ("tables", add_by_tables)] {
            let what = format!("a product by a constant in GF(32) with its sum, on {rows} KiB of input");
            time(&format!("small-{form}-{rows}k"), 20 * ROW, &what, |i| {
                add(&mut out[i % 64], &terms[20 * (i % 1024)..][..20])
            });
        }
    }
}

fn main() {
    libraries();
    portable();
    #[cfg(target_arch = "x86_64")]
    vectors();
}
