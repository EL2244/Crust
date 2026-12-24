//! A whole block on a dealt table. It opens to the values of the model, its true noise lies under the
//! certified bounds, and its words match pinned digests, which hold on each processor, kernel and count of
//! threads.
//!
//! The variable BLOCKS asks for more blocks than one, and the test prints the times.
mod common;

use common::*;
use graupel_fhe::lock::Lock;
use graupel_fhe::model::Clear;
use graupel_fhe::nonce::NonceReader;
use graupel_fhe::opening::{Ciphertext, LOCK_KEY_LEN, Ring};
use graupel_fhe::*;
use harness::vectors::{Vectors, digest};
use std::array::from_fn;
use std::time::Instant;

fn timed<T>(name: &str, work: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let out = work();
    println!("{name}: {:.2} s", start.elapsed().as_secs_f64());
    out
}

/// One digest of all pieces that give hands over.
fn digest_of(give: impl FnOnce(&mut dyn FnMut(&[u32]))) -> [u8; 32] {
    let mut digests = Vec::new();
    give(&mut |words| digests.extend(digest(&bytes(words))));
    digest(&digests)
}

fn digest_of_all(ring: &Ring, cts: &[Ciphertext]) -> [u8; 32] {
    digest_of(|into| cts.iter().flat_map(|ct| [&ct.c0, &ct.c1]).for_each(|half| into(&ring.plain(half))))
}

/// u = x1 s1* + 6 x2 s2*.
fn product(clear: &Clear, signing: &[i64]) -> Vec<i64> {
    let mut u = vec![0; 256];
    for (j, (x, s)) in clear.x.chunks(256).zip(signing.chunks(256)).enumerate() {
        u.iter_mut().zip(correlate(x, s)).for_each(|(u, term)| *u += term * if j < 5 { 1 } else { RATIO });
    }
    u
}

/// The largest bounds that a protocol may accept on u, on E + r, on the one-hot vector and on a whole nonce,
/// as powers of two.
const CAPS: [f64; 4] = [-104.3, -120.5, -123.0, -121.5];
/// The worst case of the noise that extraction adds to the statistic, and to a reject bit that reads eleven
/// cells, as norms over the embeddings, as the specification's Table 7 states them.
const EXTRACTION: [f64; 2] = [-118.55, -123.9];
/// The same figures over coefficients, 16 times smaller, as the proof states them: the bound on the further terms of
/// the statistic and of the reject bit that the lock's proof uses.
const FURTHER: [f64; 2] = [-122.55, -127.9];

#[test]
fn a_block_opens_to_the_model_within_its_bounds() {
    let (secrets, ring, mut r) = (Secrets::draw(5), Ring::new(), Rng(6));
    let engine = timed("dealing and loading", || secrets.evaluator(&mut r));
    let (lock, model) =
        (Lock::load(&mut |row| Some(secrets.lock_row(row, &mut r))).unwrap(), secrets.model());
    let mut pinned =
        Vectors::open("vectors/block.txt", "Digests of the first block that tests/block.rs evaluates.");

    for number in 0..std::env::var("BLOCKS").map_or(1, |count| count.parse().unwrap()) {
        let vectors = r.vectors();
        let (mut block, clear) = (timed("block", || engine.evaluate(&vectors)), model.block(&vectors));
        let words = [true, false].map(|nonce| digest_of(|into| engine.words(&block, nonce, into)));
        let bounds = block.bounds();
        for bounds in bounds {
            let nonce = bounds[3..].iter().map(|b| b * b).sum::<f64>().sqrt();
            let found = [bounds[0], bounds[1], bounds[2], nonce].map(f64::log2);
            assert!(
                found.iter().zip(CAPS).all(|(found, cap)| *found <= cap),
                "a bound passes its cap: {found:?}"
            );
        }

        // The nonce. Two parties hold additive shares of the opening key.
        let part = r.small(secrets.opening.len(), 1 << 40);
        let rest = Vec::from_iter(secrets.opening.iter().zip(&part).map(|(s, x)| s - x));
        let mut sum = engine.nonce_shares(&block, &ring.from_integers(&part), true);
        let first_share = digest(&bytes(&sum));
        ring.add(&mut sum, &engine.nonce_shares(&block, &ring.from_integers(&rest), false));
        let opened = whole(&sum);
        let mut margin = f64::INFINITY;
        for (at, opened) in opened.chunks(256).enumerate() {
            let (k, j) = (at / POLYS, at % POLYS);
            let noise = |shift: i64| {
                let scaled =
                    |i: usize| (clear[k].x[256 * j + i] + shift) * NONCE_SCALE[(j >= 5) as usize] as i64;
                (0..256).map(|i| distance(&opened[i], scaled(i), P4).powi(2)).sum::<f64>().sqrt()
            };
            assert!(noise(0) <= bounds[k][3 + j], "polynomial {j} of attempt {k}");
            assert!(noise(1) > bounds[k][3 + j], "control: another nonce is far from the opened one");
            margin = margin.min(bounds[k][3 + j] / noise(0));
        }
        assert!(margin < 2f64.powi(16), "control: bounds cut by 2^16 would fail");

        // The same read-outs as public samples, taken at the opening key, on both kernels.
        let reader = NonceReader::new();
        for (k, j) in [(0, 0), (3, 10), (6, 2), (6, 7)] {
            let (sample, at) = (engine.nonce_sample(&block, k, j), (POLYS * k + j) * 256);
            let due = Vec::from_iter(
                sum.chunks(ATTEMPTS * POLYS * 256).flat_map(|limb| &limb[at..at + 256]).copied(),
            );
            assert_eq!(secrets.apply(&sample), due);
            assert_ne!(sample.beta, due, "control: the key counts");
            let portable = reader.sample(block.nonces(), k, j);
            assert!(portable.beta == sample.beta && portable.alpha == sample.alpha);
        }
        let before = engine.nonce_sample(&block, 5, 4);

        // The statistic, the reject bit and the products with the lock keys.
        let c: [i64; 256] = from_fn(|i| if i % 5 == 0 && i < 245 { 1 - 2 * r.below(2) as i64 } else { 0 });
        let e: [i64; 128] = from_fn(|i| if i == 0 { 1 } else { r.below(7) as i64 - 3 });
        let fails: [bool; MASK_CELLS] = from_fn(|i| i * 7 % 32 < 11);
        let mut all = Vec::new();
        for (k, clear) in clear.iter().enumerate() {
            let attempt = block.take(k).unwrap();
            assert!(block.take(k).is_none());
            let (statistic, bit) = (engine.statistic(&attempt, &c, &e), engine.reject_bit(&attempt, &fails));
            let open = |ct: &Ciphertext| whole(&ring.residues(&secrets.phase(&ring, ct), 1)).remove(0);
            let value = clear.masked_exponential
                - PRODUCT_WEIGHT * dot(&c, &product(clear, &secrets.signing))
                - dot(&e, &secrets.gamma);
            // The challenge has norm 7, and eleven cells fail.
            let most = 7.0 * bounds[k][0] + bounds[k][1] + EXTRACTION[0].exp2();
            assert!(
                distance(&open(&statistic), value - MASK_OFFSET as i64, P4) <= most,
                "statistic of attempt {k}"
            );
            assert!(distance(&open(&statistic), value, P4) > most, "control: the offset is needed");
            // The value stands at X^0 of each row, the next 15 powers are empty, and X^16 holds another sum.
            let phase = whole(&ring.residues(&secrets.phase(&ring, &statistic), 15_360));
            let due = |i: usize| if i.is_multiple_of(256) { value - MASK_OFFSET as i64 } else { 0 };
            assert!(
                (0..phase.len()).filter(|i| i % 256 < 16).all(|i| distance(&phase[i], due(i), P4) <= most)
            );
            assert!(distance(&phase[16], 0, P4) > most, "control: the unwanted sums are there");

            // The head alone: with c and the weights zero, the statistic is E + r less the mask's offset, within the
            // head's bound and with no slack for extraction, whose true noise is far smaller.
            let head = engine.statistic(&attempt, &[0; 256], &[0; 128]);
            let due = clear.masked_exponential - MASK_OFFSET as i64;
            assert!(distance(&open(&head), due, P4) <= bounds[k][1], "the head of attempt {k}");
            assert!(distance(&open(&head), due + 1, P4) > bounds[k][1], "control: another value is far");
            // The further terms of the statistic, as one norm: every coefficient off X^(16 m) of each row, and at
            // X^(16 m) each row's difference from row 0, since all rows there hold one sum.
            let further = |phase: &[num_bigint::BigInt], m: u64, apart: bool| {
                (0..phase.len())
                    .map(|i| {
                        let term = if i % 16 != 0 {
                            distance(&phase[i], 0, m)
                        } else if apart {
                            distance(&(&phase[i] - &phase[i % 256]), 0, m)
                        } else {
                            distance(&phase[i], 0, m)
                        };
                        term * term
                    })
                    .sum::<f64>()
                    .sqrt()
            };
            let stat_phase = whole(&ring.residues(&secrets.phase(&ring, &statistic), 15_360));
            assert!(
                further(&stat_phase, P4, true) <= FURTHER[0].exp2(),
                "further terms of the statistic of attempt {k}"
            );
            assert!(further(&stat_phase, P4, false) > FURTHER[0].exp2(), "control: the rows hold their sums");

            // The reject bit reads eleven cells of the strands into which all seven attempts' read-outs are added, so
            // its bound sums the one-hot bounds of the seven, with no slack for extraction.
            let seven: f64 = (0..ATTEMPTS).map(|a| bounds[a][2]).sum();
            let most = 11f64.sqrt() * seven;
            assert!(distance(&open(&bit), fails[clear.cell].into(), P) <= most, "reject bit of attempt {k}");
            assert!(distance(&open(&bit), (!fails[clear.cell]).into(), P) > most, "control: the other bit");
            let bit_phase = whole(&ring.residues(&secrets.phase(&ring, &bit), 15_360));
            assert!(
                further(&bit_phase, P, true) <= FURTHER[1].exp2(),
                "further terms of the reject bit of attempt {k}"
            );

            for ct in [&statistic, &bit] {
                let due = ring.residues(&secrets.phase(&ring, ct), 1);
                assert_eq!(secrets.apply_scalar(&engine.scalar_sample(ct)), *due);
            }

            let products = lock.products(&statistic, &bit, true);
            for (key, (ct, secret)) in products.iter().zip(secrets.lock_keys.chunks(LOCK_KEY_LEN)).enumerate()
            {
                let (value, m) =
                    if key < 4 { (value - MASK_OFFSET as i64, P4) } else { (fails[clear.cell].into(), P) };
                let read = whole(&ring.lock_coefficients(&secrets.phase(&ring, ct)));
                let near = |i: usize| distance(&read[i], secret[i] * (value % m as i64), m) < (-85f64).exp2();
                assert!((0..LOCK_KEY_LEN).all(near), "lock key {key} of attempt {k}");
            }
            all.extend([statistic, bit].into_iter().chain(products));
        }
        let after = reader.sample(block.nonces(), 5, 4);
        assert!(
            after.beta == before.beta && after.alpha == before.alpha,
            "a sample after all attempts are taken"
        );

        println!(
            "bounds of attempt 0: {:.2?}, least margin {:.1} bits",
            bounds[0].map(f64::log2),
            margin.log2()
        );
        if number == 0 {
            pinned.bytes("nonce ciphertexts", &words[0]);
            pinned.bytes("other ciphertexts", &words[1]);
            pinned.digest(
                "bounds",
                &Vec::from_iter(bounds.as_flattened().iter().flat_map(|x| x.to_le_bytes())),
            );
            pinned.bytes("share of the nonces", &first_share);
            pinned.bytes("statistics, bits and lock products", &digest_of_all(&ring, &all));
        }
    }
    pinned.finish();
}

/// The same block on the AVX2 kernel, where this build and processor have one besides AVX-512: the pinned digests
/// must hold on each kernel. The test runs this binary again with GRAUPEL_KERNEL set, since the kernel is chosen once
/// for a process.
#[test]
fn the_block_gives_the_same_words_on_avx2() {
    if std::env::var("GRAUPEL_KERNEL").is_ok() || graupel_fhe::kernel_name() != "avx512" {
        return;
    }
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["a_block_opens_to_the_model_within_its_bounds", "--exact", "--quiet"])
        .env("GRAUPEL_KERNEL", "avx2")
        .status()
        .unwrap();
    assert!(status.success(), "the block on AVX2");
}
