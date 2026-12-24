use super::*;
use crate::draws::places::{self as at};
use graupel::dealer::Secrets;
use num_bigint::BigUint;

/// A small deterministic generator for test inputs.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn small(&mut self, count: usize, width: i64) -> Vec<i64> {
        (0..count).map(|_| (self.next() % (2 * width as u64 + 1)) as i64 - width).collect()
    }
}

#[test]
fn gamma_rounds_as_the_text_says_at_its_edges() {
    // floor((2^30 W a + nu + 2^53) / 2^54): with a = 0 the noise decides, and 2^53 more moves the value by one.
    let zero = [0i128; GAMMA];
    let at_edge = [-(1i128 << 53); GAMMA];
    let below = [-(1i128 << 53) - 1; GAMMA];
    assert!(gamma_share(&zero, &at_edge).iter().all(|&g| g == 0));
    assert!(gamma_share(&zero, &below).iter().all(|&g| g == -1));
    // W_1 / 2^24 is 8.4619..., so 12, 14 and -14 give 101.54, 118.47 and -118.47. At o = 2^23 the value is a half.
    let mut o = vec![0i64; GAMMA];
    o[1..6].copy_from_slice(&[12, 14, -14, 1 << 23, -(1 << 23)]);
    assert_eq!(gamma_opened(&o)[1..6], [102, 118, -118, 70_983_826, -70_983_825]);
}

#[test]
fn adjusted_digits_sum_to_zero_modulo_the_prime() {
    let mut r = Rng(3);
    let claims = [
        Claim { prime: 232_798_721, digits: 18, on_shares: false },
        Claim { prime: 8_380_417, digits: 15, on_shares: false },
        Claim { prime: 232_798_721, digits: 18, on_shares: true },
    ];
    let drawn: Vec<i64> = (0..51).map(|_| ((r.next() >> 28) as i64) - (1 << 35)).collect();
    let mut digits = drawn.clone();
    adjust_digits(&mut digits, &claims);
    let (mut at, mut sums) = (0, Vec::new());
    for claim in claims {
        let sum = (0..claim.digits).rev().fold(0i128, |s, k| 3 * s + digits[at + k] as i128);
        sums.push(sum.rem_euclid(claim.prime as i128));
        at += claim.digits;
    }
    assert_eq!(&sums[..2], &[0, 0]);
    assert_eq!(&digits[33..], &drawn[33..], "claims on shares stay as drawn");
    // Each value moved by at most one.
    assert!(digits.iter().zip(&drawn).all(|(a, b)| (a - b).abs() <= 1));
}

#[test]
fn the_seeds_meet_a_computation_with_big_integers() {
    let mut r = Rng(5);
    let prime = 16_476_570_255_361u64;
    let omega: [u64; 12] = core::array::from_fn(|_| r.next() % prime);
    let (rho, seed) = seeds(&omega, prime);
    let sum = |count: usize| {
        (0..count).fold(BigUint::from(0u32), |s, k| {
            s + BigUint::from(omega[k]) * BigUint::from(prime).pow(k as u32)
        })
    };
    let low = |x: BigUint, bytes: usize| {
        let mut v = x.to_bytes_le();
        v.resize(bytes.max(v.len()), 0);
        v[..bytes].to_vec()
    };
    assert_eq!(rho.to_vec(), low(sum(10) % (BigUint::from(1u32) << 256), 32));
    assert_eq!(seed.to_vec(), low(sum(12) % (BigUint::from(1u32) << 512), 32));
}

#[test]
fn t_from_the_signing_key_gives_its_public_key() {
    let secrets = Secrets::draw(&[9; 64]);
    let rho: [u8; 32] = secrets.public_key[..32].try_into().unwrap();
    let t = t_part(&rho, &secrets.signing);
    assert_eq!(public_key(&rho, &t), secrets.public_key);
    // The low part is the end of the stock secret key, and one more in one value of t changes it.
    let (mut pk, mut sk) = (vec![0; PK_BYTES], vec![0; Set::MlDsa65.sk_len()]);
    assert!(mldsa::keygen(Set::MlDsa65, &secrets.xi, &mut pk, &mut sk));
    assert_eq!(low_part(&t), sk[sk.len() - 416 * 6..]);
    let mut other = t.clone();
    other[1_535] = (other[1_535] + 1) % Q as u32;
    assert_ne!(low_part(&other), low_part(&t));
    // Linear: the parts on a split of s sum to the whole, modulo q.
    let mut r = Rng(7);
    let half = r.small(at::SIGNING, 1 << 20);
    let rest: Vec<i64> = secrets.signing.iter().zip(&half).map(|(s, h)| s - h).collect();
    let (a, b) = (t_part(&rho, &half), t_part(&rho, &rest));
    let sum: Vec<u32> = a.iter().zip(&b).map(|(x, y)| ((*x as u64 + *y as u64) % Q) as u32).collect();
    assert_eq!(sum, t);
}

#[test]
fn the_trial_block_has_half_a_bit_of_room() {
    // Small bounds pass. The bound on the product with the key passes just under 2^-104.8 and fails just over it, where
    // signing would still take the block. Another bound over its own threshold fails too.
    let with = |at: usize, log: f64| {
        let mut bounds = vec![2f64.powi(-130); 14 * graupel_fhe::ATTEMPTS];
        bounds[at] = log.exp2();
        Vec::from_iter(bounds.iter().flat_map(|b| b.to_le_bytes()))
    };
    assert!(trial_passes(&with(14 * 6, -104.81), TRIAL_BOUND));
    assert!(!trial_passes(&with(14 * 6, -104.79), TRIAL_BOUND) && bounds_pass(&with(14 * 6, -104.79)));
    assert!(!trial_passes(&with(0, -104.79), TRIAL_BOUND) && !trial_passes(&with(1, -120.0), TRIAL_BOUND));
}

#[test]
fn halves_and_written_rows_are_those_of_the_core() {
    for row in rows_in_order().iter().step_by(7) {
        let half = uniform_half(&[3; SEED], row);
        assert_eq!(half, graupel::table::uniform_half(&[3; SEED], row));
        let (mut ours, mut theirs) = (Vec::new(), Vec::new());
        write_row(&mut ours, row, &half);
        graupel::table::write_row(&mut theirs, row, &half);
        assert_eq!(ours, theirs);
    }
}

#[test]
fn rows_on_opened_values_at_the_ends_of_their_range_are_linear() {
    // A coordinator picks the opened values. Each takes an end of its range here, and the rows on o and on -o cancel.
    let (end, mut r) = ((moulin_core::field::P / 2) as i64, Rng(11));
    let mixed = Vec::from_iter((0..at::SECRETS).map(|_| if r.next() >> 40 & 1 == 0 { end } else { -end }));
    for opened in [vec![end; at::SECRETS], mixed] {
        let gamma = gamma_opened(&opened[at::A]);
        let less = |x: &[i64]| Vec::from_iter(x.iter().map(|x| -x));
        let both = [rows(&opened, &gamma, &[5; SEED], &[]), rows(&less(&opened), &less(&gamma), &[5; SEED], &[])];
        for (row, (a, b)) in rows_in_order().iter().zip(both[0].iter().zip(&both[1])) {
            let prime = |k: usize| row.primes[k / row.count] as u32;
            assert!((0..a.len()).all(|k| a[k] < prime(k) && (a[k] + b[k]) % prime(k) == 0));
            assert!(a.len() == row.primes.len() * row.count && a.iter().filter(|&&x| x == 0).count() < 64);
        }
        let (a, b) = (t_part(&[6; 32], &opened[S]), t_part(&[6; 32], &less(&opened[S])));
        assert!(a.iter().zip(&b).all(|(&a, &b)| (a as u64) < Q && ((a + b) as u64).is_multiple_of(Q)));
    }
}

/// A table whose halves c0 hold one value for each prime.
pub fn table_of(value: fn(u64) -> u64) -> Vec<u8> {
    let mut table = vec![7; SEED];
    for row in rows_in_order() {
        let c0 = row.primes.iter().flat_map(|&p| vec![value(p) as u32; row.count]);
        write_row(&mut table, &row, &Vec::from_iter(c0));
    }
    table
}

#[test]
fn the_trial_block_gives_a_verdict_on_words_at_the_ends_of_their_range() {
    // A coordinator picks the sums of round 24, and so each word of the table. These are the least and the largest in size.
    let least = table_of(|_| 0);
    assert_eq!(trial_block(&least, TRIAL_BOUND), Ok(ext::table_hash(&least)));
    assert_eq!(trial_block(&table_of(|p| p.div_ceil(2)), TRIAL_BOUND), Err(CoreAbort::NoiseTooLarge));
}

#[test]
#[cfg(all(feature = "parallel", not(lean), target_os = "linux"))]
fn a_row_keeps_within_the_stack_that_its_job_overwrites() {
    use crate::parallel::{STACK, tests};
    let (mut r, ring, mut all) = (Rng(13), Ring::new(), rows_in_order());
    let (xi, gamma) = (r.small(at::SECRETS, 1 << 36), r.small(GAMMA, 1 << 40));
    let (key, dealer) = (ring.from_integers(&xi[OK]), ext::dealer(&xi[SK], &xi[SK2], &xi[OK], &xi[S], &gamma));
    all.dedup_by_key(|row| row.kind);
    for row in &all {
        let error = r.small(row.count, 60);
        let depth = tests::depth(|| drop(one_row(&ring, &key, &dealer, &xi, &[5; SEED], row, &error)));
        assert!(depth < STACK, "{depth}");
    }
    tests::again_on_the_portable_kernel("upload::tests::a_row_keeps_within_the_stack_that_its_job_overwrites");
}
