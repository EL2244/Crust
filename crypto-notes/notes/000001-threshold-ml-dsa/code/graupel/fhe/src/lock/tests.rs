use super::*;
use crate::bgv::PRIMES;
use crate::dealer::{lock_row, spread};
use crate::noise::KEY_BOUNDS;
use crate::opening::public::primes;
use crate::opening::{LOCK_KEY_LEN, Ring};
use crate::table::Row;
use crate::testing::{Rng, basis_at, centred_values, float};
use num_bigint::BigInt;

/// What Centred makes of each x modulo another prime.
fn centred<const K: usize>(primes: [u64; K], x: &[BigInt]) -> Vec<u32> {
    let (ring, q) = (PublicRing::new(), primes.iter().map(|&p| BigInt::from(p)).product::<BigInt>());
    let residue = |p: u64, x: &BigInt| {
        let other = u64::try_from(&q / p % p).unwrap();
        mulm(u64::try_from((x % p + p) % p).unwrap(), invm(other, p), p) as u32
    };
    let y =
        Vec::from_iter(primes.iter().flat_map(|&p| (0..DEGREE).map(move |j| residue(p, &x[j % x.len()]))));
    let (limb, mut out) = (&ring.0[4], vec![0; DEGREE]);
    Centred::new(primes, y).on(limb, &mut out);
    limb.whole.intt(&mut out, invm(limb.whole.r(), PRIMES[4]));
    out[..x.len()].to_vec()
}

#[test]
fn the_centred_value_is_exact_up_to_its_edges() {
    fn check<const K: usize>(primes: [u64; K]) {
        let (q, mut r, p): (BigInt, _, _) =
            (primes.iter().map(|&p| BigInt::from(p)).product(), Rng(3), PRIMES[4]);
        let half: BigInt = &q / 2;
        let edges = [-2, -1, 0].into_iter().flat_map(|d| [&half + d, -&half - d, BigInt::from(d)]);
        let x = Vec::from_iter(edges.chain((0..500).map(|_| ((&q * r.word()) >> 64) - &half)));
        let on = |x: BigInt| u32::try_from((x % p + p) % p).unwrap();
        assert_eq!(centred(primes, &x), Vec::from_iter(x.iter().cloned().map(on)));
        assert_eq!(centred(primes, &[&half + 1]), [on(-&half)], "one past the edge, the value wraps");
        assert_ne!(centred(primes, &[&half + 1]), [on(&half + 1)], "control");
    }
    check([PRIMES[0], PRIMES[1], PRIMES[2]]);
    check([PRIMES[3], PRIMES[5], PRIMES[1]]);
    check([PRIMES[29], PRIMES[30]]);
}

/// The worst case over Q of the norm of the noise that a product adds, by coefficient, as a power of two.
fn worst_case() -> f64 {
    let size = |primes: &[u64]| primes.iter().map(|&p| p as f64).product::<f64>();
    let (all, rounding) = (primes(), (256.0 * 77.0 * DEGREE as f64).sqrt() * 0.5);
    let digits = 2.0 * (size(&all[..3]) + size(&all[3..6])) / size(&all[6..]);
    let errors = (DEGREE as f64 / 2.0).sqrt() * KEY_BOUNDS.row * digits;
    (rounding * (1.0 + KEY_BOUNDS.s2max + errors) / size(&all[..6]) / 16.0).log2()
}

/// The largest norm over Q of the noise that a product adds, as a power of two. The error of each row has
/// times its bound as its norm and points at one embedding, or is an honest error if times is 0. With aimed,
/// each digit is 0.499 times its modulus, with the signs of the errors. With other, two rows of each key hold
/// another lock key.
fn added(times: f64, aimed: bool, other: bool) -> f64 {
    let (ring, mut r, basis) = (Ring::new(), Rng(11), basis_at(4_321));
    let toward =
        Vec::from_iter((0..DEGREE).map(|i| -basis[i..].iter().step_by(DEGREE).map(|c| c.re).sum::<f64>()));
    let (key, lock_keys) = (r.ternary(DEGREE, 4), r.ternary((LOCK_KEYS + 1) * LOCK_KEY_LEN, 4));
    let scale = 0.999 * times * KEY_BOUNDS.row / (DEGREE as f64 / 2.0).sqrt();
    let lock = Lock::load(&mut |row| {
        let pointed = Vec::from_iter(toward.iter().map(|x| (x * scale).round() as i64));
        let (error, c1) = (if times == 0.0 { r.error(DEGREE) } else { pointed }, r.uniform(row));
        assert!(error.iter().map(|&e| (e * e) as f64).sum::<f64>().sqrt() <= times.max(1.0) * KEY_BOUNDS.row);
        let k = row.number / 4 + (other && row.number % 4 > 1) as usize;
        Some([lock_row(row, &key, &lock_keys[k * LOCK_KEY_LEN..], &c1, &error), c1])
    });
    let mut half = || {
        let size =
            |g: usize| PRIMES[3 * g..3 * g + 3].iter().map(|&p| p as i128).product::<i128>() / 1000 * 499;
        let value = |j: usize| size(j / DEGREE / 3) * toward[j % DEGREE].signum() as i128;
        let mut at =
            |j: usize, p: u64| if aimed { value(j).rem_euclid(p as i128) as u64 } else { r.below(p) };
        ring.from_residues(&Vec::from_iter((0..LIMBS * DEGREE).map(|j| at(j, PRIMES[j / DEGREE]) as u32)))
    };
    let (ct, key) = (Ciphertext { c0: half(), c1: half() }, ring.from_integers(&key));
    let phase = |ct: &Ciphertext| {
        let mut phase = ring.mul(&ct.c1, &key);
        ring.add(&mut phase, &ct.c0);
        phase
    };
    let (lock, input) = (lock.unwrap(), phase(&ct));
    let (both, alone) = (lock.products(&ct, &ct, true), lock.products(&ct, &ct, false));
    assert!(both.iter().zip(&alone).all(|(a, b)| a.c1 == b.c1 && b.c0.is_empty()));
    let noise = |(k, out): (usize, &Ciphertext)| {
        let mut rest = phase(out);
        ring.subtract(
            &mut rest,
            &ring.mul(&input, &ring.from_integers(&spread(&lock_keys[k * LOCK_KEY_LEN..]))),
        );
        let values = centred_values(&ring.residues(&rest, DEGREE), &PRIMES[..LIMBS]);
        let q: f64 = PRIMES[..LIMBS].iter().map(|&p| p as f64).product();
        values.iter().map(|x| (float(x) / q).powi(2)).sum::<f64>().sqrt().log2()
    };
    both.iter().enumerate().map(noise).fold(f64::MIN, f64::max)
}

#[test]
fn a_product_stays_inside_its_worst_case_on_honest_and_hostile_rows() {
    let cap = worst_case();
    let found = [added(0.0, false, false), added(1.0, false, false), added(1.0, true, false)];
    assert!((-110.11..-110.09).contains(&cap) && found.iter().all(|&x| x < cap), "{cap} {found:?}");
    assert!(found[2] > cap - 3.0, "aimed digits come near the worst case");
    assert!(added(16.0, true, false) > cap, "control: errors at 16 times their bound");
    assert!(added(0.0, false, true) > cap, "control: another lock key in two rows");
}

#[test]
fn a_row_out_of_range_or_of_another_length_is_refused() {
    let loads = |value: u32, count: usize| {
        let mut rows =
            |row: &Row| Some([vec![0; WIDE * DEGREE], vec![value * (row.number == 19) as u32; count]]);
        Lock::load(&mut rows).is_some()
    };
    let least = PRIMES[3] as u32;
    assert!(loads(least - 1, WIDE * DEGREE));
    assert!(!loads(least, WIDE * DEGREE) && !loads(0, WIDE * DEGREE - 16));
}
