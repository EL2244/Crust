//! The pure functions: the ring against a stock key, signs, digits and the packed form.
use harness::seed::fixed;
use varve::field::{self, P, add, mul, sub};
use varve::hash;
use varve_keys::ring::{self, VECTOR};
use varve_keys::secret::{self, SQUARES};

fn uniform(label: &str, n: usize) -> Vec<u16> {
    hash::values(hash::start(b"test", &fixed::<32>(label, 0)), n)
}

#[test]
fn the_ring_meets_a_stock_key() {
    let dk = kem::expanded_key(kem::Set::MlKem1024, &fixed("key", 0));
    let (s, ek) = (field::unpack(&dk[..1536], VECTOR).unwrap(), &dk[1536..3104]);
    let error = |rho: &[u8]| {
        let mut e = field::unpack(&ek[..1536], VECTOR).unwrap();
        field::sub_assign(&mut e, &ring::matrix_times(rho, &s));
        ring::inverse_ntt(&mut e);
        e
    };
    assert!(secret::short(&error(&ek[1536..])));
    assert!(!secret::short(&error(&[0; 32])));
    let mut plain = s.clone();
    ring::inverse_ntt(&mut plain);
    assert!(secret::short(&plain));
    ring::ntt(&mut plain);
    assert_eq!(plain, s);
}

#[test]
fn signs_give_the_centred_binomial_distribution() {
    let roots = secret::inverse_roots();
    let mut counts = [0usize; 5];
    for run in 0..20 {
        let a = uniform(&format!("a{run}"), SQUARES);
        let squares: Vec<_> = a.iter().map(|&x| mul(x, x)).collect();
        let both = secret::secret(&a, &squares, &roots).unwrap();
        both.iter().for_each(|&x| counts[add(x, 2) as usize] += 1);
        // The same squares serve a and -a, which give opposite secrets.
        let minus: Vec<_> = a.iter().map(|&x| sub(0, x)).collect();
        let opposite = secret::secret(&minus, &squares, &roots).unwrap();
        assert!(both.iter().zip(opposite.iter()).all(|(&x, &y)| add(x, y) == 0));
    }
    for (count, share) in counts.iter().zip([1.0, 4.0, 6.0, 4.0, 1.0]) {
        let (mean, total) = (40960.0 * share / 16.0, 40960.0f64);
        assert!((*count as f64 - mean).abs() < 5.0 * (mean * (1.0 - mean / total)).sqrt(), "{counts:?}");
    }
}

#[test]
fn zeros_are_skipped_up_to_32_and_a_square_needs_a_root() {
    let roots = secret::inverse_roots();
    let with_zeros = |zeros: usize| {
        let a: Vec<u16> = (0..SQUARES).map(|i| if i < zeros { 0 } else { 5 }).collect();
        let squares: Vec<_> = a.iter().map(|&x| mul(x, x)).collect();
        secret::secret(&a, &squares, &roots)
    };
    assert!(with_zeros(32).unwrap().iter().all(|&x| x == 2));
    assert!(with_zeros(33).is_none());
    let (a, mut squares) = (vec![5; SQUARES], vec![25; SQUARES]);
    assert!(secret::secret(&a, &squares, &roots).is_some());
    for place in [0, SQUARES - 1] {
        squares[place] = 3;
        assert!(roots[3] == 0 && secret::secret(&a, &squares, &roots).is_none());
        squares[place] = 25;
    }
    assert_eq!(roots.iter().filter(|&&r| r != 0).count(), 1664);
    assert_eq!(mul(roots[mul(1665, 1665) as usize], 1665), P as u16 - 1);
}

#[test]
fn digits_give_the_low_bits() {
    let mut digits = [0; 44];
    digits[..3].copy_from_slice(&[7, 1, 2]);
    let value: u64 = 7 + 3329 + 2 * 3329 * 3329;
    assert_eq!(secret::matrix_seed(&digits)[..8], value.to_le_bytes());
    // P^44 - 1 plus 1 is P^44, whose low 128 bits follow by wrapping products.
    let top = secret::matrix_seed(&[3328; 44]);
    let low = u128::from_le_bytes(top[..16].try_into().unwrap()).wrapping_add(1);
    assert_eq!(low, 3329u128.wrapping_pow(44));
}

#[test]
fn the_packed_form_is_canonical() {
    let s: Vec<_> = uniform("s", VECTOR).iter().map(|&x| sub(x % 5, 2)).collect();
    let packed = secret::pack(&s);
    assert_eq!(secret::unpack(&packed).unwrap(), s);
    for (place, last_good) in [(0, 3124), (203, 3124), (204, 624)] {
        let mut other = packed.clone();
        other[place] = last_good;
        assert_eq!(secret::pack(&secret::unpack(&other).unwrap()), other);
        other[place] += 1;
        assert!(secret::unpack(&other).is_none());
    }
    assert!(secret::unpack(&packed[1..]).is_none());
    assert!(secret::short(&[0, 2, 3327]) && !secret::short(&[3]) && !secret::short(&[3326]));
}
