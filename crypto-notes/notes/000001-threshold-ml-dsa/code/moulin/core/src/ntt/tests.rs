use super::*;
use crate::field::Scalar;

/// Values that look uniform mod P, from a fixed seed.
pub fn noise(seed: u64, count: usize) -> Vec<Fp> {
    let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    (0..count)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            Fp::reduce(x)
        })
        .collect()
}

/// The definition: slot k is the sum of a_i psi^((2k + 1) i).
fn slots_by_definition(a: &[Fp]) -> Vec<Fp> {
    let psi = Fp::small(PSI as i64);
    (0..N)
        .map(|k| {
            let root = psi.pow(2 * k as u64 + 1);
            a.iter().rev().fold(Fp::ZERO, |sum, &x| sum * root + x)
        })
        .collect()
}

/// The product of Z[X]/(X^256 + 1) mod P, by schoolbook.
fn product(a: &[Fp], b: &[Fp]) -> Vec<Fp> {
    let mut out = vec![Fp::ZERO; N];
    for i in 0..N {
        for j in 0..N {
            let term = a[i] * b[j];
            if i + j < N { out[i + j] = out[i + j] + term } else { out[i + j - N] = out[i + j - N] - term }
        }
    }
    out
}

#[test]
fn psi_is_the_specified_root_of_order_512() {
    let psi = Fp::small(PSI as i64);
    assert!(psi == Fp::small(7).pow((Fp::MODULUS - 1) / 512));
    assert!(psi.pow(256) == -Fp::ONE);
    // Control: psi^2 has order 256, so its 128th power is -1 too, and its 256th is 1.
    assert!((psi * psi).pow(256) == Fp::ONE);
}

#[test]
fn slots_are_the_values_at_the_odd_powers_of_psi_in_natural_order() {
    for seed in 1..4 {
        let a = noise(seed, N);
        let mut fast = a.clone();
        forward(&mut fast);
        assert!(fast == slots_by_definition(&a));
        inverse(&mut fast);
        assert!(fast == a, "the inverse undoes the transform");
    }
    // Control: a transform in bit-reversed order of slots differs from the definition.
    let a = noise(9, N);
    let (mut fast, want) = (a.clone(), slots_by_definition(&a));
    forward(&mut fast);
    let reversed: Vec<Fp> = (0..N).map(|k| fast[(k as u8).reverse_bits() as usize]).collect();
    assert!(reversed != want);
}

#[test]
fn slots_multiply_as_the_ring_does_and_conj_reverses_them() {
    let (a, b) = (noise(11, N), noise(12, N));
    let [mut sa, mut sb, mut sp] = [a.clone(), b.clone(), product(&a, &b)];
    [&mut sa, &mut sb, &mut sp].into_iter().for_each(|x| forward(x));
    assert!(sa.iter().zip(&sb).zip(&sp).all(|((&x, &y), &p)| x * y == p));
    let mut sc = conj(&a);
    forward(&mut sc);
    assert!((0..N).all(|k| sc[k] == sa[N - 1 - k]));
    // Control: conj without the sign misses.
    let mut plain: Vec<Fp> = (0..N).map(|i| a[(N - i) % N]).collect();
    forward(&mut plain);
    assert!((0..N).any(|k| plain[k] != sa[N - 1 - k]));
}

#[test]
fn each_map_acts_on_each_polynomial_and_the_two_undo_each_other() {
    let x = noise(21, 2 * N);
    let (mut mapped, mut second) = (x.clone(), x[N..].to_vec());
    forward_each(&mut mapped);
    forward(&mut second);
    // Control: the map moves the values.
    assert!(mapped[N..] == second && mapped[..N] != x[..N]);
    inverse_each(&mut mapped);
    assert!(mapped == x);
}

#[test]
fn slots_meet_the_check_figures_of_another_program() {
    let mut a: Vec<Fp> = (0..N as i64).map(|j| Fp::from_i64(j * j + 1)).collect();
    let original = a.clone();
    forward(&mut a);
    assert_eq!(
        [0, 1, 128, 255].map(|k| a[k].value()),
        [13_076_357_580_474, 7_663_089_229_496, 9_253_369_733_476, 2_563_456_281_025]
    );
    let mut c = conj(&original);
    forward(&mut c);
    assert_eq!(c[0].value(), 2_563_456_281_025);
    let mut x = vec![Fp::ZERO; N];
    x[1] = Fp::ONE;
    forward(&mut x);
    assert_eq!([x[0].value(), x[255].value()], [11_602_859_195_429, 11_917_613_721_794]);
    // Control: the figure for slot 0 is not slot 255's.
    assert_ne!(a[255].value(), 13_076_357_580_474);
}
