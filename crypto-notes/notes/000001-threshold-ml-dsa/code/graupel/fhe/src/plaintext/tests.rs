use super::*;
use crate::testing::Rng;

#[test]
fn pi_has_norm_p_and_vanishes_at_the_slot_rows() {
    let slots = Slots::new();
    for e in 1..=FULL {
        let power = PiPower::new(e);
        assert_eq!(times(power.value, power.cofactor), [-(P.pow(e) as i64); 4]);
        assert_eq!(slots.value(power.value) % P.pow(e), 0);
        assert_ne!(slots.value(power.cofactor) % P, 0, "control: the conjugate of pi does not vanish there");
    }
    assert!(slots.psi[256] == Slot::int(-1) && slots.omega.iter().all(|w| w[1] != Slot(1, 0)));
}

#[test]
fn products_modulo_p4_are_exact() {
    let mut r = Rng(1);
    for (a, b) in
        (0..100_000).map(|_| (r.below(P4), r.below(P4))).chain([(P4 - 1, P4 - 1), (P4, P4 - 1), (0, 5)])
    {
        assert_eq!(mul_p4(a, b) as u128, a as u128 * b as u128 % P4 as u128);
    }
    let top = Slot(P4 - 1, P4 - 1);
    assert!(top.mul(top) == Slot(8, 2) && top.conj() == Slot(P4 - 1, 1) && top.sub(top) == Slot(0, 0));
}

#[test]
fn an_encoded_element_is_short_and_has_its_values() {
    let (slots, mut r) = (Slots::new(), Rng(2));
    for e in [1, FULL] {
        let (power, m) = (PiPower::new(e), P.pow(e));
        let v: Vec<Slot> = (0..DEGREE).map(|_| Slot(r.below(m), r.below(m))).collect();
        let x = slots.encode(&v, &power);
        let most = power.matrix.iter().map(|row| row.iter().map(|x| x.abs()).sum::<i64>()).max().unwrap();
        assert!(x.iter().all(|x| 2 * x.abs() <= most));
        let mut back: Vec<Slot> = x.iter().map(|&x| Slot::int(x)).collect();
        slots.forward(&mut back);
        let equal =
            |row: usize| (row * ROW..(row + 1) * ROW).all(|j| Slot(back[j].0 % m, back[j].1 % m) == v[j]);
        assert!((0..60).all(|k| equal(slot_row(k / 20, k % 20))));
        assert!(!equal(0), "control: a row that is no slot row");
        let equal_rows = slots.encode(&(0..DEGREE).map(|j| v[j % ROW]).collect::<Vec<_>>(), &power);
        assert!(slots.encode_equal(from_fn(|i| v[i]), &power) == equal_rows && equal_rows != x);
    }
}
