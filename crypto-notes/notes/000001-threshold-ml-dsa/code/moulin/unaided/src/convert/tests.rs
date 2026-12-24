use super::*;
use crate::testing::tape;

#[test]
fn dealt_points_have_the_degree_and_no_lower() {
    let values: Vec<Fq> = (0..4).map(|i| Fq::from_i64(10 + i)).collect();
    let points = share_out(&values, 3, 5, &mut tape("deal")).unwrap();
    let mut all = values.clone();
    points.iter().for_each(|p| all.extend_from_slice(p));
    assert!(low_degree(all.clone(), 4, 3) && !low_degree(all.clone(), 4, 2));
    all[13] = all[13] + Fq::ONE;
    assert!(!low_degree(all, 4, 3));
}

#[test]
fn wide_values_reduce_in_both_fields() {
    for w in [0i128, 1, -1, 1 << 44, -(1 << 44) - 5] {
        assert!(of_wide::<Fp>(w) == Fp::from_i64(w as i64));
        assert!(of_wide::<Fq>(w) == Fq::from_i64(w as i64));
    }
}

#[test]
fn rho_reads_ten_digits_in_base_p() {
    let mut seed = vec![Fp::ZERO; SEED];
    (seed[0], seed[1], seed[11]) = (Fp::from_i64(5), Fp::ONE, Fp::ONE);
    assert_eq!(rho(&seed)[..8], (P + 5).to_le_bytes());
    assert_eq!(rho(&seed)[8..], [0; 24]);
    (seed[9], seed[10]) = (Fp::ONE, Fp::ONE);
    assert_eq!(rho(&seed)[..16], (P as u128).wrapping_pow(9).wrapping_add(P as u128 + 5).to_le_bytes());
}
