use super::*;
use crate::noise::{Complex, Embedding, KEY_BOUNDS};
use crate::testing::{Rng, basis_at};

/// The bound on a conjugate row takes each factor as a column of size at most f/2.
#[test]
fn the_factors_of_the_conjugate_rows_are_short() {
    let (slots, power) = (Slots::new(), PiPower::new(FULL));
    let f = power.matrix.iter().map(|row| row.iter().map(|x| x.abs()).sum::<i64>()).max().unwrap();
    let most =
        |at: usize| conjugate_factor(&slots, &power, at / POLYS, at % POLYS).iter().map(|x| x.abs()).max();
    let sizes: Vec<i64> = (0..CONJUGATE_ROWS * POLYS).filter_map(most).collect();
    assert!(sizes.iter().all(|size| 2 * size <= f));
    assert_eq!(sizes.iter().filter(|&&size| size > 0).count(), 4 * POLYS);
}

#[test]
fn the_tests_on_keys_refuse_a_key_that_points_at_one_embedding() {
    let (mut r, basis) = (Rng(4), basis_at(1_000));
    let (main, opening) = (r.ternary(DEGREE, 32), r.ternary(opening::DEGREE, 4));
    assert!(main_key_fits(&main) && opening_key_fits(&opening));
    let toward =
        |i: usize, step: usize| basis[i..].iter().step_by(step).map(|c| c.re).sum::<f64>().signum() as i64;
    let turned = |x: &[i64]| Vec::from_iter((0..x.len()).map(|i| x[i].abs() * toward(i, x.len())));
    assert!(!main_key_fits(&turned(&main)) && !opening_key_fits(&turned(&opening)));
    assert!(!main_key_fits(&r.ternary(DEGREE, 16)), "a key of twice the density has too much energy");
}

#[test]
fn each_bound_on_the_main_key_holds_at_its_edge_and_refuses_past_it() {
    // Sizes at all three bounds pass, and moving any one of them past its bound fails, so each clause counts.
    assert!(sizes_fit(MAIN_BOUNDS));
    for i in 0..3 {
        let mut past = MAIN_BOUNDS;
        past[i] += 1;
        assert!(!sizes_fit(past), "the bound {i} refuses a size past it");
    }
    // A true key's sizes lie inside.
    let main = Rng(4).ternary(DEGREE, 32);
    assert!(sizes_fit(main_key_sizes(&main)));
}

#[test]
fn the_bound_on_the_opening_key_holds_at_its_edge() {
    // k times a root of unity has size k at every embedding.
    let key = |k: i64| Vec::from_iter((0..opening::DEGREE).map(|i| if i == 0 { k } else { 0 }));
    let edge = KEY_BOUNDS.s2max as i64;
    assert!(opening_key_fits(&key(edge)) && !opening_key_fits(&key(edge + 1)));
}

#[test]
fn the_bounds_on_keys_are_those_of_the_certificate() {
    let (unit, kb) = (2f64.powi(24), &KEY_BOUNDS);
    let size = |bound: f64| ((bound * unit) as u128).pow(2);
    let energy = |bound: f64| (bound * unit * unit) as u128;
    assert_eq!(MAIN_BOUNDS, [size(kb.smax), energy(kb.ex), energy(kb.etot)]);
    assert_eq!(OPENING_BOUND, size(kb.s2max));
}

#[test]
fn the_roots_lie_within_their_error() {
    for m in [385, 2 * ROW] {
        for (k, [re, im]) in roots(m).into_iter().enumerate() {
            let due = Complex::root(k, m).scale(2f64.powi(40));
            assert!((re as f64 - due.re).abs() < 0.501 && (im as f64 - due.im).abs() < 0.501, "{k} of {m}");
        }
    }
}

#[test]
fn the_larger_value_by_a_mask_is_the_larger_value() {
    let mut r = Rng(12);
    for shift in 1..128 {
        let mut draw = || ((r.word() as u128) << 64 | r.word() as u128) >> shift;
        let (a, b) = (draw(), draw());
        assert_eq!([larger(a, b), larger(b, a), larger(a, a)], [a.max(b), a.max(b), a]);
    }
}

/// The roots of the three energies by the certificate's embedding, in units of 2^-24.
fn true_roots(x: &[i64]) -> [f64; 3] {
    let energies = Vec::from_iter(Embedding::new().embed_int(x).0.iter().map(|z| z.re * z.re + z.im * z.im));
    let most = |values: Vec<f64>| values.into_iter().fold(0.0, f64::max);
    let rows = energies.chunks(ROW).map(|row| row.iter().sum()).collect();
    [most(energies.clone()), most(rows), energies.iter().sum()].map(|e| e.sqrt() * 2f64.powi(24))
}

#[test]
fn the_sizes_lie_above_the_true_ones_and_within_their_allowance() {
    // With no coefficient, each part of each value is its allowance of two units.
    assert_eq!(main_key_sizes(&[0; DEGREE]), [8, 8 * ROW as u128, 4 * DEGREE as u128]);
    // 32,767 times the unit has this size at each embedding, and the allowance 240 * 32,767 / 2^15 + 2.
    let over = (main_key_sizes(&unit_times(32_767))[0] as f64).sqrt() - 32_767.0 * 2f64.powi(24);
    assert!((over - 241.0).abs() < 20.0, "{over}");
    let mut r = Rng(13);
    // The embeddings 2,000 and 2,001 send X to roots on both sides of the real axis.
    let aimed =
        |j: usize, size: f64| Vec::from_iter(basis_at(j).iter().map(|c| (size * c.re).round() as i64));
    let top = |count: usize, r: &mut Rng| Vec::from_iter(r.ternary(count, 2).iter().map(|x| x * 32_767));
    let mut main = vec![r.ternary(DEGREE, 32), r.ternary(DEGREE, 2), top(DEGREE, &mut r)];
    main.extend([aimed(2_000, 1.0), aimed(2_001, 1.0), aimed(2_000, 32_767.0)]);
    let small = [r.ternary(opening::DEGREE, 4), top(opening::DEGREE, &mut r)];
    let cases = main.iter().map(|x| (x, 385, x.clone()));
    for (x, m, whole) in cases.chain(small.iter().map(|x| (x, 77, into_main(x).to_vec()))) {
        let allowance = (x.iter().map(|x| x.abs()).sum::<i64>() / 32_768 + 2) as f64;
        // The main ring holds each embedding of the small ring four times.
        let (found, due, copies) =
            (sizes(x, m), true_roots(&whole), [1.0, 1.0, (whole.len() / x.len()) as f64]);
        for (i, count) in [1, ROW, x.len() / 2].into_iter().enumerate() {
            // On these values the errors of the roots mostly cancel, so most of the allowance shows.
            let gap = (found[i] as f64).sqrt() - due[i] / copies[i].sqrt();
            assert!(0.75 * allowance - 1.0 < gap, "{m} {i} {gap}");
            assert!(gap < (8.0 * count as f64).sqrt() * allowance, "{m} {i} {gap}");
        }
    }
}

#[test]
fn a_coefficient_past_the_range_gives_the_largest_sizes() {
    let key =
        |count: usize, at: usize, k: i64| Vec::from_iter((0..count).map(|i| if i == at { k } else { 0 }));
    assert!(main_key_sizes(&key(DEGREE, 0, -32_767)).iter().all(|&e| e < 1 << 127));
    for k in [32_768, -32_768, 1 << 24, i64::MAX, i64::MIN] {
        for at in [0, opening::DEGREE - 1, DEGREE - 1] {
            assert_eq!(main_key_sizes(&key(DEGREE, at, k)), [u128::MAX; 3]);
            assert!(!opening_key_fits(&key(opening::DEGREE, at % opening::DEGREE, k)));
        }
    }
}

/// The unit of the main ring times k: -k at X^0 of each of its 240 components.
fn unit_times(k: i64) -> Vec<i64> {
    (0..DEGREE).map(|i| if i % ROW == 0 { -k } else { 0 }).collect()
}

#[test]
fn linear_rows_meet_the_dealers_where_the_square_is_the_keys() {
    // main = 3 times the unit, so its square is 9 times the unit; a wrong square (10 times) is the control.
    let mut r = Rng(9);
    let (opening, signing, gamma) = (r.ternary(opening::DEGREE, 2), vec![1; POLYS * ROW], vec![2; ROW / 2]);
    let main = unit_times(3);
    let dealer = Dealer::new(&main, &opening, &signing, &gamma);
    let linear = Dealer::linear(&main, &unit_times(9), &opening, &signing, &gamma);
    let wrong = Dealer::linear(&main, &unit_times(10), &opening, &signing, &gamma);
    let mut checked = 0;
    for row in crate::table::main_rows() {
        let c1: Vec<u32> =
            row.primes.iter().flat_map(|&p| (0..DEGREE).map(move |i| (i as u64 * 7919 % p) as u32)).collect();
        let zero = vec![0; DEGREE];
        let (a, b) = (dealer.stored(&row, &c1, &zero), linear.stored(&row, &c1, &zero));
        assert_eq!(a, b, "{:?} {}", row.kind, row.number);
        if row.kind == RowKind::Relinearize && row.number == 0 {
            assert_ne!(a, wrong.stored(&row, &c1, &zero));
        }
        checked += 1;
    }
    assert_eq!(checked, crate::table::main_rows().len());
}

#[test]
fn linear_lock_rows_meet_the_dealers_where_the_product_is_given() {
    // ok = the unit of the small ring, so D ok = D; a product off by one is the control.
    let mut r = Rng(10);
    let ok: Vec<i64> = (0..opening::DEGREE).map(|i| if i % 256 == 0 { 1 } else { 0 }).collect();
    let key = r.ternary(960, 2);
    let product = spread(&key).to_vec();
    let mut off = product.clone();
    off[0] += 1;
    for row in crate::table::lock_rows() {
        let c1: Vec<u32> = row
            .primes
            .iter()
            .flat_map(|&p| (0..opening::DEGREE).map(move |i| (i as u64 * 31 % p) as u32))
            .collect();
        let dealt = lock_row(&row, &ok, &key, &c1, &vec![0; opening::DEGREE]);
        assert_eq!(dealt, *lock_row_linear(&row, &ok, &key, &product, &c1), "lock row {}", row.number);
        if row.number % 4 >= 2 {
            assert_ne!(dealt, *lock_row_linear(&row, &ok, &key, &off, &c1));
        }
    }
}

#[test]
fn the_sizes_of_a_key_with_one_coefficient_are_known() {
    // The key 1 at X^0 has size 1 at every embedding, so its largest energy is 1, a row of embeddings holds ROW of
    // them, and the whole energy counts the kept embeddings. The key 2 has four times the energy.
    let mut key = vec![0; DEGREE];
    key[0] = 1;
    let kept = (DEGREE / 2) as f64;
    let unit = 2f64.powi(ENERGY_BITS as i32);
    let close =
        |a: [u128; 3], b: [f64; 3]| a.iter().zip(b).all(|(&a, b)| (a as f64 / unit - b).abs() <= 1e-6 * b);
    assert!(close(main_key_sizes(&key), [1.0, ROW as f64, kept]));
    key[0] = 2;
    assert!(close(main_key_sizes(&key), [4.0, 4.0 * ROW as f64, 4.0 * kept]));
    assert!(!close(main_key_sizes(&key), [1.0, ROW as f64, kept]), "control: the sizes follow the key");
}

#[test]
fn secrets_meet_no_kernel_that_the_check_cannot_trace() {
    use crate::kernel::{Instructions, tests::LAST};
    let (due, zeros, row) = (Instructions::for_secrets(), vec![0; DEGREE], &crate::table::lock_rows()[0]);
    assert_ne!(due, Instructions::Avx512);
    let (small, half) = (&zeros[..opening::DEGREE], vec![0; 8 * opening::DEGREE]);
    LAST.set(None);
    lock_row(row, small, &small[..960], &half, small);
    assert_eq!(LAST.take(), Some(due));
    lock_row_linear(row, small, &small[..960], small, &half);
    assert_eq!(LAST.take(), Some(due));
    let kind = |kernel: &Kernel| std::mem::discriminant(kernel);
    let (dealer, one) = (
        Dealer::new(&zeros, small, &zeros[..POLYS * ROW], &zeros[..ROW / 2]),
        Kernel::for_secrets(&[], PRIMES[0]),
    );
    assert!(dealer.cx.kernels.iter().all(|kernel| kind(kernel) == kind(&one)));
    // The control: public work takes the best kernel.
    assert_eq!(kind(&Kernel::new(&[], PRIMES[0])) == kind(&one), Instructions::best() == due);
}
